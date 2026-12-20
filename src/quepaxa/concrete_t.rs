//! **QuePaxa's concrete protocol** (the paper's Algorithm 4 over Algorithm 2's
//! recorders), for one slot, as a state machine.
//!
//! [`model`](crate::quepaxa::model) is the abstract algorithm over an ideal
//! threshold broadcast. This is what the service runs: proposers that drive passive
//! recorders through steps `4, 5, 6, ...`, four to a round, and the recorders'
//! registers as the specification has them ([`crate::quepaxa::isr_spec`], which the
//! four-integer register is verified to be). Its agreement is proved directly, in
//! [`crate::quepaxa::proofs::concrete`], not by refining the abstract model.
//!
//! # The protocol
//!
//! A proposer at step `s` sends a value to each recorder, and a recorder records it
//! ([`isr_record`]) and answers with its register's reply ([`isr_reply`]): its
//! current step, that step's first value, and the step before's aggregate. Once a
//! majority has answered for `s`, the proposer absorbs the answers ([`absorbed`]):
//!
//! ```text
//! every answer is at s:
//!   s mod 4 = 0  propose  if every first value has the leader's priority, decide one;
//!                         else carry the best first value
//!   s mod 4 = 1  spread   nothing
//!   s mod 4 = 2  gather   if my proposal is the best prior aggregate, decide it
//!   s mod 4 = 3  adopt    carry the best prior aggregate
//!   and go to s + 1
//! some answer is ahead:
//!                catch up: go to the furthest step answered, carrying the first
//!                value recorded there
//! ```
//!
//! At phase 0 a proposer sends each recorder its proposal under a fresh random
//! priority below the leader's, except the designated leader at step 4, which sends
//! its proposal as it is ([`outgoing_ok`]). Proposals are packed integers
//! ([`crate::quepaxa::proposal`]): priority in the top 32 bits, the value in the
//! low 64.
//!
//! [`absorbed`] and [`outgoing_ok`] are what the service runs:
//! [`crate::quepaxa::steps`]'s verified `absorb` and `copy_for` are proved to do
//! exactly this.
//!
//! # What is modelled, and how
//!
//! * **Messages** are a map of what each proposer sent each recorder at each step,
//!   written once, and a map of the last answer each recorder gave it there. A send
//!   can be delivered any number of times and at any time, so lost, duplicated,
//!   delayed and reordered messages are all steps; a retry records the same value
//!   again, which the register makes harmless.
//! * **A random priority** is any priority in `1..LEADER` with the value kept, so
//!   every draw is a step.
//! * **A proposer that decides stops.** It may still have sends in flight.
//! * **Recorders never lose their registers.** A recorder that crashes is one that
//!   stops answering, which is a delivery that never happens. One that restarted
//!   empty is not modelled, and is unsafe.
//! * **Not modelled:** the log of slots, `learn`, a proposer that starts a slot again
//!   after giving up on it, and voters that change.
#![allow(unused_imports)]

use vstd::prelude::*;

use crate::id::Id;
use crate::quepaxa::isr_spec::*;

verus! {

/// `2^96`: a packed proposal's priority is its value divided by this.
pub open spec fn prio_weight() -> nat {
    0x1_0000_0000_0000_0000_0000_0000nat
}

/// `2^64`: a packed proposal's value is its remainder by this.
pub open spec fn val_weight() -> nat {
    0x1_0000_0000_0000_0000nat
}

/// `2^128`: every packed proposal is below this.
pub open spec fn packed_bound() -> nat {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000nat
}

/// The leader's priority, [`crate::quepaxa::proposal::LEADER`].
pub open spec fn leader_priority() -> nat {
    0xFFFF_FFFFnat
}

/// A packed proposal's priority.
pub open spec fn prio(v: nat) -> nat {
    v / prio_weight()
}

/// What a packed proposal proposes: its low 64 bits.
pub open spec fn val(v: nat) -> nat {
    v % val_weight()
}

/// The proposal carries the leader's priority.
pub open spec fn lead(v: nat) -> bool {
    prio(v) == leader_priority()
}

/// What a proposer holds between answers.
pub struct PState {
    /// The current step: `4 * round + phase`, from 4.
    pub step: nat,
    /// The packed proposal it carries.
    pub proposal: nat,
    /// The proposal it started with: its value under the leader's priority.
    pub init: nat,
    /// Whether it is the slot's designated leader.
    pub leader: bool,
    /// It has decided, and takes no further step.
    pub done: bool,
}

/// The slot's state: the recorders' registers, the proposers, and the messages.
pub struct CState {
    /// Every recorder. A majority is counted over these.
    pub recorders: Set<Id>,
    /// Each recorder's register, with its whole history.
    pub rec: Map<Id, IsrHistory>,
    /// Each proposer.
    pub props: Map<Id, PState>,
    /// What proposer `p` sent recorder `r` at step `s`, keyed `(p, s, r)`.
    pub sent: Map<(Id, nat, Id), nat>,
    /// The last answer recorder `r` gave proposer `p` at step `s`: (step, first,
    /// prior aggregate).
    pub replies: Map<(Id, nat, Id), (nat, nat, nat)>,
    /// The values decided, by any proposer.
    pub decided: Set<nat>,
}

/// `q` is a majority of the recorders.
pub open spec fn quorum(c: CState, q: Set<Id>) -> bool {
    &&& q.subset_of(c.recorders)
    &&& 2 * q.len() > c.recorders.len()
}

/// What a proposer at `step` carrying `proposal`, leading or not, may send a
/// recorder: at phase 0, its value under a random priority below the leader's, unless
/// it is the leader at step 4; otherwise its proposal as it is.
pub open spec fn outgoing_ok(step: nat, proposal: nat, leader: bool, v: nat) -> bool {
    if step % 4 == 0 && (step > 4 || !leader) {
        &&& val(v) == val(proposal)
        &&& 1 <= prio(v) < leader_priority()
        &&& v < packed_bound()
    } else {
        v == proposal
    }
}

// ---------------------------------------------------------------------------
// Absorbing a quorum's answers
// ---------------------------------------------------------------------------

/// Every answer is at step `s`.
pub open spec fn all_at(rs: Seq<(nat, nat, nat)>, s: nat) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].0 == s
}

/// Every answer's first value carries the leader's priority.
pub open spec fn all_lead(rs: Seq<(nat, nat, nat)>) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> lead(#[trigger] rs[i].1)
}

/// Answer `i` has the best first value.
pub open spec fn max_first(rs: Seq<(nat, nat, nat)>, i: int) -> bool {
    &&& 0 <= i < rs.len()
    &&& forall|j: int| 0 <= j < rs.len() ==> #[trigger] rs[j].1 <= rs[i].1
}

/// Answer `i` has the best prior aggregate.
pub open spec fn max_prior(rs: Seq<(nat, nat, nat)>, i: int) -> bool {
    &&& 0 <= i < rs.len()
    &&& forall|j: int| 0 <= j < rs.len() ==> #[trigger] rs[j].2 <= rs[i].2
}

/// Answer `i` is from the furthest step.
pub open spec fn max_step(rs: Seq<(nat, nat, nat)>, i: int) -> bool {
    &&& 0 <= i < rs.len()
    &&& forall|j: int| 0 <= j < rs.len() ==> #[trigger] rs[j].0 <= rs[i].0
}

/// **What absorbing the answers `rs` does** to a proposer at `step` carrying
/// `proposal`: its next step and proposal, and what it decides, if it does. A proposer
/// that decides keeps its step and proposal.
pub open spec fn absorbed(
    step: nat,
    proposal: nat,
    rs: Seq<(nat, nat, nat)>,
    step2: nat,
    proposal2: nat,
    d: Option<nat>,
) -> bool {
    &&& rs.len() > 0
    &&& if all_at(rs, step) {
        if step % 4 == 0 {
            if all_lead(rs) {
                // The fast path: every first value is a leader's.
                step2 == step && proposal2 == proposal && d == Some(val(rs[0].1))
            } else {
                &&& exists|i: int| #[trigger] max_first(rs, i) && proposal2 == rs[i].1
                &&& step2 == step + 1
                &&& d is None
            }
        } else if step % 4 == 1 {
            step2 == step + 1 && proposal2 == proposal && d is None
        } else if step % 4 == 2 {
            exists|i: int|
                #[trigger] max_prior(rs, i) && if proposal == rs[i].2 {
                    step2 == step && proposal2 == proposal && d == Some(val(proposal))
                } else {
                    step2 == step + 1 && proposal2 == proposal && d is None
                }
        } else {
            &&& exists|i: int| #[trigger] max_prior(rs, i) && proposal2 == rs[i].2
            &&& step2 == step + 1
            &&& d is None
        }
    } else {
        // Catch up.
        &&& exists|i: int| #[trigger] max_step(rs, i) && step2 == rs[i].0 && proposal2 == rs[i].1
        &&& d is None
    }
}

/// `rs` lists the answers the recorders `who` gave proposer `p` at its current step,
/// in the same order.
pub open spec fn lists(c: CState, p: Id, who: Seq<Id>, rs: Seq<(nat, nat, nat)>) -> bool {
    &&& rs.len() == who.len()
    &&& forall|i: int|
        0 <= i < who.len() ==> c.replies.contains_key((p, c.props[p].step, #[trigger] who[i]))
            && rs[i] == c.replies[(p, c.props[p].step, who[i])]
}

// ---------------------------------------------------------------------------
// The steps
// ---------------------------------------------------------------------------

/// The labels.
pub enum CStep {
    /// Proposer `p` sends `v` to recorder `r` at its current step.
    Send { p: Id, r: Id, v: nat },
    /// Recorder `r` records what `p` sent it at step `s`, and answers.
    Deliver { p: Id, s: nat, r: Id },
    /// Proposer `p` absorbs `rs`, the answers of the recorders `who`, a majority, going
    /// to `step2` carrying `proposal2`, and deciding `d` if it is a value.
    Absorb { p: Id, who: Seq<Id>, rs: Seq<(nat, nat, nat)>, step2: nat, proposal2: nat, d: Option<nat> },
}

/// A send.
pub open spec fn c_send(pre: CState, post: CState, p: Id, r: Id, v: nat) -> bool {
    &&& pre.props.contains_key(p)
    &&& !pre.props[p].done
    &&& pre.recorders.contains(r)
    &&& !pre.sent.contains_key((p, pre.props[p].step, r))
    &&& outgoing_ok(pre.props[p].step, pre.props[p].proposal, pre.props[p].leader, v)
    &&& post == CState { sent: pre.sent.insert((p, pre.props[p].step, r), v), ..pre }
}

/// A delivery: the recorder records the value and answers.
pub open spec fn c_deliver(pre: CState, post: CState, p: Id, s: nat, r: Id) -> bool {
    &&& pre.sent.contains_key((p, s, r))
    &&& pre.rec.contains_key(r)
    &&& post == CState {
        rec: pre.rec.insert(r, isr_record(pre.rec[r], s, pre.sent[(p, s, r)])),
        replies: pre.replies.insert(
            (p, s, r),
            isr_reply(isr_record(pre.rec[r], s, pre.sent[(p, s, r)])),
        ),
        ..pre
    }
}

/// An absorb.
pub open spec fn c_absorb(
    pre: CState,
    post: CState,
    p: Id,
    who: Seq<Id>,
    rs: Seq<(nat, nat, nat)>,
    step2: nat,
    proposal2: nat,
    d: Option<nat>,
) -> bool {
    &&& pre.props.contains_key(p)
    &&& !pre.props[p].done
    &&& quorum(pre, who.to_set())
    &&& lists(pre, p, who, rs)
    &&& absorbed(pre.props[p].step, pre.props[p].proposal, rs, step2, proposal2, d)
    &&& post == CState {
        props: pre.props.insert(
            p,
            PState { step: step2, proposal: proposal2, done: d is Some, ..pre.props[p] },
        ),
        decided: match d {
            Some(v) => pre.decided.insert(v),
            None => pre.decided,
        },
        ..pre
    }
}

/// `label` takes `pre` to `post`.
pub open spec fn c_step(pre: CState, post: CState, label: CStep) -> bool {
    match label {
        CStep::Send { p, r, v } => c_send(pre, post, p, r, v),
        CStep::Deliver { p, s, r } => c_deliver(pre, post, p, s, r),
        CStep::Absorb { p, who, rs, step2, proposal2, d } => c_absorb(
            pre,
            post,
            p,
            who,
            rs,
            step2,
            proposal2,
            d,
        ),
    }
}

/// Some step takes `pre` to `post`.
pub open spec fn c_next(pre: CState, post: CState) -> bool {
    exists|label: CStep| #[trigger] c_step(pre, post, label)
}

/// The initial states: empty registers, every proposer at step 4 carrying its value
/// under the leader's priority, at most one leader, nothing sent or decided.
pub open spec fn c_init(c: CState) -> bool {
    &&& c.recorders.len() > 0
    &&& c.rec.dom() == c.recorders
    &&& forall|r: Id| #[trigger] c.recorders.contains(r) ==> c.rec[r] == isr_empty()
    &&& forall|p: Id|
        #[trigger] c.props.contains_key(p) ==> {
            let ps = c.props[p];
            &&& ps.step == 4
            &&& ps.proposal == ps.init
            &&& lead(ps.init)
            &&& ps.init < packed_bound()
            &&& !ps.done
        }
    &&& forall|p1: Id, p2: Id|
        c.props.contains_key(p1) && c.props.contains_key(p2) && #[trigger] c.props[p1].leader
            && #[trigger] c.props[p2].leader ==> p1 == p2
    &&& c.sent == Map::<(Id, nat, Id), nat>::empty()
    &&& c.replies == Map::<(Id, nat, Id), (nat, nat, nat)>::empty()
    &&& c.decided == Set::<nat>::empty()
}

/// `tr` is a finite execution.
pub open spec fn c_execution(tr: Seq<CState>) -> bool {
    &&& tr.len() > 0
    &&& c_init(tr[0])
    &&& forall|i: int|
        #![trigger tr[i], tr[i + 1]]
        0 <= i < tr.len() - 1 ==> c_next(tr[i], tr[i + 1])
}

/// `s` is reachable.
pub open spec fn c_reachable(s: CState) -> bool {
    exists|tr: Seq<CState>| #[trigger] c_execution(tr) && tr[tr.len() - 1] == s
}

/// The concrete protocol as a [`Protocol`](crate::protocol::Protocol). It has no
/// configuration beyond its initial state.
pub struct QuePaxaConcrete;

impl crate::protocol::Protocol for QuePaxaConcrete {
    type Config = ();
    type State = CState;
    type Step = CStep;

    open spec fn init(cfg: (), s: CState) -> bool {
        c_init(s)
    }

    open spec fn step(pre: CState, post: CState, label: CStep) -> bool {
        c_step(pre, post, label)
    }
}

} // verus!
