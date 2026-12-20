//! **The proposer's steps, verified against the concrete protocol.**
//!
//! What a proposer does with a quorum's answers, and what it sends each recorder,
//! as executable functions whose contracts are the model's
//! ([`crate::quepaxa::concrete`]):
//!
//! * [`absorb`] does exactly what [`absorbed`] allows: decide, go to the next step,
//!   or catch up;
//! * [`copy_for`] sends exactly what [`outgoing_ok`] allows.
//!
//! The service's proposer (`service::proposer`) calls these and adds only I/O: the
//! random priority, the calls to the recorders, and the bytes beside each proposal.
//! Agreement of the protocol these steps make up is
//! [`crate::quepaxa::proofs::concrete::theorem_agreement`].
#![allow(unused_imports)]

use vstd::prelude::*;

use crate::quepaxa::concrete::*;
use crate::quepaxa::proposal::*;

verus! {

/// One recorder's answer: its step, that step's first value, and the step before's
/// aggregate.
#[derive(Clone, Copy)]
pub struct Answer {
    pub step: u64,
    pub first: u128,
    pub prior: u128,
}

/// An answer as the model has it.
pub open spec fn answer_view(a: Answer) -> (nat, nat, nat) {
    (a.step as nat, a.first as nat, a.prior as nat)
}

/// Answers as the model has them.
pub open spec fn answers(s: Seq<Answer>) -> Seq<(nat, nat, nat)> {
    s.map_values(|a: Answer| answer_view(a))
}

/// What absorbing a quorum's answers leaves: the proposer's next step and proposal,
/// and the value it decided, if it did. A proposer that decides keeps its step and
/// proposal.
#[derive(Clone, Copy)]
pub struct Absorbed {
    pub step: u64,
    pub proposal: u128,
    pub decided: Option<u64>,
}

/// A decision as the model has it.
pub open spec fn decided_view(d: Option<u64>) -> Option<nat> {
    match d {
        Some(v) => Some(v as nat),
        None => None,
    }
}

/// What a packed proposal proposes: its low 64 bits.
pub fn value_of(v: u128) -> (r: u64)
    ensures
        r as nat == val(v as nat),
{
    (v % 0x1_0000_0000_0000_0000u128) as u64
}

/// The proposal carries the leader's priority.
pub fn is_lead(v: u128) -> (b: bool)
    ensures
        b == lead(v as nat),
{
    v / 0x1_0000_0000_0000_0000_0000_0000u128 == LEADER as u128
}

/// Every answer is at step `s`.
fn all_at_step(rs: &[Answer], s: u64) -> (b: bool)
    ensures
        b == all_at(answers(rs@), s as nat),
{
    let mut i = 0;
    while i < rs.len()
        invariant
            0 <= i <= rs.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] answers(rs@)[j].0 == s as nat,
        decreases rs.len() - i,
    {
        if rs[i].step != s {
            assert(answers(rs@)[i as int].0 != s as nat);
            return false;
        }
        i += 1;
    }
    true
}

/// Every answer's first value carries the leader's priority.
fn all_lead_firsts(rs: &[Answer]) -> (b: bool)
    ensures
        b == all_lead(answers(rs@)),
{
    let mut i = 0;
    while i < rs.len()
        invariant
            0 <= i <= rs.len(),
            forall|j: int| 0 <= j < i ==> lead(#[trigger] answers(rs@)[j].1),
        decreases rs.len() - i,
    {
        if !is_lead(rs[i].first) {
            assert(!lead(answers(rs@)[i as int].1));
            return false;
        }
        i += 1;
    }
    true
}

/// The answer with the best first value.
fn argmax_first(rs: &[Answer]) -> (i: usize)
    requires
        rs.len() > 0,
    ensures
        max_first(answers(rs@), i as int),
{
    let mut best: usize = 0;
    let mut i: usize = 1;
    while i < rs.len()
        invariant
            1 <= i <= rs.len(),
            best < i,
            forall|j: int| 0 <= j < i ==> #[trigger] answers(rs@)[j].1 <= answers(rs@)[best as int].1,
        decreases rs.len() - i,
    {
        if rs[i].first > rs[best].first {
            best = i;
        }
        i += 1;
    }
    best
}

/// The answer with the best prior aggregate.
fn argmax_prior(rs: &[Answer]) -> (i: usize)
    requires
        rs.len() > 0,
    ensures
        max_prior(answers(rs@), i as int),
{
    let mut best: usize = 0;
    let mut i: usize = 1;
    while i < rs.len()
        invariant
            1 <= i <= rs.len(),
            best < i,
            forall|j: int| 0 <= j < i ==> #[trigger] answers(rs@)[j].2 <= answers(rs@)[best as int].2,
        decreases rs.len() - i,
    {
        if rs[i].prior > rs[best].prior {
            best = i;
        }
        i += 1;
    }
    best
}

/// The answer from the furthest step.
fn argmax_step(rs: &[Answer]) -> (i: usize)
    requires
        rs.len() > 0,
    ensures
        max_step(answers(rs@), i as int),
{
    let mut best: usize = 0;
    let mut i: usize = 1;
    while i < rs.len()
        invariant
            1 <= i <= rs.len(),
            best < i,
            forall|j: int| 0 <= j < i ==> #[trigger] answers(rs@)[j].0 <= answers(rs@)[best as int].0,
        decreases rs.len() - i,
    {
        if rs[i].step > rs[best].step {
            best = i;
        }
        i += 1;
    }
    best
}

/// **Absorb a quorum's answers** (never none): decide, go to the next step, or catch
/// up, exactly as [`absorbed`] says.
pub fn absorb(step: u64, proposal: u128, rs: &[Answer]) -> (out: Absorbed)
    requires
        rs.len() > 0,
        step < u64::MAX,
    ensures
        absorbed(
            step as nat,
            proposal as nat,
            answers(rs@),
            out.step as nat,
            out.proposal as nat,
            decided_view(out.decided),
        ),
{
    let ghost a = answers(rs@);
    if all_at_step(rs, step) {
        if step % 4 == 0 {
            if all_lead_firsts(rs) {
                // The fast path: every recorder's first value is the designated
                // leader's, so a quorum already holds it.
                Absorbed { step, proposal, decided: Some(value_of(rs[0].first)) }
            } else {
                let i = argmax_first(rs);
                assert(max_first(a, i as int));
                Absorbed { step: step + 1, proposal: rs[i].first, decided: None }
            }
        } else if step % 4 == 1 {
            Absorbed { step: step + 1, proposal, decided: None }
        } else if step % 4 == 2 {
            let i = argmax_prior(rs);
            assert(max_prior(a, i as int));
            if proposal == rs[i].prior {
                Absorbed { step, proposal, decided: Some(value_of(proposal)) }
            } else {
                Absorbed { step: step + 1, proposal, decided: None }
            }
        } else {
            let i = argmax_prior(rs);
            assert(max_prior(a, i as int));
            Absorbed { step: step + 1, proposal: rs[i].prior, decided: None }
        }
    } else {
        // Some recorder is ahead. Jump to the furthest step heard of and carry the
        // first value that recorder recorded there.
        let i = argmax_step(rs);
        assert(max_step(a, i as int));
        Absorbed { step: rs[i].step, proposal: rs[i].first, decided: None }
    }
}

/// At this step, a proposer sends each recorder its proposal under a fresh random
/// priority: at phase 0, except the designated leader's first round.
pub fn reprices(step: u64, leader: bool) -> (b: bool)
    ensures
        b == (step % 4 == 0 && (step > 4 || !leader)),
{
    step % 4 == 0 && (step > 4 || !leader)
}

/// **What to send one recorder**: the proposal under `priority` if this step
/// [`reprices`], the proposal as it is otherwise, exactly as [`outgoing_ok`] says.
pub fn copy_for(step: u64, proposal: u128, leader: bool, priority: u32) -> (v: u128)
    requires
        (step % 4 == 0 && (step > 4 || !leader)) ==> 1 <= priority < LEADER,
    ensures
        outgoing_ok(step as nat, proposal as nat, leader, v as nat),
{
    if reprices(step, leader) {
        let mut p = unpack(proposal);
        proof {
            lemma_split_is_inverse(p.priority as int, p.proposer as int, p.value as int);
        }
        p.priority = priority;
        let v = pack(p);
        proof {
            lemma_split_is_inverse(p.priority as int, p.proposer as int, p.value as int);
        }
        v
    } else {
        proposal
    }
}

} // verus!
