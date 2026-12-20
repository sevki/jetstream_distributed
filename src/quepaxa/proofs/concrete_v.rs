//! **Agreement of the concrete protocol** ([`crate::quepaxa::concrete`]): no two
//! proposers decide differently, whatever the network does.
//!
//! # The argument
//!
//! Write `S(r)` for recorder `r`'s step, `F(r,t)` for the first value it recorded at
//! step `t`, and `A(r,t)` for the aggregate (maximum) of what it recorded at `t` while
//! `t` was current. Two facts about a register carry everything: `F(r,t)` never
//! changes once `S(r) ≥ t`, and `A(r,t)` never changes once `S(r) > t`. An answer is a
//! snapshot of a register, and once the register has moved past the step the snapshot
//! read, the snapshot stays true.
//!
//! * **A phase-2 decision** of `x` at step `s` leaves a quorum whose `A(·,s-1) ≤ x`,
//!   frozen, and whose `A(·,s) ≥ x` ([`chosen`]). Everything sent at `s` was carried
//!   out of step `s-1` by a quorum whose `A(·,s-1)` is at least it ([`carried`]), so
//!   the two quorums share a recorder and nothing sent at `s` is above `x`
//!   ([`lemma_chosen_bounds_what_is_sent`]). A proposer leaving step `s+1` carries the
//!   best `A(·,s)` of a quorum ([`adopt3`]); that quorum meets the decision's, so the
//!   best is at least `x`, and it is something sent at `s`, so it is `x`
//!   ([`lemma_chosen_and_adopted`]). From then on every value sent and carried is
//!   `x`'s value, because every later proposal is a first value, an aggregate, or a
//!   proposal carried on, and each of those is something sent after `s+1`.
//! * **A fast-path decision** at step 4 leaves a quorum whose `F(·,4)` is the
//!   leader's proposal ([`fastchosen`]), which no other proposal outranks; a proposer
//!   leaving step 4 carries the best `F(·,4)` of a quorum ([`adopt0`]), which is that
//!   proposal ([`lemma_fastchosen_and_adopted`]).
//!
//! The invariant ([`inv`]) holds of every reachable state
//! ([`theorem_every_reachable_state_satisfies_the_invariant`]), and agreement follows
//! from it ([`theorem_agreement`]).
//!
//! # What it assumes
//!
//! Only [`c_init`] and the steps: at most one designated leader, and recorders that
//! never lose their registers. Nothing about timing, delivery or how many proposers
//! there are. It says nothing about termination.
//!
//! The facts the invariant is made of are opaque, each with an introduction and an
//! elimination lemma, so that the solver does not chase one fact's witnesses into
//! another's.
#![allow(unused_imports)]

use vstd::prelude::*;
use vstd::set_lib::*;

use crate::id::Id;
use crate::quepaxa::concrete::*;
use crate::quepaxa::isr_spec::*;

verus! {

// ---------------------------------------------------------------------------
// The registers
// ---------------------------------------------------------------------------

/// Recorder `r`'s current step.
pub open spec fn rstep(c: CState, r: Id) -> nat {
    c.rec[r].s
}

/// The first value recorder `r` recorded at step `t` (0: none).
pub open spec fn rfirst(c: CState, r: Id, t: nat) -> nat {
    hget(c.rec[r].f, t)
}

/// The aggregate of what recorder `r` recorded at step `t` while it was current.
pub open spec fn ragg(c: CState, r: Id, t: nat) -> nat {
    hget(c.rec[r].a, t)
}

/// A register's history holds nothing above its step, and a register that has moved
/// off step 0 has a first value at its step.
pub open spec fn shaped(h: IsrHistory) -> bool {
    &&& forall|x: nat| x > h.s ==> #[trigger] hget(h.f, x) == 0
    &&& forall|x: nat| x > h.s ==> #[trigger] hget(h.a, x) == 0
    &&& h.s > 0 ==> hget(h.f, h.s) != 0
}

/// `h2` is `h` later: its step no lower, its first values up to `h`'s step and its
/// aggregates below `h`'s step unchanged, and no aggregate lower.
pub open spec fn rec_mono(h: IsrHistory, h2: IsrHistory) -> bool {
    &&& h2.s >= h.s
    &&& forall|t: nat| t <= h.s ==> #[trigger] hget(h2.f, t) == hget(h.f, t)
    &&& forall|t: nat| t < h.s ==> #[trigger] hget(h2.a, t) == hget(h.a, t)
    &&& forall|t: nat| #[trigger] hget(h2.a, t) >= hget(h.a, t)
}

/// **Recording changes one step's entries, and only forward.**
pub proof fn lemma_record(h: IsrHistory, s: nat, v: nat)
    requires
        shaped(h),
        v != 0,
    ensures
        shaped(isr_record(h, s, v)),
        isr_record(h, s, v).s >= s,
        rec_mono(h, isr_record(h, s, v)),
        forall|t: nat|
            #[trigger] hget(isr_record(h, s, v).f, t) == hget(h.f, t) || (t == s && hget(
                isr_record(h, s, v).f,
                t,
            ) == v),
        forall|t: nat|
            #[trigger] hget(isr_record(h, s, v).a, t) == hget(h.a, t) || (t == s && hget(
                isr_record(h, s, v).a,
                t,
            ) == v),
        isr_record(h, s, v).s == s ==> v <= hget(isr_record(h, s, v).a, s),
{
    let h2 = isr_record(h, s, v);
    if s > h.s {
        assert(hget(h.a, s) == 0);
        assert(hget(h2.a, s) == v);
        assert(hget(h2.f, s) == v);
        assert forall|x: nat| x > h2.s implies #[trigger] hget(h2.f, x) == 0 by {
            assert(hget(h.f, x) == 0);
        }
        assert forall|x: nat| x > h2.s implies #[trigger] hget(h2.a, x) == 0 by {
            assert(hget(h.a, x) == 0);
        }
    } else if s == h.s {
        assert(h2.f == h.f);
        assert forall|x: nat| x > h2.s implies #[trigger] hget(h2.a, x) == 0 by {
            assert(hget(h.a, x) == 0);
        }
    } else {
        assert(h2 == h);
    }
}

// ---------------------------------------------------------------------------
// Quorums
// ---------------------------------------------------------------------------

/// **Any two majorities of the recorders share one.**
pub proof fn lemma_quorums_intersect(c: CState, a: Set<Id>, b: Set<Id>) -> (r: Id)
    requires
        quorum(c, a),
        quorum(c, b),
    ensures
        a.contains(r) && b.contains(r),
{
    assert forall|r: Id| a.union(b).contains(r) implies c.recorders.contains(r) by {}
    assert(a.union(b).subset_of(c.recorders));
    lemma_len_subset(a.union(b), c.recorders);
    lemma_set_intersect_union_lens(a, b);
    assert(a.intersect(b).len() > 0);
    lemma_set_empty_equivalency_len(a.intersect(b));
    let r = choose|r: Id| a.intersect(b).contains(r);
    assert(a.contains(r) && b.contains(r));
    r
}

// ---------------------------------------------------------------------------
// Packed proposals
// ---------------------------------------------------------------------------

/// A proposal with any priority is not `0`.
pub proof fn lemma_prioritised_is_positive(v: nat)
    requires
        1 <= prio(v),
    ensures
        v > 0,
{
    if v == 0 {
        assert(prio(v) == 0);
    }
}

/// **Nothing below `2^128` outranks a leader's proposal without being one.**
pub proof fn lemma_lead_is_top(x: nat, m: nat)
    requires
        lead(x),
        x <= m,
        m < packed_bound(),
    ensures
        lead(m),
{
    assert(prio(x) <= prio(m)) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(x as int, m as int, prio_weight() as int);
    }
    assert(prio(m) < 0x1_0000_0000) by {
        vstd::arithmetic::div_mod::lemma_div_by_multiple_is_strongly_ordered(
            m as int,
            packed_bound() as int,
            0x1_0000_0000,
            prio_weight() as int,
        );
    }
}

// ---------------------------------------------------------------------------
// Who sent what
// ---------------------------------------------------------------------------

/// Some proposer sent recorder `r` the value `x` at step `t`.
#[verifier::opaque]
pub open spec fn sent_by(c: CState, r: Id, t: nat, x: nat) -> bool {
    exists|p: Id| #[trigger] c.sent.contains_key((p, t, r)) && c.sent[(p, t, r)] == x
}

pub proof fn lemma_sent_by_intro(c: CState, r: Id, t: nat, p: Id)
    requires
        c.sent.contains_key((p, t, r)),
    ensures
        sent_by(c, r, t, c.sent[(p, t, r)]),
{
    reveal(sent_by);
}

pub proof fn lemma_sent_by_elim(c: CState, r: Id, t: nat, x: nat) -> (p: Id)
    requires
        sent_by(c, r, t, x),
    ensures
        c.sent.contains_key((p, t, r)),
        c.sent[(p, t, r)] == x,
{
    reveal(sent_by);
    choose|p: Id| #[trigger] c.sent.contains_key((p, t, r)) && c.sent[(p, t, r)] == x
}

/// Some proposer sent some recorder `x` at step `s`.
#[verifier::opaque]
pub open spec fn sent_at(c: CState, s: nat, x: nat) -> bool {
    exists|p: Id, r: Id| #[trigger] c.sent.contains_key((p, s, r)) && c.sent[(p, s, r)] == x
}

pub proof fn lemma_sent_at_intro(c: CState, s: nat, p: Id, r: Id)
    requires
        c.sent.contains_key((p, s, r)),
    ensures
        sent_at(c, s, c.sent[(p, s, r)]),
{
    reveal(sent_at);
}

pub proof fn lemma_sent_at_elim(c: CState, s: nat, x: nat) -> (pr: (Id, Id))
    requires
        sent_at(c, s, x),
    ensures
        c.sent.contains_key((pr.0, s, pr.1)),
        c.sent[(pr.0, s, pr.1)] == x,
{
    reveal(sent_at);
    choose|p: Id, r: Id| #[trigger] c.sent.contains_key((p, s, r)) && c.sent[(p, s, r)] == x
}

// ---------------------------------------------------------------------------
// What a quorum has seen
// ---------------------------------------------------------------------------

/// A quorum has each recorded at least `v` at step `t`.
#[verifier::opaque]
pub open spec fn below(c: CState, t: nat, v: nat) -> bool {
    exists|q: Set<Id>|
        #[trigger] quorum(c, q) && forall|r: Id| #[trigger] q.contains(r) ==> v <= ragg(c, r, t)
}

pub proof fn lemma_below_intro(c: CState, t: nat, v: nat, q: Set<Id>)
    requires
        quorum(c, q),
        forall|r: Id| #[trigger] q.contains(r) ==> v <= ragg(c, r, t),
    ensures
        below(c, t, v),
{
    reveal(below);
}

pub proof fn lemma_below_elim(c: CState, t: nat, v: nat) -> (q: Set<Id>)
    requires
        below(c, t, v),
    ensures
        quorum(c, q),
        forall|r: Id| #[trigger] q.contains(r) ==> v <= ragg(c, r, t),
{
    reveal(below);
    choose|q: Set<Id>|
        #[trigger] quorum(c, q) && forall|r: Id| #[trigger] q.contains(r) ==> v <= ragg(c, r, t)
}

/// The quorum part of [`chosen`].
pub open spec fn chosen_by(c: CState, s: nat, x: nat, q: Set<Id>) -> bool {
    &&& quorum(c, q)
    &&& forall|r: Id|
        #[trigger] q.contains(r) ==> rstep(c, r) >= s && ragg(c, r, (s - 1) as nat) <= x && x
            <= ragg(c, r, s)
}

/// **`x` is chosen at phase-2 step `s`**: it was sent there, and a quorum has moved to
/// `s` with nothing above `x` recorded at `s - 1` and at least `x` at `s`. What a
/// phase-2 decision leaves behind.
#[verifier::opaque]
pub open spec fn chosen(c: CState, s: nat, x: nat) -> bool {
    &&& s % 4 == 2
    &&& s >= 6
    &&& sent_at(c, s, x)
    &&& exists|q: Set<Id>| #[trigger] chosen_by(c, s, x, q)
}

pub proof fn lemma_chosen_intro(c: CState, s: nat, x: nat, q: Set<Id>)
    requires
        s % 4 == 2,
        s >= 6,
        sent_at(c, s, x),
        chosen_by(c, s, x, q),
    ensures
        chosen(c, s, x),
{
    reveal(chosen);
}

pub proof fn lemma_chosen_elim(c: CState, s: nat, x: nat) -> (q: Set<Id>)
    requires
        chosen(c, s, x),
    ensures
        s % 4 == 2,
        s >= 6,
        sent_at(c, s, x),
        chosen_by(c, s, x, q),
{
    reveal(chosen);
    choose|q: Set<Id>| #[trigger] chosen_by(c, s, x, q)
}

/// The quorum part of [`adopt3`].
pub open spec fn adopt3_by(c: CState, s: nat, w: nat, q: Set<Id>, rm: Id) -> bool {
    &&& quorum(c, q)
    &&& q.contains(rm)
    &&& forall|r: Id|
        #[trigger] q.contains(r) ==> rstep(c, r) >= s + 1 && ragg(c, r, s) <= ragg(c, rm, s)
    &&& val(w) == val(ragg(c, rm, s))
}

/// **`w` is what leaving step `s + 1` carries**: the value of the best aggregate at
/// phase-2 step `s` of a quorum that has moved past it.
#[verifier::opaque]
pub open spec fn adopt3(c: CState, s: nat, w: nat) -> bool {
    exists|q: Set<Id>, rm: Id| #[trigger] adopt3_by(c, s, w, q, rm)
}

pub proof fn lemma_adopt3_intro(c: CState, s: nat, w: nat, q: Set<Id>, rm: Id)
    requires
        adopt3_by(c, s, w, q, rm),
    ensures
        adopt3(c, s, w),
{
    reveal(adopt3);
}

pub proof fn lemma_adopt3_elim(c: CState, s: nat, w: nat) -> (qr: (Set<Id>, Id))
    requires
        adopt3(c, s, w),
    ensures
        adopt3_by(c, s, w, qr.0, qr.1),
{
    reveal(adopt3);
    choose|q: Set<Id>, rm: Id| #[trigger] adopt3_by(c, s, w, q, rm)
}

/// `adopt3` reads a value only through what it proposes.
pub proof fn lemma_adopt3_by_value(c: CState, s: nat, v: nat, w: nat)
    requires
        adopt3(c, s, v),
        val(v) == val(w),
    ensures
        adopt3(c, s, w),
{
    let (q, rm) = lemma_adopt3_elim(c, s, v);
    lemma_adopt3_intro(c, s, w, q, rm);
}

/// The quorum part of [`fastchosen`].
pub open spec fn fast_by(c: CState, x: nat, q: Set<Id>) -> bool {
    &&& quorum(c, q)
    &&& forall|r: Id| #[trigger] q.contains(r) ==> rstep(c, r) >= 4 && rfirst(c, r, 4) == x
}

/// **`x`, a leader's proposal, is chosen on the fast path**: a quorum's first values
/// at step 4 are all `x`.
#[verifier::opaque]
pub open spec fn fastchosen(c: CState, x: nat) -> bool {
    &&& lead(x)
    &&& exists|q: Set<Id>| #[trigger] fast_by(c, x, q)
}

pub proof fn lemma_fastchosen_intro(c: CState, x: nat, q: Set<Id>)
    requires
        lead(x),
        fast_by(c, x, q),
    ensures
        fastchosen(c, x),
{
    reveal(fastchosen);
}

pub proof fn lemma_fastchosen_elim(c: CState, x: nat) -> (q: Set<Id>)
    requires
        fastchosen(c, x),
    ensures
        lead(x),
        fast_by(c, x, q),
{
    reveal(fastchosen);
    choose|q: Set<Id>| #[trigger] fast_by(c, x, q)
}

/// The quorum part of [`adopt0`].
pub open spec fn adopt0_by(c: CState, w: nat, q: Set<Id>, rm: Id) -> bool {
    &&& quorum(c, q)
    &&& q.contains(rm)
    &&& forall|r: Id|
        #[trigger] q.contains(r) ==> rstep(c, r) >= 4 && rfirst(c, r, 4) <= rfirst(c, rm, 4)
    &&& val(w) == val(rfirst(c, rm, 4))
}

/// **`w` is what leaving step 4 carries**: the value of the best first value at step 4
/// of a quorum.
#[verifier::opaque]
pub open spec fn adopt0(c: CState, w: nat) -> bool {
    exists|q: Set<Id>, rm: Id| #[trigger] adopt0_by(c, w, q, rm)
}

pub proof fn lemma_adopt0_intro(c: CState, w: nat, q: Set<Id>, rm: Id)
    requires
        adopt0_by(c, w, q, rm),
    ensures
        adopt0(c, w),
{
    reveal(adopt0);
}

pub proof fn lemma_adopt0_elim(c: CState, w: nat) -> (qr: (Set<Id>, Id))
    requires
        adopt0(c, w),
    ensures
        adopt0_by(c, w, qr.0, qr.1),
{
    reveal(adopt0);
    choose|q: Set<Id>, rm: Id| #[trigger] adopt0_by(c, w, q, rm)
}

/// `adopt0` reads a value only through what it proposes.
pub proof fn lemma_adopt0_by_value(c: CState, v: nat, w: nat)
    requires
        adopt0(c, v),
        val(v) == val(w),
    ensures
        adopt0(c, w),
{
    let (q, rm) = lemma_adopt0_elim(c, v);
    lemma_adopt0_intro(c, w, q, rm);
}

/// **What `v`, carried at step `t`, has behind it**: a quorum recorded something at
/// `t - 1`; at a phase-2 step, a quorum recorded at least `v` at `t - 1`; it is what
/// leaving step 4 carries; and it is what leaving step `s + 1` carries for every
/// phase-2 step `s` at least two behind.
#[verifier::opaque]
pub open spec fn carried(c: CState, t: nat, v: nat) -> bool {
    &&& t >= 5 ==> below(c, (t - 1) as nat, 1)
    &&& t % 4 == 2 ==> below(c, (t - 1) as nat, v)
    &&& t >= 5 ==> adopt0(c, v)
    &&& forall|s: nat| s % 4 == 2 && s >= 6 && t >= s + 2 ==> #[trigger] adopt3(c, s, v)
}

pub proof fn lemma_carried_intro(c: CState, t: nat, v: nat)
    requires
        t >= 5 ==> below(c, (t - 1) as nat, 1),
        t % 4 == 2 ==> below(c, (t - 1) as nat, v),
        t >= 5 ==> adopt0(c, v),
        forall|s: nat| s % 4 == 2 && s >= 6 && t >= s + 2 ==> #[trigger] adopt3(c, s, v),
    ensures
        carried(c, t, v),
{
    reveal(carried);
}

pub proof fn lemma_carried_elim(c: CState, t: nat, v: nat)
    requires
        carried(c, t, v),
    ensures
        t >= 5 ==> below(c, (t - 1) as nat, 1),
        t % 4 == 2 ==> below(c, (t - 1) as nat, v),
        t >= 5 ==> adopt0(c, v),
        forall|s: nat| s % 4 == 2 && s >= 6 && t >= s + 2 ==> #[trigger] adopt3(c, s, v),
{
    reveal(carried);
}

/// `carried` reads a value only through what it proposes, except at phase 2.
pub proof fn lemma_carried_by_value(c: CState, t: nat, v: nat, w: nat)
    requires
        carried(c, t, v),
        val(v) == val(w),
        t % 4 != 2,
    ensures
        carried(c, t, w),
{
    lemma_carried_elim(c, t, v);
    if t >= 5 {
        lemma_adopt0_by_value(c, v, w);
    }
    assert forall|s: nat| s % 4 == 2 && s >= 6 && t >= s + 2 implies #[trigger] adopt3(c, s, w) by {
        assert(adopt3(c, s, v));
        lemma_adopt3_by_value(c, s, v, w);
    }
    lemma_carried_intro(c, t, w);
}

// ---------------------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------------------

/// What a proposer keeps.
pub open spec fn prop_ok(c: CState, p: Id) -> bool {
    let ps = c.props[p];
    &&& ps.step >= 4
    &&& 0 < ps.proposal < packed_bound()
    &&& lead(ps.init)
    &&& ps.init < packed_bound()
    &&& ps.step == 4 ==> ps.proposal == ps.init
    &&& carried(c, ps.step, ps.proposal)
}

/// What a sent value keeps.
pub open spec fn sent_ok(c: CState, p: Id, s: nat, r: Id) -> bool {
    let v = c.sent[(p, s, r)];
    &&& c.props.contains_key(p)
    &&& c.recorders.contains(r)
    &&& 4 <= s <= c.props[p].step
    &&& 0 < v < packed_bound()
    &&& s == c.props[p].step ==> outgoing_ok(
        c.props[p].step,
        c.props[p].proposal,
        c.props[p].leader,
        v,
    )
    &&& s % 4 == 0 && lead(v) ==> s == 4 && c.props[p].leader && v == c.props[p].init
    &&& carried(c, s, v)
}

/// What an answer keeps: it is a snapshot of the register, still true.
pub open spec fn reply_ok(c: CState, p: Id, s: nat, r: Id) -> bool {
    let a = c.replies[(p, s, r)];
    &&& c.sent.contains_key((p, s, r))
    &&& c.recorders.contains(r)
    &&& s <= a.0 <= rstep(c, r)
    &&& a.1 == rfirst(c, r, a.0)
    &&& a.1 != 0
    &&& a.2 == ragg(c, r, (a.0 - 1) as nat)
    &&& a.0 == s ==> c.sent[(p, s, r)] <= ragg(c, r, s)
}

/// A decision is a chosen value's, or a fast-chosen one's.
pub open spec fn decision_ok(c: CState, d: nat) -> bool {
    ||| exists|s: nat, x: nat| #[trigger] chosen(c, s, x) && d == val(x)
    ||| exists|x: nat| #[trigger] fastchosen(c, x) && d == val(x)
}

/// **The invariant.**
pub open spec fn inv(c: CState) -> bool {
    &&& c.recorders.len() > 0
    &&& c.rec.dom() == c.recorders
    &&& forall|r: Id| #[trigger] c.recorders.contains(r) ==> shaped(c.rec[r])
    &&& forall|p1: Id, p2: Id|
        c.props.contains_key(p1) && c.props.contains_key(p2) && #[trigger] c.props[p1].leader
            && #[trigger] c.props[p2].leader ==> p1 == p2
    &&& forall|p: Id| #[trigger] c.props.contains_key(p) ==> prop_ok(c, p)
    &&& forall|p: Id, s: nat, r: Id| #[trigger] c.sent.contains_key((p, s, r)) ==> sent_ok(c, p, s, r)
    &&& forall|r: Id, t: nat|
        c.recorders.contains(r) && #[trigger] ragg(c, r, t) != 0 ==> sent_by(c, r, t, ragg(c, r, t))
    &&& forall|r: Id, t: nat|
        c.recorders.contains(r) && #[trigger] rfirst(c, r, t) != 0 ==> sent_by(
            c,
            r,
            t,
            rfirst(c, r, t),
        )
    &&& forall|p: Id, s: nat, r: Id|
        #[trigger] c.replies.contains_key((p, s, r)) ==> reply_ok(c, p, s, r)
    &&& forall|d: nat| #[trigger] c.decided.contains(d) ==> decision_ok(c, d)
}

/// What recorder `r` was sent at `t`, if its register holds anything there.
pub proof fn lemma_provenance(c: CState, r: Id, t: nat, x: nat) -> (p: Id)
    requires
        inv(c),
        c.recorders.contains(r),
        x != 0,
        x == ragg(c, r, t) || x == rfirst(c, r, t),
    ensures
        c.sent.contains_key((p, t, r)),
        c.sent[(p, t, r)] == x,
        sent_ok(c, p, t, r),
{
    if x == ragg(c, r, t) {
        assert(sent_by(c, r, t, ragg(c, r, t)));
    } else {
        assert(sent_by(c, r, t, rfirst(c, r, t)));
    }
    let p = lemma_sent_by_elim(c, r, t, x);
    assert(sent_ok(c, p, t, r));
    p
}

// ---------------------------------------------------------------------------
// What survives a step: registers only move forward
// ---------------------------------------------------------------------------

/// `c2` is `c` later: the same recorders, each register later, and nothing unsent.
pub open spec fn mono(c: CState, c2: CState) -> bool {
    &&& c2.recorders == c.recorders
    &&& forall|r: Id| #[trigger] c.recorders.contains(r) ==> rec_mono(c.rec[r], c2.rec[r])
    &&& forall|k: (Id, nat, Id)|
        #[trigger] c.sent.contains_key(k) ==> c2.sent.contains_key(k) && c2.sent[k] == c.sent[k]
}

pub proof fn lemma_mono_below(c: CState, c2: CState, t: nat, v: nat)
    requires
        mono(c, c2),
        below(c, t, v),
    ensures
        below(c2, t, v),
{
    let q = lemma_below_elim(c, t, v);
    assert forall|r: Id| #[trigger] q.contains(r) implies v <= ragg(c2, r, t) by {
        assert(c.recorders.contains(r));
        assert(rec_mono(c.rec[r], c2.rec[r]));
        assert(hget(c2.rec[r].a, t) >= hget(c.rec[r].a, t));
    }
    lemma_below_intro(c2, t, v, q);
}

pub proof fn lemma_mono_chosen(c: CState, c2: CState, s: nat, x: nat)
    requires
        mono(c, c2),
        chosen(c, s, x),
    ensures
        chosen(c2, s, x),
{
    let q = lemma_chosen_elim(c, s, x);
    let (p, r0) = lemma_sent_at_elim(c, s, x);
    assert(c2.sent.contains_key((p, s, r0)));
    lemma_sent_at_intro(c2, s, p, r0);
    assert forall|r: Id| #[trigger] q.contains(r) implies rstep(c2, r) >= s && ragg(c2, r, (s - 1) as nat)
        <= x && x <= ragg(c2, r, s) by {
        assert(c.recorders.contains(r));
        assert(rec_mono(c.rec[r], c2.rec[r]));
        assert(hget(c2.rec[r].a, (s - 1) as nat) == hget(c.rec[r].a, (s - 1) as nat));
        assert(hget(c2.rec[r].a, s) >= hget(c.rec[r].a, s));
    }
    lemma_chosen_intro(c2, s, x, q);
}

pub proof fn lemma_mono_adopt3(c: CState, c2: CState, s: nat, w: nat)
    requires
        mono(c, c2),
        adopt3(c, s, w),
    ensures
        adopt3(c2, s, w),
{
    let (q, rm) = lemma_adopt3_elim(c, s, w);
    assert(c.recorders.contains(rm));
    assert(rec_mono(c.rec[rm], c2.rec[rm]));
    assert(hget(c2.rec[rm].a, s) == hget(c.rec[rm].a, s));
    assert forall|r: Id| #[trigger] q.contains(r) implies rstep(c2, r) >= s + 1 && ragg(c2, r, s) <= ragg(
        c2,
        rm,
        s,
    ) by {
        assert(c.recorders.contains(r));
        assert(rec_mono(c.rec[r], c2.rec[r]));
        assert(hget(c2.rec[r].a, s) == hget(c.rec[r].a, s));
    }
    lemma_adopt3_intro(c2, s, w, q, rm);
}

pub proof fn lemma_mono_fastchosen(c: CState, c2: CState, x: nat)
    requires
        mono(c, c2),
        fastchosen(c, x),
    ensures
        fastchosen(c2, x),
{
    let q = lemma_fastchosen_elim(c, x);
    assert forall|r: Id| #[trigger] q.contains(r) implies rstep(c2, r) >= 4 && rfirst(c2, r, 4) == x by {
        assert(c.recorders.contains(r));
        assert(rec_mono(c.rec[r], c2.rec[r]));
        assert(hget(c2.rec[r].f, 4) == hget(c.rec[r].f, 4));
    }
    lemma_fastchosen_intro(c2, x, q);
}

pub proof fn lemma_mono_adopt0(c: CState, c2: CState, w: nat)
    requires
        mono(c, c2),
        adopt0(c, w),
    ensures
        adopt0(c2, w),
{
    let (q, rm) = lemma_adopt0_elim(c, w);
    assert(c.recorders.contains(rm));
    assert(rec_mono(c.rec[rm], c2.rec[rm]));
    assert(hget(c2.rec[rm].f, 4) == hget(c.rec[rm].f, 4));
    assert forall|r: Id| #[trigger] q.contains(r) implies rstep(c2, r) >= 4 && rfirst(c2, r, 4) <= rfirst(
        c2,
        rm,
        4,
    ) by {
        assert(c.recorders.contains(r));
        assert(rec_mono(c.rec[r], c2.rec[r]));
        assert(hget(c2.rec[r].f, 4) == hget(c.rec[r].f, 4));
    }
    lemma_adopt0_intro(c2, w, q, rm);
}

pub proof fn lemma_mono_carried(c: CState, c2: CState, t: nat, v: nat)
    requires
        mono(c, c2),
        carried(c, t, v),
    ensures
        carried(c2, t, v),
{
    lemma_carried_elim(c, t, v);
    if t >= 5 {
        lemma_mono_below(c, c2, (t - 1) as nat, 1);
        lemma_mono_adopt0(c, c2, v);
    }
    if t % 4 == 2 {
        lemma_mono_below(c, c2, (t - 1) as nat, v);
    }
    assert forall|s: nat| s % 4 == 2 && s >= 6 && t >= s + 2 implies #[trigger] adopt3(c2, s, v) by {
        assert(adopt3(c, s, v));
        lemma_mono_adopt3(c, c2, s, v);
    }
    lemma_carried_intro(c2, t, v);
}

pub proof fn lemma_mono_decision(c: CState, c2: CState, d: nat)
    requires
        mono(c, c2),
        decision_ok(c, d),
    ensures
        decision_ok(c2, d),
{
    if exists|s: nat, x: nat| #[trigger] chosen(c, s, x) && d == val(x) {
        let (s, x) = choose|s: nat, x: nat| #[trigger] chosen(c, s, x) && d == val(x);
        lemma_mono_chosen(c, c2, s, x);
    } else {
        let x = choose|x: nat| #[trigger] fastchosen(c, x) && d == val(x);
        lemma_mono_fastchosen(c, c2, x);
    }
}

// ---------------------------------------------------------------------------
// The two locks
// ---------------------------------------------------------------------------

/// **Nothing sent at a chosen step is above the chosen value.**
pub proof fn lemma_chosen_bounds_what_is_sent(c: CState, s: nat, x: nat, p: Id, r: Id)
    requires
        inv(c),
        chosen(c, s, x),
        c.sent.contains_key((p, s, r)),
    ensures
        c.sent[(p, s, r)] <= x,
{
    let v = c.sent[(p, s, r)];
    let q2 = lemma_chosen_elim(c, s, x);
    assert(sent_ok(c, p, s, r));
    lemma_carried_elim(c, s, v);
    let q1 = lemma_below_elim(c, (s - 1) as nat, v);
    let r0 = lemma_quorums_intersect(c, q1, q2);
    assert(v <= ragg(c, r0, (s - 1) as nat));
    assert(ragg(c, r0, (s - 1) as nat) <= x);
}

/// **What leaves the step after a chosen one carries the chosen value.**
pub proof fn lemma_chosen_and_adopted(c: CState, s: nat, x: nat, w: nat)
    requires
        inv(c),
        chosen(c, s, x),
        adopt3(c, s, w),
    ensures
        val(w) == val(x),
{
    let (q, rm) = lemma_adopt3_elim(c, s, w);
    let qc = lemma_chosen_elim(c, s, x);
    let r0 = lemma_quorums_intersect(c, q, qc);
    assert(x <= ragg(c, r0, s));
    assert(ragg(c, r0, s) <= ragg(c, rm, s));
    let m = ragg(c, rm, s);
    // x was sent, so it is not 0, and neither is m.
    let (p0, r1) = lemma_sent_at_elim(c, s, x);
    assert(sent_ok(c, p0, s, r1));
    assert(c.recorders.contains(rm));
    let p2 = lemma_provenance(c, rm, s, m);
    lemma_chosen_bounds_what_is_sent(c, s, x, p2, rm);
    assert(m == x);
}

/// **What leaves step 4 after a fast-path choice carries the leader's value.**
pub proof fn lemma_fastchosen_and_adopted(c: CState, x: nat, w: nat)
    requires
        inv(c),
        fastchosen(c, x),
        adopt0(c, w),
    ensures
        val(w) == val(x),
{
    let (q, rm) = lemma_adopt0_elim(c, w);
    let qf = lemma_fastchosen_elim(c, x);
    let r0 = lemma_quorums_intersect(c, q, qf);
    let m = rfirst(c, rm, 4);
    assert(rfirst(c, r0, 4) == x);
    assert(x <= m);
    // x is the leader's proposal: it was sent at step 4 by the leader.
    assert(prio(x) == leader_priority());
    lemma_prioritised_is_positive(x);
    assert(c.recorders.contains(r0));
    let p1 = lemma_provenance(c, r0, 4, x);
    // m is not 0, so it was sent at step 4 too, and is below 2^128.
    assert(c.recorders.contains(rm));
    let p2 = lemma_provenance(c, rm, 4, m);
    lemma_lead_is_top(x, m);
    // Both are the one leader's proposal.
    assert(c.props[p1].leader && c.props[p2].leader);
    assert(p1 == p2);
    assert(m == x);
}

// ---------------------------------------------------------------------------
// The initial states
// ---------------------------------------------------------------------------

/// **The initial states satisfy the invariant.**
pub proof fn lemma_init_satisfies_inv(c: CState)
    requires
        c_init(c),
    ensures
        inv(c),
{
    assert forall|r: Id| #[trigger] c.recorders.contains(r) implies shaped(c.rec[r]) by {
        assert(c.rec[r] == isr_empty());
        assert forall|x: nat| x > c.rec[r].s implies #[trigger] hget(c.rec[r].f, x) == 0 by {
            assert(!c.rec[r].f.dom().contains(x));
        }
        assert forall|x: nat| x > c.rec[r].s implies #[trigger] hget(c.rec[r].a, x) == 0 by {
            assert(!c.rec[r].a.dom().contains(x));
        }
    }
    assert forall|p: Id| #[trigger] c.props.contains_key(p) implies prop_ok(c, p) by {
        lemma_prioritised_is_positive(c.props[p].init);
        lemma_carried_intro(c, c.props[p].step, c.props[p].proposal);
    }
    assert forall|r: Id, t: nat| c.recorders.contains(r) && #[trigger] ragg(c, r, t) != 0 implies sent_by(
        c,
        r,
        t,
        ragg(c, r, t),
    ) by {
        assert(!c.rec[r].a.dom().contains(t));
    }
    assert forall|r: Id, t: nat| c.recorders.contains(r) && #[trigger] rfirst(c, r, t) != 0 implies sent_by(
        c,
        r,
        t,
        rfirst(c, r, t),
    ) by {
        assert(!c.rec[r].f.dom().contains(t));
    }
}

// ---------------------------------------------------------------------------
// A send
// ---------------------------------------------------------------------------

/// **A send preserves the invariant.**
pub proof fn lemma_send_preserves_inv(pre: CState, post: CState, p: Id, r0: Id, v: nat)
    requires
        inv(pre),
        c_send(pre, post, p, r0, v),
    ensures
        inv(post),
{
    let ps = pre.props[p];
    let k0 = (p, ps.step, r0);
    assert(prop_ok(pre, p));
    assert(mono(pre, post)) by {
        assert forall|r: Id| #[trigger] pre.recorders.contains(r) implies rec_mono(pre.rec[r], post.rec[r]) by {}
    }
    // What was sent is a proposal, carried as the proposer's is.
    let reprice = ps.step % 4 == 0 && (ps.step > 4 || !ps.leader);
    if reprice {
        lemma_prioritised_is_positive(v);
        lemma_carried_by_value(pre, ps.step, ps.proposal, v);
    }
    assert(carried(pre, ps.step, v));
    assert forall|pp: Id, s: nat, r: Id| #[trigger] post.sent.contains_key((pp, s, r)) implies sent_ok(
        post,
        pp,
        s,
        r,
    ) by {
        if (pp, s, r) == k0 {
            assert(pp == p && s == ps.step && r == r0);
            lemma_mono_carried(pre, post, s, v);
        } else {
            assert(pre.sent.contains_key((pp, s, r)));
            assert(sent_ok(pre, pp, s, r));
            lemma_mono_carried(pre, post, s, pre.sent[(pp, s, r)]);
        }
    }
    assert forall|pp: Id| #[trigger] post.props.contains_key(pp) implies prop_ok(post, pp) by {
        assert(prop_ok(pre, pp));
        lemma_mono_carried(pre, post, pre.props[pp].step, pre.props[pp].proposal);
    }
    assert forall|r: Id, t: nat| post.recorders.contains(r) && #[trigger] ragg(post, r, t) != 0 implies sent_by(
        post,
        r,
        t,
        ragg(post, r, t),
    ) by {
        assert(ragg(post, r, t) == ragg(pre, r, t));
        let pw = lemma_provenance(pre, r, t, ragg(pre, r, t));
        lemma_sent_by_intro(post, r, t, pw);
    }
    assert forall|r: Id, t: nat| post.recorders.contains(r) && #[trigger] rfirst(post, r, t) != 0 implies sent_by(
        post,
        r,
        t,
        rfirst(post, r, t),
    ) by {
        assert(rfirst(post, r, t) == rfirst(pre, r, t));
        let pw = lemma_provenance(pre, r, t, rfirst(pre, r, t));
        lemma_sent_by_intro(post, r, t, pw);
    }
    assert forall|pp: Id, s: nat, r: Id| #[trigger] post.replies.contains_key((pp, s, r)) implies reply_ok(
        post,
        pp,
        s,
        r,
    ) by {
        assert(reply_ok(pre, pp, s, r));
        assert(pre.sent.contains_key((pp, s, r)));
    }
    assert forall|d: nat| #[trigger] post.decided.contains(d) implies decision_ok(post, d) by {
        lemma_mono_decision(pre, post, d);
    }
}

// ---------------------------------------------------------------------------
// A delivery
// ---------------------------------------------------------------------------

/// **A delivery preserves the invariant.**
pub proof fn lemma_deliver_preserves_inv(pre: CState, post: CState, p: Id, s: nat, r0: Id)
    requires
        inv(pre),
        c_deliver(pre, post, p, s, r0),
    ensures
        inv(post),
{
    let v = pre.sent[(p, s, r0)];
    let h = pre.rec[r0];
    let h2 = isr_record(h, s, v);
    assert(sent_ok(pre, p, s, r0));
    assert(shaped(h));
    lemma_record(h, s, v);
    assert(post.rec[r0] == h2);
    assert(post.rec.dom() == post.recorders);
    assert(mono(pre, post)) by {
        assert forall|r: Id| #[trigger] pre.recorders.contains(r) implies rec_mono(pre.rec[r], post.rec[r]) by {
            if r != r0 {
                assert(post.rec[r] == pre.rec[r]);
            }
        }
    }
    assert forall|r: Id| #[trigger] post.recorders.contains(r) implies shaped(post.rec[r]) by {
        if r != r0 {
            assert(post.rec[r] == pre.rec[r]);
        }
    }
    assert forall|pp: Id, ss: nat, r: Id| #[trigger] post.sent.contains_key((pp, ss, r)) implies sent_ok(
        post,
        pp,
        ss,
        r,
    ) by {
        assert(sent_ok(pre, pp, ss, r));
        lemma_mono_carried(pre, post, ss, pre.sent[(pp, ss, r)]);
    }
    assert forall|pp: Id| #[trigger] post.props.contains_key(pp) implies prop_ok(post, pp) by {
        assert(prop_ok(pre, pp));
        lemma_mono_carried(pre, post, pre.props[pp].step, pre.props[pp].proposal);
    }
    assert forall|r: Id, t: nat| post.recorders.contains(r) && #[trigger] ragg(post, r, t) != 0 implies sent_by(
        post,
        r,
        t,
        ragg(post, r, t),
    ) by {
        if r != r0 {
            assert(post.rec[r] == pre.rec[r]);
            let pw = lemma_provenance(pre, r, t, ragg(pre, r, t));
            lemma_sent_by_intro(post, r, t, pw);
        } else if hget(h2.a, t) == hget(h.a, t) {
            let pw = lemma_provenance(pre, r, t, ragg(pre, r, t));
            lemma_sent_by_intro(post, r, t, pw);
        } else {
            assert(t == s && hget(h2.a, t) == v);
            lemma_sent_by_intro(post, r, t, p);
        }
    }
    assert forall|r: Id, t: nat| post.recorders.contains(r) && #[trigger] rfirst(post, r, t) != 0 implies sent_by(
        post,
        r,
        t,
        rfirst(post, r, t),
    ) by {
        if r != r0 {
            assert(post.rec[r] == pre.rec[r]);
            let pw = lemma_provenance(pre, r, t, rfirst(pre, r, t));
            lemma_sent_by_intro(post, r, t, pw);
        } else if hget(h2.f, t) == hget(h.f, t) {
            let pw = lemma_provenance(pre, r, t, rfirst(pre, r, t));
            lemma_sent_by_intro(post, r, t, pw);
        } else {
            assert(t == s && hget(h2.f, t) == v);
            lemma_sent_by_intro(post, r, t, p);
        }
    }
    assert forall|pp: Id, ss: nat, r: Id| #[trigger] post.replies.contains_key((pp, ss, r)) implies reply_ok(
        post,
        pp,
        ss,
        r,
    ) by {
        if (pp, ss, r) == (p, s, r0) {
            assert(pp == p && ss == s && r == r0);
            assert(post.replies[(p, s, r0)] == isr_reply(h2));
            assert(h2.s > 0);
        } else {
            assert(pre.replies.contains_key((pp, ss, r)));
            assert(reply_ok(pre, pp, ss, r));
            assert(post.replies[(pp, ss, r)] == pre.replies[(pp, ss, r)]);
            let a = pre.replies[(pp, ss, r)];
            if r != r0 {
                assert(post.rec[r] == pre.rec[r]);
            } else {
                assert(rec_mono(h, h2));
                assert(hget(h2.f, a.0) == hget(h.f, a.0));
                assert(hget(h2.a, (a.0 - 1) as nat) == hget(h.a, (a.0 - 1) as nat));
                assert(hget(h2.a, ss) >= hget(h.a, ss));
            }
        }
    }
    assert forall|d: nat| #[trigger] post.decided.contains(d) implies decision_ok(post, d) by {
        lemma_mono_decision(pre, post, d);
    }
}

// ---------------------------------------------------------------------------
// An absorb
// ---------------------------------------------------------------------------

/// The `i`th answer is a snapshot of its recorder's register.
pub proof fn lemma_answer(pre: CState, p: Id, who: Seq<Id>, rs: Seq<(nat, nat, nat)>, i: int)
    requires
        inv(pre),
        pre.props.contains_key(p),
        lists(pre, p, who, rs),
        0 <= i < rs.len(),
    ensures
        who.to_set().contains(who[i]),
        rs[i] == pre.replies[(p, pre.props[p].step, who[i])],
        reply_ok(pre, p, pre.props[p].step, who[i]),
{
    assert(pre.replies.contains_key((p, pre.props[p].step, who[i])));
    assert(who.contains(who[i]));
}

/// The answer from a recorder of the quorum is in `rs`.
pub proof fn lemma_listed(pre: CState, p: Id, who: Seq<Id>, rs: Seq<(nat, nat, nat)>, r: Id) -> (i: int)
    requires
        inv(pre),
        pre.props.contains_key(p),
        lists(pre, p, who, rs),
        who.to_set().contains(r),
    ensures
        0 <= i < rs.len(),
        who[i] == r,
        rs[i] == pre.replies[(p, pre.props[p].step, r)],
        reply_ok(pre, p, pre.props[p].step, r),
{
    assert(who.contains(r));
    let i = choose|i: int| 0 <= i < who.len() && who[i] == r;
    lemma_answer(pre, p, who, rs, i);
    i
}

/// Answers all at the proposer's step leave a quorum that recorded what it sent there.
pub proof fn lemma_all_at_fills(pre: CState, p: Id, who: Seq<Id>, rs: Seq<(nat, nat, nat)>)
    requires
        inv(pre),
        pre.props.contains_key(p),
        quorum(pre, who.to_set()),
        lists(pre, p, who, rs),
        all_at(rs, pre.props[p].step),
    ensures
        forall|r: Id| #[trigger]
            who.to_set().contains(r) ==> pre.replies[(p, pre.props[p].step, r)].0 == pre.props[p].step,
        below(pre, pre.props[p].step, 1),
{
    let s = pre.props[p].step;
    let q = who.to_set();
    assert forall|r: Id| #[trigger] q.contains(r) implies pre.replies[(p, s, r)].0 == s && 1 <= ragg(pre, r, s) by {
        let i = lemma_listed(pre, p, who, rs, r);
        assert(rs[i].0 == s);
        assert(sent_ok(pre, p, s, r));
    }
    lemma_below_intro(pre, s, 1, q);
}

/// **Catching up**: the proposer goes to a later step carrying something sent there.
pub proof fn lemma_absorb_catch_up(
    pre: CState,
    p: Id,
    who: Seq<Id>,
    rs: Seq<(nat, nat, nat)>,
    step2: nat,
    proposal2: nat,
)
    requires
        inv(pre),
        pre.props.contains_key(p),
        lists(pre, p, who, rs),
        rs.len() > 0,
        !all_at(rs, pre.props[p].step),
        exists|i: int| #[trigger] max_step(rs, i) && step2 == rs[i].0 && proposal2 == rs[i].1,
    ensures
        step2 > pre.props[p].step,
        0 < proposal2 < packed_bound(),
        carried(pre, step2, proposal2),
{
    let s = pre.props[p].step;
    let i = choose|i: int| #[trigger] max_step(rs, i) && step2 == rs[i].0 && proposal2 == rs[i].1;
    let j = choose|j: int| 0 <= j < rs.len() && rs[j].0 != s;
    lemma_answer(pre, p, who, rs, j);
    assert(rs[j].0 <= rs[i].0);
    lemma_answer(pre, p, who, rs, i);
    let rm = who[i];
    assert(proposal2 == rfirst(pre, rm, step2));
    let pw = lemma_provenance(pre, rm, step2, proposal2);
}

/// **Phase 3**: the proposer carries the best aggregate of phase 2, which is what
/// leaving the round carries.
pub proof fn lemma_absorb_phase3(
    pre: CState,
    p: Id,
    who: Seq<Id>,
    rs: Seq<(nat, nat, nat)>,
    proposal2: nat,
)
    requires
        inv(pre),
        pre.props.contains_key(p),
        quorum(pre, who.to_set()),
        lists(pre, p, who, rs),
        all_at(rs, pre.props[p].step),
        pre.props[p].step % 4 == 3,
        exists|i: int| #[trigger] max_prior(rs, i) && proposal2 == rs[i].2,
    ensures
        0 < proposal2 < packed_bound(),
        carried(pre, pre.props[p].step + 1, proposal2),
{
    let s = pre.props[p].step;
    let s1 = (s - 1) as nat;
    let q = who.to_set();
    lemma_all_at_fills(pre, p, who, rs);
    let i = choose|i: int| #[trigger] max_prior(rs, i) && proposal2 == rs[i].2;
    lemma_answer(pre, p, who, rs, i);
    let rm = who[i];
    assert(proposal2 == ragg(pre, rm, s1));
    // Not 0: a quorum recorded something at s - 1, and it meets q.
    assert(prop_ok(pre, p));
    lemma_carried_elim(pre, s, pre.props[p].proposal);
    let qn = lemma_below_elim(pre, s1, 1);
    let r1 = lemma_quorums_intersect(pre, q, qn);
    let j = lemma_listed(pre, p, who, rs, r1);
    assert(rs[j].2 == ragg(pre, r1, s1));
    assert(rs[j].2 <= rs[i].2);
    assert(proposal2 != 0);
    // So it was sent at s - 1, and is carried there.
    let pw = lemma_provenance(pre, rm, s1, proposal2);
    lemma_carried_elim(pre, s1, proposal2);
    // Leaving the round: the best aggregate of phase 2.
    assert forall|r: Id| #[trigger] q.contains(r) implies rstep(pre, r) >= s1 + 1 && ragg(pre, r, s1)
        <= ragg(pre, rm, s1) by {
        let jr = lemma_listed(pre, p, who, rs, r);
        assert(rs[jr].2 <= rs[i].2);
    }
    lemma_adopt3_intro(pre, s1, proposal2, q, rm);
    assert forall|s2: nat| s2 % 4 == 2 && s2 >= 6 && s + 1 >= s2 + 2 implies #[trigger] adopt3(pre, s2, proposal2) by {
        if s2 != s1 {
            assert(s1 >= s2 + 2);
            assert(adopt3(pre, s2, proposal2));
        }
    }
    lemma_carried_intro(pre, s + 1, proposal2);
}

/// **Phase 0, no fast path**: the proposer carries the best first value of step `s`.
pub proof fn lemma_absorb_phase0(
    pre: CState,
    p: Id,
    who: Seq<Id>,
    rs: Seq<(nat, nat, nat)>,
    proposal2: nat,
)
    requires
        inv(pre),
        pre.props.contains_key(p),
        quorum(pre, who.to_set()),
        lists(pre, p, who, rs),
        all_at(rs, pre.props[p].step),
        pre.props[p].step % 4 == 0,
        exists|i: int| #[trigger] max_first(rs, i) && proposal2 == rs[i].1,
    ensures
        0 < proposal2 < packed_bound(),
        carried(pre, pre.props[p].step + 1, proposal2),
{
    let s = pre.props[p].step;
    let q = who.to_set();
    lemma_all_at_fills(pre, p, who, rs);
    let i = choose|i: int| #[trigger] max_first(rs, i) && proposal2 == rs[i].1;
    lemma_answer(pre, p, who, rs, i);
    let rm = who[i];
    assert(proposal2 == rfirst(pre, rm, s));
    let pw = lemma_provenance(pre, rm, s, proposal2);
    lemma_carried_elim(pre, s, proposal2);
    if s == 4 {
        assert forall|r: Id| #[trigger] q.contains(r) implies rstep(pre, r) >= 4 && rfirst(pre, r, 4)
            <= rfirst(pre, rm, 4) by {
            let jr = lemma_listed(pre, p, who, rs, r);
            assert(rs[jr].1 <= rs[i].1);
        }
        lemma_adopt0_intro(pre, proposal2, q, rm);
    }
    assert forall|s2: nat| s2 % 4 == 2 && s2 >= 6 && s + 1 >= s2 + 2 implies #[trigger] adopt3(pre, s2, proposal2) by {
        assert(s >= s2 + 2);
    }
    lemma_carried_intro(pre, s + 1, proposal2);
}

/// **The fast path**: every first value is the leader's proposal, which is chosen.
pub proof fn lemma_absorb_fast(pre: CState, p: Id, who: Seq<Id>, rs: Seq<(nat, nat, nat)>)
    requires
        inv(pre),
        pre.props.contains_key(p),
        quorum(pre, who.to_set()),
        lists(pre, p, who, rs),
        rs.len() > 0,
        all_at(rs, pre.props[p].step),
        pre.props[p].step % 4 == 0,
        all_lead(rs),
    ensures
        fastchosen(pre, rs[0].1),
{
    let s = pre.props[p].step;
    let q = who.to_set();
    lemma_all_at_fills(pre, p, who, rs);
    lemma_answer(pre, p, who, rs, 0);
    let r0 = who[0];
    let x = rs[0].1;
    assert(lead(x));
    assert(x == rfirst(pre, r0, s));
    let p1 = lemma_provenance(pre, r0, s, x);
    assert(s == 4 && pre.props[p1].leader && x == pre.props[p1].init);
    assert forall|r: Id| #[trigger] q.contains(r) implies rstep(pre, r) >= 4 && rfirst(pre, r, 4) == x by {
        let j = lemma_listed(pre, p, who, rs, r);
        assert(lead(rs[j].1));
        let f = rfirst(pre, r, 4);
        assert(f == rs[j].1);
        let p2 = lemma_provenance(pre, r, 4, f);
        assert(pre.props[p2].leader);
        assert(p1 == p2);
    }
    lemma_fastchosen_intro(pre, x, q);
}

/// **A phase-2 decision**: the proposal is chosen.
pub proof fn lemma_absorb_decide(pre: CState, p: Id, who: Seq<Id>, rs: Seq<(nat, nat, nat)>, i: int)
    requires
        inv(pre),
        pre.props.contains_key(p),
        quorum(pre, who.to_set()),
        lists(pre, p, who, rs),
        all_at(rs, pre.props[p].step),
        pre.props[p].step % 4 == 2,
        max_prior(rs, i),
        pre.props[p].proposal == rs[i].2,
    ensures
        chosen(pre, pre.props[p].step, pre.props[p].proposal),
{
    let s = pre.props[p].step;
    let x = pre.props[p].proposal;
    let q = who.to_set();
    lemma_all_at_fills(pre, p, who, rs);
    lemma_answer(pre, p, who, rs, i);
    let ri = who[i];
    assert(pre.sent.contains_key((p, s, ri)));
    assert(sent_ok(pre, p, s, ri));
    assert(pre.sent[(p, s, ri)] == x);
    lemma_sent_at_intro(pre, s, p, ri);
    assert forall|r: Id| #[trigger] q.contains(r) implies rstep(pre, r) >= s && ragg(pre, r, (s - 1) as nat)
        <= x && x <= ragg(pre, r, s) by {
        let j = lemma_listed(pre, p, who, rs, r);
        assert(rs[j].2 <= rs[i].2);
        assert(sent_ok(pre, p, s, r));
    }
    lemma_chosen_intro(pre, s, x, q);
}

/// **Phases 1 and 2 without a decision**: the proposal goes on to the next step.
pub proof fn lemma_absorb_carry_on(pre: CState, p: Id, who: Seq<Id>, rs: Seq<(nat, nat, nat)>)
    requires
        inv(pre),
        pre.props.contains_key(p),
        quorum(pre, who.to_set()),
        lists(pre, p, who, rs),
        all_at(rs, pre.props[p].step),
        pre.props[p].step % 4 == 1 || pre.props[p].step % 4 == 2,
    ensures
        carried(pre, pre.props[p].step + 1, pre.props[p].proposal),
{
    let s = pre.props[p].step;
    let x = pre.props[p].proposal;
    let q = who.to_set();
    lemma_all_at_fills(pre, p, who, rs);
    assert(prop_ok(pre, p));
    lemma_carried_elim(pre, s, x);
    if s % 4 == 1 {
        assert forall|r: Id| #[trigger] q.contains(r) implies x <= ragg(pre, r, s) by {
            let j = lemma_listed(pre, p, who, rs, r);
            assert(sent_ok(pre, p, s, r));
        }
        lemma_below_intro(pre, s, x, q);
    }
    assert forall|s2: nat| s2 % 4 == 2 && s2 >= 6 && s + 1 >= s2 + 2 implies #[trigger] adopt3(pre, s2, x) by {
        assert(s >= s2 + 2);
    }
    lemma_carried_intro(pre, s + 1, x);
}

/// What the proposer goes on with, and what it decides.
pub proof fn lemma_absorb_outcome(
    pre: CState,
    p: Id,
    who: Seq<Id>,
    rs: Seq<(nat, nat, nat)>,
    step2: nat,
    proposal2: nat,
    d: Option<nat>,
)
    requires
        inv(pre),
        pre.props.contains_key(p),
        quorum(pre, who.to_set()),
        lists(pre, p, who, rs),
        absorbed(pre.props[p].step, pre.props[p].proposal, rs, step2, proposal2, d),
    ensures
        d is Some ==> step2 == pre.props[p].step && proposal2 == pre.props[p].proposal,
        d is None ==> step2 > pre.props[p].step && 0 < proposal2 < packed_bound() && carried(
            pre,
            step2,
            proposal2,
        ),
        d is Some ==> decision_ok(pre, d->0),
{
    let old = pre.props[p];
    let s = old.step;
    if !all_at(rs, s) {
        lemma_absorb_catch_up(pre, p, who, rs, step2, proposal2);
    } else if s % 4 == 0 {
        if all_lead(rs) {
            lemma_absorb_fast(pre, p, who, rs);
            assert(fastchosen(pre, rs[0].1));
        } else {
            lemma_absorb_phase0(pre, p, who, rs, proposal2);
        }
    } else if s % 4 == 1 {
        lemma_absorb_carry_on(pre, p, who, rs);
    } else if s % 4 == 2 {
        let i = choose|i: int|
            #[trigger] max_prior(rs, i) && if old.proposal == rs[i].2 {
                step2 == s && proposal2 == old.proposal && d == Some(val(old.proposal))
            } else {
                step2 == s + 1 && proposal2 == old.proposal && d is None
            };
        if old.proposal == rs[i].2 {
            lemma_absorb_decide(pre, p, who, rs, i);
            assert(chosen(pre, s, old.proposal));
        } else {
            assert(prop_ok(pre, p));
            lemma_absorb_carry_on(pre, p, who, rs);
        }
    } else {
        lemma_absorb_phase3(pre, p, who, rs, proposal2);
    }
}

/// **An absorb preserves the invariant.**
pub proof fn lemma_absorb_preserves_inv(
    pre: CState,
    post: CState,
    p: Id,
    who: Seq<Id>,
    rs: Seq<(nat, nat, nat)>,
    step2: nat,
    proposal2: nat,
    d: Option<nat>,
)
    requires
        inv(pre),
        c_absorb(pre, post, p, who, rs, step2, proposal2, d),
    ensures
        inv(post),
{
    let old = pre.props[p];
    let s = old.step;
    assert(prop_ok(pre, p));
    assert(mono(pre, post)) by {
        assert forall|r: Id| #[trigger] pre.recorders.contains(r) implies rec_mono(pre.rec[r], post.rec[r]) by {}
    }
    lemma_absorb_outcome(pre, p, who, rs, step2, proposal2, d);
    let decides = d is Some;
    assert(post.props[p] == PState { step: step2, proposal: proposal2, done: decides, ..old });
    assert forall|pp: Id| #[trigger] post.props.contains_key(pp) implies prop_ok(post, pp) by {
        if pp == p {
            if decides {
                lemma_mono_carried(pre, post, s, old.proposal);
            } else {
                lemma_mono_carried(pre, post, step2, proposal2);
            }
        } else {
            assert(prop_ok(pre, pp));
            lemma_mono_carried(pre, post, pre.props[pp].step, pre.props[pp].proposal);
        }
    }
    assert forall|pp: Id, ss: nat, r: Id| #[trigger] post.sent.contains_key((pp, ss, r)) implies sent_ok(
        post,
        pp,
        ss,
        r,
    ) by {
        assert(sent_ok(pre, pp, ss, r));
        lemma_mono_carried(pre, post, ss, pre.sent[(pp, ss, r)]);
    }
    assert forall|r: Id, t: nat| post.recorders.contains(r) && #[trigger] ragg(post, r, t) != 0 implies sent_by(
        post,
        r,
        t,
        ragg(post, r, t),
    ) by {
        assert(ragg(post, r, t) == ragg(pre, r, t));
        let pw = lemma_provenance(pre, r, t, ragg(pre, r, t));
        lemma_sent_by_intro(post, r, t, pw);
    }
    assert forall|r: Id, t: nat| post.recorders.contains(r) && #[trigger] rfirst(post, r, t) != 0 implies sent_by(
        post,
        r,
        t,
        rfirst(post, r, t),
    ) by {
        assert(rfirst(post, r, t) == rfirst(pre, r, t));
        let pw = lemma_provenance(pre, r, t, rfirst(pre, r, t));
        lemma_sent_by_intro(post, r, t, pw);
    }
    assert forall|pp: Id, ss: nat, r: Id| #[trigger] post.replies.contains_key((pp, ss, r)) implies reply_ok(
        post,
        pp,
        ss,
        r,
    ) by {
        assert(reply_ok(pre, pp, ss, r));
    }
    assert forall|dd: nat| #[trigger] post.decided.contains(dd) implies decision_ok(post, dd) by {
        if pre.decided.contains(dd) {
            lemma_mono_decision(pre, post, dd);
        } else {
            assert(d == Some(dd));
            lemma_mono_decision(pre, post, dd);
        }
    }
}

// ---------------------------------------------------------------------------
// Every reachable state
// ---------------------------------------------------------------------------

/// **Every step preserves the invariant.**
pub proof fn lemma_step_preserves_inv(pre: CState, post: CState, label: CStep)
    requires
        inv(pre),
        c_step(pre, post, label),
    ensures
        inv(post),
{
    match label {
        CStep::Send { p, r, v } => lemma_send_preserves_inv(pre, post, p, r, v),
        CStep::Deliver { p, s, r } => lemma_deliver_preserves_inv(pre, post, p, s, r),
        CStep::Absorb { p, who, rs, step2, proposal2, d } => lemma_absorb_preserves_inv(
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

/// Every state of an execution, up to `k`, satisfies the invariant.
proof fn lemma_trace_satisfies_inv(tr: Seq<CState>, k: int)
    requires
        c_execution(tr),
        0 <= k < tr.len(),
    ensures
        inv(tr[k]),
    decreases k,
{
    lemma_init_satisfies_inv(tr[0]);
    if k > 0 {
        lemma_trace_satisfies_inv(tr, k - 1);
        assert(0 <= k - 1 < tr.len() - 1);
        assert(c_next(tr[k - 1], tr[(k - 1) + 1]));
        assert(tr[(k - 1) + 1] == tr[k]);
        let label = choose|label: CStep| #[trigger] c_step(tr[k - 1], tr[k], label);
        lemma_step_preserves_inv(tr[k - 1], tr[k], label);
    }
}

/// **Every reachable state satisfies the invariant.**
pub proof fn theorem_every_reachable_state_satisfies_the_invariant(c: CState)
    requires
        c_reachable(c),
    ensures
        inv(c),
{
    let tr = choose|tr: Seq<CState>| #[trigger] c_execution(tr) && tr[tr.len() - 1] == c;
    lemma_trace_satisfies_inv(tr, tr.len() - 1);
}

// ---------------------------------------------------------------------------
// Agreement
// ---------------------------------------------------------------------------

/// Two values chosen, at phase-2 steps `s1 <= s2`, propose the same.
proof fn lemma_chosen_agree(c: CState, s1: nat, x1: nat, s2: nat, x2: nat)
    requires
        inv(c),
        chosen(c, s1, x1),
        chosen(c, s2, x2),
        s1 <= s2,
    ensures
        val(x1) == val(x2),
{
    lemma_chosen_elim(c, s1, x1);
    lemma_chosen_elim(c, s2, x2);
    let (p2, r2) = lemma_sent_at_elim(c, s2, x2);
    if s1 == s2 {
        let (p1, r1) = lemma_sent_at_elim(c, s1, x1);
        lemma_chosen_bounds_what_is_sent(c, s1, x1, p2, r2);
        lemma_chosen_bounds_what_is_sent(c, s2, x2, p1, r1);
    } else {
        assert(sent_ok(c, p2, s2, r2));
        lemma_carried_elim(c, s2, x2);
        assert(s2 >= s1 + 2);
        assert(adopt3(c, s1, x2));
        lemma_chosen_and_adopted(c, s1, x1, x2);
    }
}

/// A fast-chosen value and a phase-2 chosen one propose the same.
proof fn lemma_fast_and_chosen_agree(c: CState, x1: nat, s2: nat, x2: nat)
    requires
        inv(c),
        fastchosen(c, x1),
        chosen(c, s2, x2),
    ensures
        val(x1) == val(x2),
{
    lemma_chosen_elim(c, s2, x2);
    let (p2, r2) = lemma_sent_at_elim(c, s2, x2);
    assert(sent_ok(c, p2, s2, r2));
    lemma_carried_elim(c, s2, x2);
    lemma_fastchosen_and_adopted(c, x1, x2);
}

/// **Any two decided values are equal**, in any state the invariant holds of.
pub proof fn lemma_decisions_agree(c: CState, d1: nat, d2: nat)
    requires
        inv(c),
        c.decided.contains(d1),
        c.decided.contains(d2),
    ensures
        d1 == d2,
{
    assert(decision_ok(c, d1));
    assert(decision_ok(c, d2));
    if exists|s: nat, x: nat| #[trigger] chosen(c, s, x) && d1 == val(x) {
        let (s1, x1) = choose|s: nat, x: nat| #[trigger] chosen(c, s, x) && d1 == val(x);
        if exists|s: nat, x: nat| #[trigger] chosen(c, s, x) && d2 == val(x) {
            let (s2, x2) = choose|s: nat, x: nat| #[trigger] chosen(c, s, x) && d2 == val(x);
            if s1 <= s2 {
                lemma_chosen_agree(c, s1, x1, s2, x2);
            } else {
                lemma_chosen_agree(c, s2, x2, s1, x1);
            }
        } else {
            let x2 = choose|x: nat| #[trigger] fastchosen(c, x) && d2 == val(x);
            lemma_fast_and_chosen_agree(c, x2, s1, x1);
        }
    } else {
        let x1 = choose|x: nat| #[trigger] fastchosen(c, x) && d1 == val(x);
        if exists|s: nat, x: nat| #[trigger] chosen(c, s, x) && d2 == val(x) {
            let (s2, x2) = choose|s: nat, x: nat| #[trigger] chosen(c, s, x) && d2 == val(x);
            lemma_fast_and_chosen_agree(c, x1, s2, x2);
        } else {
            let x2 = choose|x: nat| #[trigger] fastchosen(c, x) && d2 == val(x);
            let q1 = lemma_fastchosen_elim(c, x1);
            let q2 = lemma_fastchosen_elim(c, x2);
            let r0 = lemma_quorums_intersect(c, q1, q2);
            assert(rfirst(c, r0, 4) == x1);
            assert(rfirst(c, r0, 4) == x2);
        }
    }
}

/// **Agreement.** In every reachable state, any two decided values are equal: no two
/// proposers decide differently, whatever the network did.
pub proof fn theorem_agreement(c: CState, d1: nat, d2: nat)
    requires
        c_reachable(c),
        c.decided.contains(d1),
        c.decided.contains(d2),
    ensures
        d1 == d2,
{
    theorem_every_reachable_state_satisfies_the_invariant(c);
    lemma_decisions_agree(c, d1, d2);
}

} // verus!
