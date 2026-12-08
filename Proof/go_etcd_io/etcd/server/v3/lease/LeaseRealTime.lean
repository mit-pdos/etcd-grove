/-
Lean-first (no Rocq counterpart). The lease's real-time vocabulary (etcd-grove#90, S5 stage A,
`notes/lease-timing-s5.md` §11): the real-time expiry bound of a lease's expiry and anchor
(`realExpiry`), and what `Lease.Remaining`'s and `Lease.expired`'s specs say of the clock
(`remainingOf`). The anchor itself (`leaseAnchor`) is in `InvLessor.lean`, with `leaseMeta`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import GooseLang.Ext.Clock.EnvAssumption

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Clock

section pure
variable [GooseExts]

/-- **The real-time expiry bound** of the expiry `e` computed from the anchor `oa`: with an anchor
`a` (a reading `mono` at real time `τ`, `startNano` `s`) and a monotonic reading in `e` (Go keeps it
unless the wall clock or the reading overflows, `Time.Add`), the time at which the clock reaches
`e.ext + s` by `a`'s drift bound, `τ + (e.ext + s − mono)/(1 + ρ)` (`Clock.reachBound`); otherwise
no bound (`none`). It also needs `s ≥ 0` and `mono > 0` (Go's: `startNano` is `runtimeNano() − 1`,
readings are positive), with which `int64` arithmetic on readings does not wrap. -/
def realExpiry (e : _root_.Perennial.time.Time) (oa : Option ClockAnchor) : Option Rat :=
  match oa with
  | some a =>
    if e.hasMono = true ∧ 0 ≤ sint.Z a.s ∧ 0 < sint.Z a.mono then
      some (reachBound (a.mono, a.τ) (sint.Z e.ext' + sint.Z a.s))
    else none
  | none => none

/-- A reading `(mono, τ')` of the same boot as the anchor, within its drift bound, at least its
value, with the same `startNano`, at which `Until` of the expiry `e` gave `d ≤ 0`: real time `τ'` is
past `e`'s real-time expiry bound. -/
theorem realExpiry_le {e : _root_.Perennial.time.Time} {oa : Option ClockAnchor} {mono s d : w64}
    {τ' : Nat}
    (ha : ∀ a, oa = some a → clockPairOk (a.mono, a.τ) (mono, τ') ∧ sint.Z a.mono ≤ sint.Z mono ∧
      s = a.s)
    (hd : e.hasMono = true → d = time.subMonoOf e.ext' (time.nanoOf mono - s)) (hnp : sint.Z d ≤ 0) :
    ∀ E, realExpiry e oa = some E → E ≤ (τ' : Rat) := by
  intro E hE
  unfold realExpiry at hE
  cases oa with
  | none => simp at hE
  | some a =>
    simp only at hE
    by_cases hc : e.hasMono = true ∧ 0 ≤ sint.Z a.s ∧ 0 < sint.Z a.mono
    · rw [if_pos hc] at hE
      cases hE
      obtain ⟨hm, hs, hpos⟩ := hc
      obtain ⟨hp, hv, rfl⟩ := ha a rfl
      have h1 := hd hm
      have h2 : sint.Z e.ext' ≤ sint.Z (time.nanoOf mono - a.s) := subMonoOf_nonpos (h1 ▸ hnp)
      rw [nanoOf_pos (by omega), sint_sub_pos (by omega) hs] at h2
      exact reachBound_le_pair hp hv (by simp only; omega)
    · rw [if_neg hc] at hE; cases hE

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A caller's optional share of `l.expiry` at `e` (`Lease.Remaining`'s: the lessor's half, with
which the expiry `Remaining` reads is the lessor's). -/
def expiryFrag (l : Loc) : Option (DFrac × _root_.Perennial.time.Time) → IProp GF
  | none => iprop(True)
  | some (dq, e) => iprop(lsF go!"expiry" l ↦{dq} e)

/-- A lent share of `l.expiry` is at the value of any other share. -/
theorem expiryFrag_agree (l : Loc) (oe : Option (DFrac × _root_.Perennial.time.Time))
    (dq : DFrac) (e : _root_.Perennial.time.Time) :
    expiryFrag (GF := GF) l oe ∗ lsF go!"expiry" l ↦{dq} e ⊢
      ⌜∀ p, oe = some p → p.2 = e⌝ ∗ expiryFrag l oe ∗ lsF go!"expiry" l ↦{dq} e := by
  rcases oe with _ | ⟨dq0, e0⟩ <;> simp only [expiryFrag]
  · iintro ⟨-, He⟩
    isplitr
    · ipureintro; intro p hp; cases hp
    isplitr
    · itrivial
    iexact He
  · iintro ⟨Hf, He⟩
    icombine He Hf gives %Heq
    isplitr
    · ipureintro; intro p hp; cases hp; exact Heq.symm
    isplitl [Hf]
    · iexact Hf
    iexact He

/-- **What `l.Remaining()`'s result `d` says of the clock**, for the expiry `e` it read and an
anchor `oa` (S2's `realTimeLb`, with the clock extension): `d > 0`, or the deployment premise `leasesNoExpiry` is false and real time has
reached some `τn`, past `e`'s real-time expiry bound (`realExpiry e oa`) if it has one and the clock's readings
satisfy S3's condition (`ClockStepSat Clock.ReadingCond`, the clock's step restriction: the drift bound between
the anchor and this reading, `Clock.readingDrift`). -/
def remainingOf [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (e : _root_.Perennial.time.Time) (oa : Option ClockAnchor) (d : w64) : IProp GF :=
  iprop(⌜0 < sint.Z d⌝ ∨ (⌜¬ leasesNoExpiry⌝ ∗
    ∃ τn : Nat, realTimeLb τn ∗
      ⌜ClockStepSat ReadingCond → ∀ E, realExpiry e oa = some E → E ≤ (τn : Rat)⌝))

end defs

end lease
end EtcdGrove
end Perennial
