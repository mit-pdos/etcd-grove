/-
Lean-first (no Rocq counterpart). The lease's real-time vocabulary (etcd-grove#90, S5 stage A,
`notes/lease-timing-s5.md` §11): the real-time expiry bound of a lease's expiry and anchor
(`realExpiry`), and what `Lease.Remaining`'s and `Lease.expired`'s specs say of the clock
(`remainingOf`). The anchor itself (`leaseAnchor`) is in `InvLessor.lean`, with `leaseMeta`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import GooseLang.Ext.Clock.EnvAssumption
public import Proof.go_etcd_io.etcd.server.v3.lease.SatArith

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

/-- The saturating difference is positive only above its subtrahend. -/
theorem subMonoOf_pos {t u : w64} (h : 0 < sint.Z (time.subMonoOf t u)) : sint.Z u < sint.Z t := by
  unfold time.subMonoOf at h
  have hs := sint_sub t u
  have ht := sint_bounds t
  have hu := sint_bounds u
  have hz := sint_bounds (t - u)
  split at h
  · rename_i h1; omega
  · rename_i h1; split at h
    · rename_i h2; exfalso
      have : sint.Z (W64 (-9223372036854775808)) = -9223372036854775808 := by decide
      omega
    · rename_i h2; omega

/-- **A positive `Until` of a monotonic expiry** (the bound form of `Lease.expired`'s false arm, lease timing
stage B): the clock's reading `mono` (at least `r`) less `startNano` `s` is below the expiry's `ext`, so `r` is
below the expiry's monotonic value `ext + s`, if `s ≥ 0` (Go's `startNano` is `runtimeNano() − 1`; Perennial's
`time.isPkgInit_startNano` with `time.nanoOf_pred_nonneg` give it, since `61b3c582c`). -/
theorem until_pos_lt {ext mono s r d : w64} (hd : d = time.subMonoOf ext (time.nanoOf mono - s))
    (hpos : 0 < sint.Z d) (hs : 0 ≤ sint.Z s) (hr : sint.Z r ≤ sint.Z mono) :
    sint.Z r < sint.Z ext + sint.Z s := by
  subst hd
  have hu := subMonoOf_pos hpos
  have hn : 0 < sint.Z (time.nanoOf mono) ∧ sint.Z mono ≤ sint.Z (time.nanoOf mono) := by
    unfold time.nanoOf
    split
    · have : sint.Z (W64 1) = 1 := by decide
      omega
    · omega
  rw [sint_sub_pos hn.1 hs] at hu
  omega

/-- **The saturating difference by a non-negative subtrahend** (lease timing stage B, `Remaining`'s exact value):
the difference, saturated only below at `MinInt64` (it cannot overflow above). -/
theorem subMonoOf_exact {t u : w64} (hu : 0 ≤ sint.Z u) :
    sint.Z (time.subMonoOf t u) = max (sint.Z t - sint.Z u) minI64 := by
  unfold time.subMonoOf
  have hs := sint_sub t u
  have ht := sint_bounds t
  have hb := sint_bounds u
  have hz := sint_bounds (t - u)
  have hm : sint.Z (W64 (-9223372036854775808)) = -9223372036854775808 := by decide
  simp only [minI64]
  split
  · omega
  · split
    · rw [hm]; omega
    · omega

/-- `startNano` (`nanoOf mono0 − 1` of a reading `mono0`) is non-negative and below `nanoOf` of any later reading. -/
theorem startNano_lt_nanoOf {s mono0 mono : w64} (h : s + 1 = time.nanoOf mono0)
    (hr : sint.Z mono0 ≤ sint.Z mono) : 0 ≤ sint.Z s ∧ sint.Z s < sint.Z (time.nanoOf mono) := by
  have hs0 : 0 ≤ sint.Z s := time.nanoOf_pred_nonneg h
  refine ⟨hs0, ?_⟩
  unfold time.nanoOf at h ⊢
  have hm := sint_bounds mono
  split at h
  · have : s = W64 0 := by word
    subst this
    split
    · decide
    · have : sint.Z (W64 0) = 0 := by decide
      omega
  · split
    · omega
    · word

/-- **`Until`'s exact value** (lease timing stage B): with `startNano` `s` below `nanoOf mono` (a later reading's),
`subMonoOf ext (nanoOf mono − s)` is `ext + s − nanoOf mono`, saturated at `MinInt64`. -/
theorem until_exact {ext mono s : w64} (hs : 0 ≤ sint.Z s) (hlt : sint.Z s < sint.Z (time.nanoOf mono)) :
    sint.Z (time.subMonoOf ext (time.nanoOf mono - s)) =
      max (sint.Z ext + sint.Z s - sint.Z (time.nanoOf mono)) minI64 := by
  have hp : 0 < sint.Z (time.nanoOf mono) := by omega
  rw [subMonoOf_exact (by rw [sint_sub_pos hp hs]; omega), sint_sub_pos hp hs]
  congr 1
  omega

end pure

section wallT
variable [GooseExts]

/-- (#90 r51, ledger 2026-12-10 r51) **A wall clock at or past 2125**: nanoseconds below a second and seconds since
year 1 at least `wallLimitSec`'s (2125-01-01, `+ unixToInternal`). Under S3 every `Now()` is before it, so
`time.Until` of a time without a monotonic reading that has it is positive (`time.Until.atomicSpec`). The invariant's
`xWall` (past Go's window, 2157) gives its seconds. -/
def xWallT (e : _root_.Perennial.time.Time) : Prop :=
  sint.Z e.nsecOf < 1000000000 ∧ wallLimitSec + 62135596800 ≤ sint.Z e.secOf

end wallT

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

theorem xS3_iff [S : ExtSemantics clockExt] [ClockSemOk] [hX : HasExt clockExt] :
    xS3 ↔ ClockStepSat ReadingCond := by
  constructor
  · intro h; exact h S
  · intro h S' _ hX'
    have e : S' = S := hX'.sem_eq.symm.trans hX.sem_eq
    subst e
    exact @h

/-- (`xS3` from the instances in scope: at a proof's context use `hS _` for the converse.) -/
theorem xS3.intro [S : ExtSemantics clockExt] [ClockSemOk] [hX : HasExt clockExt] (h : ClockStepSat ReadingCond) :
    xS3 := by
  intro S' _ hX'
  have e : S' = S := hX'.sem_eq.symm.trans hX.sem_eq
  subst e
  exact @h

/-- **What `l.Remaining()`'s result `d` says of the clock**, for the expiry `e` it read and an
anchor `oa` (S2's `realTimeLb`, with the clock extension): `d > 0`, or the deployment premise `leasesNoExpiry` is false and real time has
reached some `τn`, past `e`'s real-time expiry bound (`realExpiry e oa`) if it has one and the clock's readings
satisfy S3's condition (`xS3`, the clock's step restriction: the drift bound between
the anchor and this reading, `Clock.readingDrift`). -/
def remainingOf [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (nx : Bool) (e : _root_.Perennial.time.Time) (oa : Option ClockAnchor) (d : w64) : IProp GF :=
  iprop(⌜0 < sint.Z d⌝ ∨ (⌜nx = false⌝ ∗
    ∃ τn : Nat, realTimeLb τn ∗
      ⌜xS3 → ∀ E, realExpiry e oa = some E → E ≤ (τn : Rat)⌝))

/-- **`Remaining()`'s exact value** (lease timing stage B, §2.1; the sort's `Less`, §2.2): the deployment premise
`leasesNoExpiry` holds (`Remaining` then reads no clock), or `Remaining` read the clock at `mono` (at least the
caller's bound `r`), with `time`'s `startNano` `s`, and under S3 (`xS3`) a monotonic expiry's result is
`e.ext + s − mono`, saturated at `MinInt64` (Go's `subMono`; reached only for an expiry more than `2^63 − mono + s`
ns before the reading). (#90 r17) Under S3 a monotonic expiry's reading is in `(0, 2^62)` (the clock read's
`ReadingCond` bounds; `Promote`'s second loop needs it for `pileInv_pile`). (#90 r45, H1) For a monotonic expiry,
the reading is a reading of this boot at a real time `τ` real time has reached (`Clock.bootReading (mono, τ)`,
`realTimeLb τ`): `Expired`'s seal bounds the sealed entry's `E` with it (`entry_reach_le`). (#90 r51) Under S3 an
expiry without a monotonic reading at or past 2125 (`xWallT`) has a positive result (`time.Until`'s wall branch); (#90 r53)
so has the zero time (`forever`: `Remaining`'s `IsZero` branch, `MaxInt64`). -/
def remainingAt [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (e : _root_.Perennial.time.Time)
    (nx : Bool) (r d : w64) : IProp GF :=
  iprop(⌜nx = true⌝ ∨ ∃ s mono : w64, globalAddr _root_.Perennial.time.startNano ↦□ s ∗
    machineClockLb mono ∗ ⌜sint.Z r ≤ sint.Z mono⌝ ∗
    ⌜xS3 → e.hasMono = true → 0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62⌝ ∗
    ⌜xS3 → e.hasMono = true → sint.Z d = max (sint.Z e.ext' + sint.Z s - sint.Z mono) minI64⌝ ∗
    ⌜xS3 → e.hasMono = false → xWallT e ∨ (e.wall' = W64 0 ∧ e.ext' = W64 0) → 0 < sint.Z d⌝ ∗
    (⌜e.hasMono = false⌝ ∨ ∃ τ : Nat, realTimeLb τ ∗ Clock.bootReading (GF := GF) (mono, τ)))

instance remainingAt_persistent [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (nx : Bool) (e : _root_.Perennial.time.Time) (r d : w64) : Persistent (remainingAt (GF := GF) nx e r d) := by
  unfold remainingAt; infer_instance

/-- **What a positive `Remaining()` says of an earlier bound `r` of the clock** (lease timing stage B, the
bound form): the deployment premise `leasesNoExpiry` holds (`Remaining` then reads no clock), or, for `time`'s
`startNano` `s` (non-negative: Perennial's `time.nanoOf_pred_nonneg` over `time.isPkgInit_startNano`), if
`d > 0` and the expiry `e` has a monotonic reading, then `r` is below `e`'s
monotonic value `e.ext + s` (`until_pos_lt`). -/
def remainingLb (nx : Bool) (e : _root_.Perennial.time.Time) (r d : w64) : IProp GF :=
  iprop(⌜nx = true⌝ ∨ ∃ s : w64, globalAddr _root_.Perennial.time.startNano ↦□ s ∗
    ⌜0 < sint.Z d → e.hasMono = true → sint.Z r < sint.Z e.ext' + sint.Z s⌝)

instance remainingLb_persistent (nx : Bool) (e : _root_.Perennial.time.Time) (r d : w64) :
    Persistent (remainingLb (GF := GF) nx e r d) := by
  unfold remainingLb; infer_instance

/-- **What a lease not found expired says of an earlier bound `r` of the clock** (`Lease.expired`'s false arm,
lease timing stage B): `remainingLb` at a positive result. -/
def notExpiredLb (nx : Bool) (e : _root_.Perennial.time.Time) (r : w64) : IProp GF :=
  iprop(⌜nx = true⌝ ∨ ∃ s : w64, globalAddr _root_.Perennial.time.startNano ↦□ s ∗
    ⌜e.hasMono = true → sint.Z r < sint.Z e.ext' + sint.Z s⌝)

instance notExpiredLb_persistent (nx : Bool) (e : _root_.Perennial.time.Time) (r : w64) :
    Persistent (notExpiredLb (GF := GF) nx e r) := by
  unfold notExpiredLb; infer_instance

theorem remainingLb_pos {nx : Bool} {e : _root_.Perennial.time.Time} {r d : w64} (hd : 0 < sint.Z d) :
    remainingLb (GF := GF) nx e r d ⊢ notExpiredLb nx e r := by
  unfold remainingLb notExpiredLb
  iintro (%h | ⟨%s, #Hs, %H⟩)
  · ileft; ipureintro; exact h
  · iright; iexists s; iframe Hs; ipureintro; exact H hd

end defs

end lease
end EtcdGrove
end Perennial
