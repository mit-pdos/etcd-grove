/-
Lean-first (no Rocq counterpart).
# Real time and the machine clock: the lease's clock vocabulary (etcd-grove#90, S5)

The lease proof's clock vocabulary over **S2's** clock extension (Perennial branch
`lease-clock/2026-12-06` @ 5519c6f70, `Perennial/GooseLang/Ext/Clock/Specs.lean`, the minimal state of
2026-12-07: real time `ClockGlobal.now : Nat` in nanoseconds, a machine's `ClockLocal.last`, its boot's
last reading with its real time). S2's ghost state: `ownRealTime τ` (the real time's authority, in the
global state interpretation, lent to a reading's update), `realTimeLb τ` (real time has reached `τ`),
`machineClockLb r` (this boot's clock has read at least `r`), the last two persistent; and
`time.subMonoOf`/`time.nanoOf` (`Perennial/Proof/time/Base.lean`). This module holds what S2 does not give:

* the drift bound (pure): `rho = 1/10`, `driftOk`, `clockDriftStep` (S3's step), `clockPairOk`,
  `reachBound` and their lemmas, and the `int64` lemmas of the readings;
* `ClockAnchor`, a reading a caller keeps, and `bootReading`, its ghost token;
* `readAU r Q`, a read's atomic update as the lease's callers give it: S2's `wp_clockNowAU` update (the
  boot's previous reading, and every `R` the clock's semantics satisfies at the step, `ClockStepSat`);
* `readingDrift.law`, **the drift bound between any two readings of one boot**, which S2 does not keep
  the history to give: a `sorry` (`Proof/time/ClockDriftInterim.lean`, `notes/lease-timing-s5.md` §13-§14).

**Real time is `Nat` nanoseconds** (S2's `ClockGlobal.now`); the drift bounds' arithmetic is in `ℚ`
through casts. ρ is `rho = 1/10` (`notes/lease-timing.md`'s ledger, `rhoPpm = 100000`). `rho` and
`driftOk` are also the vocabulary of S3's environment assumption (`Clock.EnvAssumption`,
`EnvAssumption.lean`), so trusted definitions as that file is.
-/
module

public import Perennial.GooseLang.Ext.Clock.Specs
public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace Clock

open Iris Iris.BI

/-- ρ, the clock's drift rate bound: 10% (`notes/lease-timing.md`, "ρ = 10%"). -/
def rho : Rat := 1 / 10

theorem rho_pos : 0 < rho := by unfold rho; grind

/-- **The drift bound** between two readings `x` then `y` (monotonic value in nanoseconds, real time in
nanoseconds) of one machine in one boot: `(1 − ρ)(τ_y − τ_x) ≤ v_y − v_x ≤ (1 + ρ)(τ_y − τ_x)` (signed
values; the arithmetic in `ℚ`, so `τ_y − τ_x` is the real difference, negative if `y` is the earlier). -/
def driftOk (x y : w64 × Nat) : Prop :=
  (1 - rho) * ((y.2 : Rat) - (x.2 : Rat)) ≤ ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ∧
    ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ≤ (1 + rho) * ((y.2 : Rat) - (x.2 : Rat))

/-- **S3's drift step**: the bound between a boot's reading and the next one (S3's `DriftStepOk`, at
`rhoPpm = 100000`). -/
abbrev clockDriftStep (x y : w64 × Nat) : Prop := driftOk x y

/-- **The drift bound between any two readings `x`, `y` of one boot**, in their real-time order: what
the lease needs (its anchor and its expiry check are not consecutive readings), S3's pairwise
`DriftOk` (`interim_readingDrift_law`). -/
def clockPairOk (x y : w64 × Nat) : Prop :=
  (x.2 ≤ y.2 ∧ driftOk x y) ∨ (y.2 ≤ x.2 ∧ driftOk y x)

/-- The real-time lower bound a reading `x` gives on the moment the clock reaches `m`:
`τ_x + (m − v_x)/(1 + ρ)` (the clock runs at most `1 + ρ` times as fast as real time). -/
def reachBound (x : w64 × Nat) (m : Int) : Rat :=
  (x.2 : Rat) + ((m - sint.Z x.1 : Int) : Rat) / (1 + rho)

theorem reachBound_le {x y : w64 × Nat} {m : Int} (hd : driftOk x y) (hm : m ≤ sint.Z y.1) :
    reachBound x m ≤ (y.2 : Rat) := by
  unfold reachBound
  unfold driftOk at hd
  obtain ⟨-, hr⟩ := hd
  have hx' : ((m - sint.Z x.1 : Int) : Rat) ≤ ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) := by
    exact_mod_cast (by omega : m - sint.Z x.1 ≤ sint.Z y.1 - sint.Z x.1)
  unfold rho at hr ⊢
  grind

/-- A later reading `y` (its monotonic value at least `x`'s) within the drift bound of `x` is past the
moment `x` says the clock reaches `m ≤ v_y`. -/
theorem reachBound_le_pair {x y : w64 × Nat} {m : Int} (hp : clockPairOk x y)
    (hv : sint.Z x.1 ≤ sint.Z y.1) (hm : m ≤ sint.Z y.1) : reachBound x m ≤ (y.2 : Rat) := by
  rcases hp with ⟨-, hd⟩ | ⟨hτ, hd⟩
  · exact reachBound_le hd hm
  · apply reachBound_le _ hm
    unfold driftOk at hd ⊢
    obtain ⟨h1, -⟩ := hd
    have hq : (y.2 : Rat) ≤ (x.2 : Rat) := by exact_mod_cast hτ
    unfold rho at h1 ⊢
    have hge : (0 : Rat) ≤ ((sint.Z x.1 - sint.Z y.1 : Int) : Rat) := by grind
    have hge' : 0 ≤ sint.Z x.1 - sint.Z y.1 := by exact_mod_cast hge
    have h0 : sint.Z x.1 - sint.Z y.1 = 0 := by omega
    have h0' : sint.Z y.1 - sint.Z x.1 = 0 := by omega
    rw [h0] at h1
    rw [h0']
    simp only [Rat.intCast_zero] at h1 ⊢
    constructor <;> grind

/-! ### `int64` arithmetic of the readings -/

theorem sint_bounds (x : w64) : -2 ^ 63 ≤ sint.Z x ∧ sint.Z x < 2 ^ 63 := by
  have h1 := BitVec.le_toInt x
  have h2 := @BitVec.toInt_lt 64 x
  unfold sint.Z
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- A difference of `int64`s is the mathematical one, or off by `2^64`. -/
theorem sint_sub (x y : w64) :
    sint.Z (x - y) = sint.Z x - sint.Z y ∨ sint.Z (x - y) = sint.Z x - sint.Z y - 2 ^ 64 ∨
      sint.Z (x - y) = sint.Z x - sint.Z y + 2 ^ 64 := by
  have hx := sint_bounds x
  have hy := sint_bounds y
  have hz := sint_bounds (x - y)
  have e : sint.Z (x - y) = (sint.Z x - sint.Z y).bmod (2 ^ 64) := by
    unfold sint.Z; exact BitVec.toInt_sub
  rw [e] at hz ⊢
  rw [Int.bmod_def] at hz ⊢
  split <;> omega

/-! The saturating difference and `runtimeNano()` are S2's `time.subMonoOf` and `time.nanoOf`
(`Perennial/Proof/time/Base.lean`); their lemmas the lease needs: -/
theorem subMonoOf_nonpos {t u : w64} (h : sint.Z (time.subMonoOf t u) ≤ 0) : sint.Z t ≤ sint.Z u := by
  unfold time.subMonoOf at h
  have hs := sint_sub t u
  have ht := sint_bounds t
  have hu := sint_bounds u
  split at h
  · exfalso
    have : sint.Z (W64 9223372036854775807) = 9223372036854775807 := by decide
    omega
  · rename_i h1; split at h
    · rename_i h2; omega
    · rename_i h2; omega

/-- Without wrap-around: a positive reading less a non-negative one. -/
theorem sint_sub_pos {x y : w64} (hx : 0 < sint.Z x) (hy : 0 ≤ sint.Z y) :
    sint.Z (x - y) = sint.Z x - sint.Z y := by
  have hs := sint_sub x y
  have h1 := sint_bounds x
  have h2 := sint_bounds y
  have h3 := sint_bounds (x - y)
  omega

theorem nanoOf_pos {x : w64} (hx : 0 < sint.Z x) : time.nanoOf x = x := by
  unfold time.nanoOf; rw [ite_eq_right_iff.mpr (by omega)]

/-- **A clock read a caller keeps** (an anchor): the monotonic value `mono` at real time `τ`
(nanoseconds), and `time`'s `startNano` `s` (the reading's `Time.ext` is `mono − s`). -/
structure ClockAnchor where
  mono : w64
  τ : Nat
  s : w64


/-- The pairwise bound of two readings in real-time order is the bound from the first to the second
(equal real times: equal readings). -/
theorem driftOk_of_pair {x y : w64 × Nat} (hτ : x.2 ≤ y.2) (hp : clockPairOk x y) : driftOk x y := by
  rcases hp with ⟨-, hd⟩ | ⟨hτ', hd⟩
  · exact hd
  · have he : y.2 = x.2 := Nat.le_antisymm hτ' hτ
    unfold driftOk at hd ⊢
    rw [he] at hd ⊢
    obtain ⟨h1, h2⟩ := hd
    simp only [Rat.sub_self, Rat.mul_zero] at h1 h2 ⊢
    have h1' : (0 : Int) ≤ sint.Z x.1 - sint.Z y.1 := by exact_mod_cast h1
    have h2' : sint.Z x.1 - sint.Z y.1 ≤ (0 : Int) := by exact_mod_cast h2
    have h0 : sint.Z y.1 - sint.Z x.1 = 0 := by omega
    rw [h0]
    simp

end Clock

namespace Clock

open Iris Iris.BI Iris.ProofMode

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **A reading of this boot, as a token** (persistent): this boot's clock has read at least `x.1`
and real time has reached `x.2`. S2 keeps no history of the boot's readings, so this is not evidence
that `x` *was* a reading: it is the interim token the drift law (`readingDrift.law`, a `sorry`) is
stated over, to be replaced by a history fragment once the bound comes from the read
(`notes/lease-timing-s5.md` §14). -/
def bootReading (x : w64 × Nat) : IProp GF :=
  iprop(machineClockLb (L := hG.goose_localGS) x.1 ∗ realTimeLb (G := hG.goose_globalGS) x.2)

instance bootReading_persistent (x : w64 × Nat) : Persistent (bootReading (GF := GF) (hG := hG) x) := by
  unfold bootReading; infer_instance

/-! ### A read's atomic update -/

section au
variable [go_gctx : GoGlobalContext]

include hG in
/-- **A clock read's atomic update** (the caller's part of `time.Now.atomicSpec` and
`time.Until.atomicSpec`): S2's `wp_clockNowAU` update. At the reading's real time `τ'` (nanoseconds),
with `ownRealTime τ'`, the caller learns the monotonic reading `mono` (at least the bound `r` it held),
the boot's previous reading `prev` (`none` for the boot's first; `mono` and `τ'` at least its), and
`R prev (mono, τ')` for every condition `R` the clock's semantics satisfies at every reading
(`ClockStepSat R`: over a semantics restricted by S3's drift step, that step). It keeps `Q τ' mono`. -/
def readAU (r : w64) (Q : Nat → w64 → IProp GF) : IProp GF :=
  iprop(∀ (mono : w64) (τ' : Nat) (prev : Option (w64 × Nat)), ⌜sint.Z r ≤ sint.Z mono⌝ -∗
    ⌜∀ v τ, prev = some (v, τ) → sint.Z v ≤ sint.Z mono ∧ τ ≤ τ'⌝ -∗
    ⌜∀ R : Option (w64 × Nat) → w64 × Nat → Prop, ClockStepSat R → R prev (mono, τ')⌝ -∗
    ownRealTime τ' ={⊤}=∗ ownRealTime τ' ∗ Q τ' mono)

/-- The read's atomic update of a caller that needs nothing at the read. -/
theorem readAU_true (r : w64) : ⊢ readAU (GF := GF) r (fun _ _ => iprop(True)) := by
  unfold readAU
  iintro %mono %τ' %prev %Hr %Hp %HR Ho
  imodintro
  iframe Ho

end au

/-- **The drift bound between any two readings of a boot**, over the interim token `bootReading`.
**Not true as stated** (the tokens are lower bounds, not readings: `bootReading (clockMinReading, 0)`
always holds), so it is only a `sorry` (`interim_readingDrift_law`, `Proof/time/ClockDriftInterim.lean`),
never an axiom: the bound must come from the read itself, over a history S2's state interpretation keeps
(`notes/lease-timing-s5.md` §13-§14). -/
abbrev readingDrift.law : Prop :=
  ∀ (x y : w64 × Nat), bootReading (GF := GF) (hG := hG) x ∗ bootReading (GF := GF) (hG := hG) y ⊢
    ⌜clockPairOk x y⌝

end ghost

end Clock
end Perennial
