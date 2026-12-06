/-
Lean-first (no Rocq counterpart).
# Real time and the machine clock: the interim ghost vocabulary (etcd-grove#90, S5 stage A)

The Iris vocabulary of the clock (`notes/lease-timing-s5.md` §10-§11), with **S2's names and shapes**
(Perennial branch `lease-clock/2026-12-06` @ 195c7a6bd, `Perennial/GooseLang/Ext/Clock/Specs.lean`), for
the lease proof to start against before that branch is the pin. When it is, this module's definitions
go (S2's take their place: `ownRealTime`, `realTimeLb`, `machineClockLb`, `machineReadingAt`), and so do
the interim axioms (`Proof/time/*Interim.lean`).

* `ownRealTime τ`: the authority of the global real time (S2: in the global state interpretation, lent
  to a reading's update); `realTimeLb τ`: real time has reached `τ` (persistent).
* `machineClockLb r`: this machine's monotonic clock has read at least `r` in this boot (persistent).
* `machineReadingAt n (v, τ)`: this boot's `n`-th reading was the monotonic value `v` (raw, as
  `runtimeNow`'s `mono`; `Time.ext` is `v − startNano`) at real time `τ` (persistent).

They are real Iris ghost state, as S2's (a sorted `monoList` of real times, a `monoNat` counter and a
`monoList` of the boot's readings), except for the ghost **names**, which S2 allocates in its state
interpretation and which are opaque constants here (`interim_realTimeName`,
`interim_machineClockName L`, `interim_machineHistName L`, functions of the machine's local ghost state
`L`, one per machine and boot): the interim axioms speak of them.

**The drift condition is S3's, not S2's.** `clockDriftStep x y` is the bound between two consecutive
readings of a boot (S3's `DriftStepOk`); the interim `time` axioms give it for the reading's previous
one, as S2's `wp_clockNowAU` gives the previous reading. The lease needs it between two readings that
are not consecutive (its anchor and its expiry check), so the interim also states the pairwise law S3's
transfer must supply (`readingDrift.law`, assumed by the interim axiom `interim_readingDrift_law`:
S3's `DriftOk` over all pairs of the boot's readings).

**Real time is `ℚ`** (`Rat`). ρ is `rho = 1/10` (`notes/lease-timing.md`'s ledger, `rhoPpm = 100000`).
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.MonoNat

@[expose] public section

noncomputable section

namespace Perennial
namespace Clock

open Iris Iris.BI

/-- ρ, the clock's drift rate bound: 10% (`notes/lease-timing.md`, "ρ = 10%"). -/
def rho : Rat := 1 / 10

theorem rho_pos : 0 < rho := by unfold rho; grind

/-- **The drift bound** between two readings `x` then `y` (monotonic value, real time) of one machine in
one boot: `(1 − ρ)(τ_y − τ_x) ≤ v_y − v_x ≤ (1 + ρ)(τ_y − τ_x)` (signed values). -/
def driftOk (x y : w64 × Rat) : Prop :=
  (1 - rho) * (y.2 - x.2) ≤ ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ∧
    ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ≤ (1 + rho) * (y.2 - x.2)

/-- **S3's drift step**: the bound between a boot's reading and the next one (S3's `DriftStepOk`, at
`rhoPpm = 100000`). -/
abbrev clockDriftStep (x y : w64 × Rat) : Prop := driftOk x y

/-- **The drift bound between any two readings `x`, `y` of one boot**, in their real-time order: what
the lease needs (its anchor and its expiry check are not consecutive readings), S3's pairwise
`DriftOk` (`interim_readingDrift_law`). -/
def clockPairOk (x y : w64 × Rat) : Prop :=
  (x.2 ≤ y.2 ∧ driftOk x y) ∨ (y.2 ≤ x.2 ∧ driftOk y x)

/-- The real-time lower bound a reading `x` gives on the moment the clock reaches `m`:
`τ_x + (m − v_x)/(1 + ρ)` (the clock runs at most `1 + ρ` times as fast as real time). -/
def reachBound (x : w64 × Rat) (m : Int) : Rat :=
  x.2 + ((m - sint.Z x.1 : Int) : Rat) / (1 + rho)

theorem reachBound_le {x y : w64 × Rat} {m : Int} (hd : driftOk x y) (hm : m ≤ sint.Z y.1) :
    reachBound x m ≤ y.2 := by
  unfold reachBound
  unfold driftOk at hd
  obtain ⟨-, hr⟩ := hd
  have hx' : ((m - sint.Z x.1 : Int) : Rat) ≤ ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) := by
    exact_mod_cast (by omega : m - sint.Z x.1 ≤ sint.Z y.1 - sint.Z x.1)
  unfold rho at hr ⊢
  grind

/-- A later reading `y` (its monotonic value at least `x`'s) within the drift bound of `x` is past the
moment `x` says the clock reaches `m ≤ v_y`. -/
theorem reachBound_le_pair {x y : w64 × Rat} {m : Int} (hp : clockPairOk x y)
    (hv : sint.Z x.1 ≤ sint.Z y.1) (hm : m ≤ sint.Z y.1) : reachBound x m ≤ y.2 := by
  rcases hp with ⟨-, hd⟩ | ⟨hτ, hd⟩
  · exact reachBound_le hd hm
  · apply reachBound_le _ hm
    unfold driftOk at hd ⊢
    obtain ⟨h1, -⟩ := hd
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

/-- `subMono(t, u)` (S2's `time.subMonoOf`): `t − u` as a `Duration`, saturated. -/
def subMonoOf (t u : w64) : w64 :=
  if sint.Z (t - u) < 0 ∧ sint.Z u < sint.Z t then W64 9223372036854775807
  else if 0 < sint.Z (t - u) ∧ sint.Z t < sint.Z u then W64 (-9223372036854775808)
  else t - u

/-- `runtimeNano()` of the monotonic reading `mono` (S2's `time.nanoOf`). -/
def nanoOf (mono : w64) : w64 := if sint.Z mono ≤ 0 then W64 1 else mono

theorem subMonoOf_nonpos {t u : w64} (h : sint.Z (subMonoOf t u) ≤ 0) : sint.Z t ≤ sint.Z u := by
  unfold subMonoOf at h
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

theorem nanoOf_pos {x : w64} (hx : 0 < sint.Z x) : nanoOf x = x := by
  unfold nanoOf; rw [ite_eq_right_iff.mpr (by omega)]

/-- **A clock read a caller keeps** (an anchor): the boot's `n`-th reading, the monotonic value
`mono` at real time `τ`, and `time`'s `startNano` `s` (the reading's `Time.ext` is `mono − s`). -/
structure ClockAnchor where
  n : Nat
  mono : w64
  τ : Rat
  s : w64

end Clock

/-! ## The ghost state (S2's, at interim names) -/

/-- Rationals are countable (for the ghost lists of real times; S2's `Rat.posCountable`). -/
instance Clock.ratPosCountable : Pos.Countable Rat :=
  .ofInjective (fun q => Pos.Countable.encode (q.num, (q.den : Int))) (by
    intro a b h
    have h' : (a.num, (a.den : Int)) = (b.num, (b.den : Int)) := Pos.encode_inj h
    simp only [Prod.mk.injEq] at h'
    exact Rat.ext h'.1 (by exact_mod_cast h'.2))

namespace Clock

open Iris Iris.BI Iris.ProofMode

/-- The ghost counter's value for a monotonic reading `x`: `x + 2^63` (signed; S2's). -/
def readingEnc (x : w64) : Nat := (sint.Z x + 2 ^ 63).toNat

/-- `int64`'s minimum, below every reading (S2's `clockMinReading`). -/
def clockMinReading : w64 := W64 (-9223372036854775808)

/-- **Interim (trusted): the ghost name of the global real time** (S2: `ClockGlobalGS.timeName`). -/
opaque interim_realTimeName : GName

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **Interim (trusted): the ghost name of a machine's clock counter in one boot** (S2:
`ClockGS.name`), a function of the machine's local ghost state. -/
opaque interim_machineClockName (L : GooseLocalGS GF) : GName

/-- **Interim (trusted): the ghost name of a machine's readings in one boot** (S2:
`ClockGS.histName`). -/
opaque interim_machineHistName (L : GooseLocalGS GF) : GName

/-- **The real time is `τ`**: the authority over the sorted list of real times, which ends at `τ`. -/
def ownRealTime (τ : Rat) : IProp GF :=
  iprop(∃ ts : List Rat, monoListAuthOwn interim_realTimeName 1 ts ∗
    ⌜ts.getLast? = some τ ∧ ts.Pairwise (· ≤ ·)⌝)

/-- **Real time has reached `τ`** (persistent). -/
def realTimeLb (τ : Rat) : IProp GF :=
  iprop(∃ ts : List Rat, monoListLbOwn interim_realTimeName ts ∗ ⌜∃ t, t ∈ ts ∧ τ ≤ t⌝)

/-- **This machine's monotonic clock has read at least `r` in this boot** (signed; persistent). -/
def machineClockLb (r : w64) : IProp GF :=
  monoNatLbOwn (interim_machineClockName hG.goose_localGS) (readingEnc r)

/-- **This boot's `n`-th reading** (from 0) was the monotonic value `vτ.1` at real time `vτ.2`
(persistent). -/
def machineReadingAt (n : Nat) (vτ : w64 × Rat) : IProp GF :=
  monoListIdxOwn (interim_machineHistName hG.goose_localGS) n vτ

instance realTimeLb_persistent (τ : Rat) : Persistent (realTimeLb (GF := GF) τ) := by
  unfold realTimeLb; infer_instance

instance machineClockLb_persistent (r : w64) : Persistent (machineClockLb (GF := GF) r) := by
  unfold machineClockLb; infer_instance

instance machineReadingAt_persistent (n : Nat) (vτ : w64 × Rat) :
    Persistent (machineReadingAt (GF := GF) n vτ) := by
  unfold machineReadingAt; infer_instance

/-! ### Laws (S2's, proved over the same constructions) -/

/-- A sorted list's elements are at most its last one. -/
theorem le_of_sorted_last {ts : List Rat} {τ t : Rat} (hs : ts.Pairwise (· ≤ ·))
    (hl : ts.getLast? = some τ) (ht : t ∈ ts) : t ≤ τ := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rcases List.mem_append.mp ht with ht | ht
  · exact (List.pairwise_append.mp hs).2.2 t ht τ (List.mem_singleton_self τ)
  · rw [List.mem_singleton.mp ht]; exact Rat.le_refl

/-- A bound of the real time is below it. -/
theorem realTimeLb_valid (τ τ0 : Rat) :
    ownRealTime (GF := GF) τ ∗ realTimeLb τ0 ⊢ ⌜τ0 ≤ τ⌝ := by
  unfold ownRealTime realTimeLb
  iintro ⟨⟨%ts, Ha, %Hts⟩, ⟨%ls, Hl, %Hls⟩⟩
  ihave %Hp := mono_list_auth_lb_valid _ _ _ _ $$ Ha Hl
  ipureintro
  obtain ⟨t, ht, hle⟩ := Hls
  exact Rat.le_trans hle (le_of_sorted_last Hts.2 Hts.1 (Hp.2.subset ht))

/-- The real time is a bound of itself. -/
theorem ownRealTime_lb (τ : Rat) : ownRealTime (GF := GF) τ ⊢ realTimeLb τ := by
  unfold ownRealTime realTimeLb
  iintro ⟨%ts, Ha, %Hts⟩
  ihave Hl := monoListLbOwn_get _ _ _ $$ Ha
  iexists ts
  iframe Hl
  ipureintro
  exact ⟨τ, List.mem_of_getLast? Hts.1, Rat.le_refl⟩

/-- A bound of the real time is one of every earlier time. -/
theorem realTimeLb_le {τ τ' : Rat} (h : τ' ≤ τ) : realTimeLb (GF := GF) τ ⊢ realTimeLb τ' := by
  unfold realTimeLb
  iintro ⟨%ts, Hl, %Hts⟩
  iexists ts
  iframe Hl
  ipureintro
  obtain ⟨t, ht, hle⟩ := Hts
  exact ⟨t, ht, Rat.le_trans h hle⟩

/-- Every boot has a first bound: `int64`'s minimum (S2's `machineClockLb_min`). -/
theorem machineClockLb_min : ⊢ |==> machineClockLb (GF := GF) clockMinReading := by
  unfold machineClockLb
  rw [show readingEnc clockMinReading = 0 by decide]
  exact monoNatLbOwn_0 _

/-- A boot's reading is unique. -/
theorem machineReadingAt_agree (n : Nat) (a b : w64 × Rat) :
    machineReadingAt (GF := GF) n a ∗ machineReadingAt n b ⊢ ⌜a = b⌝ := by
  unfold machineReadingAt
  iintro ⟨H1, H2⟩
  iapply mono_list_idx_agree $$ H1 H2

/-! ### A read's atomic update -/

section au
variable [go_gctx : GoGlobalContext]

include hG in
/-- **A clock read's atomic update** (the caller's part of the interim `time.Now`/`time.Until` specs),
S2's `wp_clockNowAU`'s, with S3's part: at the reading's real time `τ'`, with `ownRealTime τ'`, the
caller learns the monotonic reading `mono` (at least the bound `r` it held), its place `n` among the
boot's readings (`machineReadingAt n (mono, τ')`), and the previous one `(v, τ)` with `v ≤ mono` and
`τ ≤ τ'` (S2) and `clockDriftStep (v, τ) (mono, τ')` (**S3**), none if `n = 0`. It keeps
`Q τ' n mono`. -/
def readAU (r : w64) (Q : Rat → Nat → w64 → IProp GF) : IProp GF :=
  iprop(∀ (mono : w64) (τ' : Rat) (n : Nat), ⌜sint.Z r ≤ sint.Z mono⌝ -∗
    machineReadingAt n (mono, τ') -∗
    (⌜n = 0⌝ ∨ ∃ (v : w64) (τ : Rat), machineReadingAt (n - 1) (v, τ) ∗
      ⌜sint.Z v ≤ sint.Z mono ∧ τ ≤ τ' ∧ clockDriftStep (v, τ) (mono, τ')⌝) -∗
    ownRealTime τ' ={⊤}=∗ ownRealTime τ' ∗ Q τ' n mono)

/-- The read's atomic update of a caller that needs nothing at the read. -/
theorem readAU_true (r : w64) : ⊢ readAU (GF := GF) r (fun _ _ _ => iprop(True)) := by
  unfold readAU
  iintro %mono %τ' %n %Hr #Hn Hprev Ho
  imodintro
  iframe Ho

end au

/-- **The drift bound between any two readings of a boot** (S3's `DriftOk`, transferred: stated
here, assumed by the interim axiom `interim_readingDrift_law`). -/
abbrev readingDrift.law : Prop :=
  ∀ (i j : Nat) (x y : w64 × Rat),
    machineReadingAt (GF := GF) i x ∗ machineReadingAt j y ⊢ ⌜clockPairOk x y⌝

end ghost

end Clock
end Perennial
