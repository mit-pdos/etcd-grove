/-
Lean-first (no Rocq counterpart).

# The run bound in the logic, and the arithmetic of a lease's remaining time (etcd-grove#90, D1 (a) P1)

Packet `/shared/tmp/lease-d1a-packet.md` §4, "The fact". A proof over `clockSemStall (etcdLeaseR start)` (the
no-expiry class of `etcdNetExts_robust_leaseClock_cases`, `ClockTransfer.lean`) has `ClockStepSat (etcdLeaseR
start)`; from it:

* `etcdLeaseR_reading`, `etcdLeaseR_run`: S3's `ClockStepSat Clock.ReadingCond` (for `Clock.readingDrift`) and the
  run bound's `ClockStepSat (etcdRunR start)`;
* at a read (`Clock.readAU`'s fact on every restriction): `read_runBound`, the reading's real time `τ' < start +
  leaseRunSpan`; for a kept reading (`Clock.bootReading x`): `bootReading_runBound`;
* `readAU_startLb`: with `realTimeLb start`, a read learns `start ≤ τ'` (the lower bound itself, minted at the
  run's start, is not here: Perennial's clock gives no resource of the initial real time, `globalStart := True`;
  `notes/perennial-changes.md`, "The clock's initial real time");
* `lease.remaining_pos_arith` (and `lease.remaining_pos_pair`, from S3's pairwise bound `clockPairOk`): with the
  anchor `a` of an expiry set by `refresh(extend)` and the reading `r` of `Remaining`, `mono_a + (extend + TTL)·10⁹ −
  mono_r > 0` at `TTL = MaxLeaseTTL`.

Untrusted: lemmas over the trusted definitions (`leaseRunSpan`, `etcdRunR`, `ReadingCond`), none changed. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ClockTransfer
public import GooseLang.Ext.Clock.ReadingDrift

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-! ## The restriction's parts -/

section sat
variable [ExtSemantics clockExt]

/-- **The no-expiry restriction gives S3's**, for `Clock.readingDrift`. -/
theorem etcdLeaseR_reading {start : Nat} (h : ClockStepSat (etcdLeaseR start)) : ClockStepSat Clock.ReadingCond :=
  clockStepSat_mono h (fun _ _ hx => hx.1)

/-- **The no-expiry restriction gives the run bound's.** -/
theorem etcdLeaseR_run {start : Nat} (h : ClockStepSat (etcdLeaseR start)) : ClockStepSat (etcdRunR start) :=
  clockStepSat_mono h (fun _ _ hx => hx.2)

/-- **At a read, under the no-expiry restriction, the reading's real time is below `start + leaseRunSpan`**
(`hR`: `Clock.readAU`'s fact on every restriction the semantics satisfies). -/
theorem read_runBound {start : Nat} {prev : Option (w64 × Nat)} {sec : w64} {nsec : w32} {mono : w64} {τ' : Nat}
    (hR : ∀ R : Option (w64 × Nat) → ClockRead → Prop, ClockStepSat R → R prev (sec, nsec, mono, τ'))
    (hS : ClockStepSat (etcdLeaseR start)) : (τ' : Rat) < (start : Rat) + leaseRunSpan :=
  (hR _ hS).2

end sat

/-- The last reading of a history along which `R` holds satisfies `R`. -/
theorem clockChain_getLast {R : Option (w64 × Nat) → ClockRead → Prop} :
    ∀ {p : Option (w64 × Nat)} {l : List ClockRead} {k : w64 × Nat},
      clockChain R p l → l.getLast?.map ClockRead.key = some k → ∃ q x, x.key = k ∧ R q x
  | _, [], _, _, h => by simp at h
  | p, [x], _, hc, h => ⟨p, x, by simpa using h, hc.1⟩
  | _, _ :: y :: t, _, hc, h => clockChain_getLast (l := y :: t) hc.2 (by simpa [List.getLast?_cons_cons] using h)

/-! ## At a kept reading, and the run's start -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **A kept reading of this boot is below the run bound**, under any restriction `R` that implies it. -/
theorem bootReading_runBoundR {R : Option (w64 × Nat) → ClockRead → Prop} {start : Nat}
    (hRR : ∀ p x, R p x → etcdRunR start p x) (x : w64 × Nat) :
    Clock.bootReading (GF := GF) (hG := hG) x ⊢
      ⌜ClockStepSat R → (x.2 : Rat) < (start : Rat) + leaseRunSpan⌝ := by
  unfold Clock.bootReading
  iintro ⟨%l, -, %h1, %c1⟩
  ipureintro
  intro hS
  obtain ⟨q, y, hk, hy⟩ := clockChain_getLast (c1 _ hS) h1
  have hx : x.2 = y.2.2.2 := by subst hk; rfl
  rw [hx]
  exact hRR q y hy

/-- **A kept reading of this boot is below the run bound, under the no-expiry restriction.** -/
theorem bootReading_runBound (start : Nat) (x : w64 × Nat) :
    Clock.bootReading (GF := GF) (hG := hG) x ⊢
      ⌜ClockStepSat (etcdLeaseR start) → (x.2 : Rat) < (start : Rat) + leaseRunSpan⌝ :=
  bootReading_runBoundR (fun _ _ h => h.2) x

variable [go_gctx : GoGlobalContext]

/-- **With real time past `start`, a read learns that its real time is too** (the anchor's `τ_a ≥ start`). -/
theorem readAU_startLb (start : Nat) (r : w64) (Q : Nat → w64 → IProp GF) :
    realTimeLb (G := hG.goose_globalGS) start ⊢
      Clock.readAU (GF := GF) r Q -∗ Clock.readAU r (fun τ' mono => iprop(Q τ' mono ∗ ⌜start ≤ τ'⌝)) := by
  iintro #Hlb HAU
  unfold Clock.readAU
  iintro %sec %nsec %mono %τ' %prev %hist %Hr %Hp %HR %Hh %Hc #Hm Ho
  ihave ⟨⟨Ho, -⟩, %hτ⟩ := persistent_entails_left (realTimeLb_valid τ' start) $$ [Ho]
  · iframe Ho Hlb
  imod HAU $$ %sec %nsec %mono %τ' %prev %hist %Hr %Hp %HR %Hh %Hc Hm Ho with ⟨Ho, HQ⟩
  imodintro
  dsimp only
  isplitl [Ho]
  · iexact Ho
  isplitl [HQ]
  · iexact HQ
  ipureintro
  exact hτ

end ghost

/-! ## The arithmetic of §4's "The fact" -/

/-- `leaseRunSpan`'s product: `(1 + ρ) · leaseRunSpan = MaxLeaseTTL · 10⁹`. -/
theorem leaseRunSpan_mul : (1 + Clock.rho) * leaseRunSpan = (946080000000000000 : Rat) := by
  unfold leaseRunSpan leaseTTLCapNs Clock.rho
  push_cast
  grind

/-- **A lease's remaining time is positive** (packet §4, "The fact"): the anchor `a = (mono_a, τ_a)` of an expiry set
by `refresh(extend)` (`mono(e) = mono_a + (extend + TTL)·10⁹`) and `Remaining`'s reading `r = (mono_r, τ_r)` of the
same boot, within the drift bound (`hd`), the anchor at or after the run's start (`ha`), the reading within the run
bound (`hr`), `extend ≥ 0` and `TTL = MaxLeaseTTL` give `mono(e) − mono_r > 0`. -/
theorem lease.remaining_pos_arith {start τa τr : Nat} {ma mr extend ttl : Int}
    (hd : ((mr - ma : Int) : Rat) ≤ (1 + Clock.rho) * ((τr : Rat) - (τa : Rat)))
    (ha : start ≤ τa) (hr : (τr : Rat) < (start : Rat) + leaseRunSpan)
    (he : 0 ≤ extend) (ht : ttl = 946080000) :
    0 < ma + (extend + ttl) * 10 ^ 9 - mr := by
  have ha' : (start : Rat) ≤ (τa : Rat) := by exact_mod_cast ha
  have hm := leaseRunSpan_mul
  have hlt : ((mr - ma : Int) : Rat) < (946080000000000000 : Rat) := by
    unfold Clock.rho at hd hm
    grind
  have hC : ((946080000000000000 : Int) : Rat) = (946080000000000000 : Rat) := Rat.intCast_ofNat
  rw [← hC] at hlt
  have hlt' : mr - ma < 946080000000000000 := Rat.intCast_lt_intCast.mp hlt
  subst ht
  have h9 : (10 : Int) ^ 9 = 1000000000 := by decide
  rw [h9]
  omega

/-- **The same, from S3's pairwise bound** (`Clock.readingDrift`'s `clockPairOk`, either real-time order): an anchor
`a` after the reading `r` has `mono_r ≤ mono_a`. -/
theorem lease.remaining_pos_pair {start : Nat} {a r : w64 × Nat} {extend ttl : Int}
    (hp : Clock.clockPairOk a r) (ha : start ≤ a.2) (hr : (r.2 : Rat) < (start : Rat) + leaseRunSpan)
    (he : 0 ≤ extend) (ht : ttl = 946080000) :
    0 < sint.Z a.1 + (extend + ttl) * 10 ^ 9 - sint.Z r.1 := by
  rcases hp with ⟨-, hd⟩ | ⟨hτ, hd⟩
  · unfold Clock.driftOk at hd
    exact lease.remaining_pos_arith hd.2 ha hr he ht
  · unfold Clock.driftOk at hd
    obtain ⟨h1, -⟩ := hd
    have hq : (r.2 : Rat) ≤ (a.2 : Rat) := by exact_mod_cast hτ
    unfold Clock.rho at h1
    have hge : (0 : Rat) ≤ ((sint.Z a.1 - sint.Z r.1 : Int) : Rat) := by grind
    have hge' : 0 ≤ sint.Z a.1 - sint.Z r.1 := by exact_mod_cast hge
    subst ht
    have h9 : (10 : Int) ^ 9 = 1000000000 := by decide
    rw [h9]
    omega

end EtcdGrove
end Perennial

end
