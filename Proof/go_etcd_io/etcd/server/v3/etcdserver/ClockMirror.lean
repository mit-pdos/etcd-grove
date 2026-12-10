/-
Lean-first (no Rocq counterpart).

# The clock tie's mirror: its definitions (#90, P3)

The mirror's definitions, out of `ClockTie.lean` (session 17, the scw note's Session 16 plan (a)) so that the nodes'
invariant (`NodeInv.lean`, below `ClockTie.lean`) can carry it in the node's share `ltNodeShare`. What the mirror is
and why: `ClockTie.lean`'s header (coordinator-E's ruling, #84 7577991271, option (a); `notes/decisions.md`, "The clock
tie is a mirror invariant"; ledger 2026-12-10).

- `clockTieN`: the mirror's namespace.
- `clockMirror c`, `clockTieInv γk`: the mirror at clock name `c` (an authority over `c` at the program's `AllG` at
  some `n`, with the clock extension's `realTimeLb n`), and its invariant at `γk.clk` (persistent).
- `clockMirror_alloc`: a fresh clock name with its mirror (the start's, `ClusterAllocTie.lean`).
- `clockTieInv_raise`: the extension's `realTimeLb τ` gives `realTimeLbK γk τ` (the server's close, #90 s23).

(#90 s23) Moved down from the leasetiming workload (`examples/etcd/dist/leasetiming/`) to the server's defs, names,
namespace and statements unchanged, so that the server's lease proofs (`revokeExpiredLease`'s close, the promise
mints) can use the mirror.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Clock
open go_etcd_io.etcd.server.v3.etcdserver

/-- The mirror's namespace. -/
def clockTieN : Namespace := nroot.@"clockTie"

section glob
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The mirror at clock name `c`**: the authority over `c` (at the program's `AllG`, as `realTimeLbK`'s) at some
`n`, with the clock extension's real time past `n`. -/
def clockMirror (c : GName) : IProp GF :=
  iprop(∃ n : Nat, realTimeAuth ⟨inferInstance, c⟩ n ∗ realTimeLb (G := Gg) n)

/-- **The KV names' clock mirrors the clock extension's real time** (see the file header). -/
def clockTieInv (γk : KVNames) : IProp GF := inv clockTieN (clockMirror γk.clk)

instance clockTieInv_persistent (γk : KVNames) : Persistent (clockTieInv (Gg := Gg) γk) := by
  unfold clockTieInv; infer_instance

/-- The extension's real-time bounds, at `Gg` alone (Perennial's instance also takes a `GooseLocalGS`). -/
instance clockLbG_persistent (n : Nat) : Persistent (realTimeLb (G := Gg) n) := by
  letI := (gooseClockGlobalGS (G := Gg)).allG
  unfold realTimeLb realTimeLbG; infer_instance

instance clockLbG_timeless (n : Nat) : Timeless (realTimeLb (G := Gg) n) := by
  letI := (gooseClockGlobalGS (G := Gg)).allG
  unfold realTimeLb realTimeLbG; infer_instance

instance clockAuthG_timeless (c : GName) (n : Nat) :
    Timeless (realTimeAuth (GF := GF) ⟨Gg.gooseAllG, c⟩ n) := by
  letI := Gg.gooseAllG
  unfold realTimeAuth; infer_instance

instance clockMirror_timeless (c : GName) : Timeless (clockMirror (Gg := Gg) c) := by
  unfold clockMirror; infer_instance

/-- **The start's mirror**: a fresh clock name with its mirror (at `0`). -/
theorem clockMirror_alloc (E : CoPset) :
    ⊢ |={E}=> ∃ c : GName, inv clockTieN (clockMirror (Gg := Gg) c) := by
  istart
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%c, Ha, -⟩
  imod (show ⊢ |==> realTimeLb (G := Gg) 0 by
    letI := (gooseClockGlobalGS (G := Gg)).allG
    unfold realTimeLb realTimeLbG
    exact monoNatLbOwn_0 _) with #H0
  imod (inv_alloc clockTieN E (clockMirror (Gg := Gg) c)) $$ [Ha] with #Hinv
  · inext
    unfold clockMirror
    iexists 0
    iframe H0
    unfold realTimeAuth
    iexact Ha
  imodintro
  iexists c
  iexact Hinv

/-- (#90 s23, `tmp/s23-plan.md` §1) **The mirror rises to a reached real time**: the extension's `realTimeLb τ` makes
the KV-level bound `realTimeLbK γk τ`, no clock read needed (the mirror's authority is monotone, and its invariant asks
only that the extension's real time is past it). What `revokeExpiredLease`'s close takes from `Expired`'s `realTimeLb τn`. -/
theorem clockTieInv_raise (γk : KVNames) (E : CoPset) (hE : (↑clockTieN : CoPset) ⊆ E) (τ : Nat) :
    ⊢ clockTieInv (Gg := Gg) γk -∗ realTimeLb (G := Gg) τ -∗ |={E}=> realTimeLbK γk (τ : Rat) := by
  have := hE
  iintro #Hi #Ht
  unfold clockTieInv
  iinv Hi with >Hm Hclose
  iunfold clockMirror at Hm
  icases Hm with ⟨%n, Ha, #Hn⟩
  unfold realTimeAuth
  by_cases hle : τ ≤ n
  · ihave #Hlb := monoNatLbOwn_get (GF := GF) γk.clk 1 n $$ Ha
    imod Hclose $$ [Ha] with -
    · inext
      unfold clockMirror realTimeAuth
      iexists n
      iframe Ha Hn
    imodintro
    unfold realTimeLbK realTimeLbG
    iexists n
    iframe Hlb
    ipureintro
    exact_mod_cast hle
  · imod (mono_nat_own_update (GF := GF) (γ := γk.clk) τ (by omega)) $$ Ha with ⟨Ha, #Hlb⟩
    imod Hclose $$ [Ha] with -
    · inext
      unfold clockMirror realTimeAuth
      iexists τ
      iframe Ha Ht
    imodintro
    unfold realTimeLbK realTimeLbG
    iexists τ
    iframe Hlb
    ipureintro
    exact Rat.le_refl

/-- (#90 pg43, S7c; design `notes/lease-promise-ghost-s78.md` §1.1 (b)) **A KV-level bound is the extension's**: the
mirror's authority is above every `realTimeLbK` bound, and the extension's real time is past the authority. What
`reachedBy_of_lbK` makes `lease.reachedBy` of. -/
theorem clockTieInv_lower (γk : KVNames) (E : CoPset) (hE : (↑clockTieN : CoPset) ⊆ E) (X : Rat) :
    ⊢ clockTieInv (Gg := Gg) γk -∗ realTimeLbK γk X -∗
      |={E}=> ∃ n : Nat, realTimeLb (G := Gg) n ∗ ⌜X ≤ (n : Rat)⌝ := by
  have := hE
  iintro #Hi #Hx
  unfold clockTieInv
  iinv Hi with >Hm Hclose
  iunfold clockMirror at Hm
  icases Hm with ⟨%n, Ha, #Hn⟩
  unfold realTimeLbK realTimeLbG
  icases Hx with ⟨%n', #Hlb, %hX⟩
  unfold realTimeAuth
  ihave %Hv := monoNatLbOwn_valid (GF := GF) γk.clk 1 n n' $$ Ha Hlb
  imod Hclose $$ [Ha] with -
  · inext
    unfold clockMirror realTimeAuth
    iexists n
    iframe Ha Hn
  imodintro
  iexists n
  iframe Hn
  ipureintro
  exact Rat.le_trans hX (by exact_mod_cast Hv.2)

end glob

/-! ### The mirror without the clock's instances (#90 pg25, S7a; coordinator-E #84 7597332174, R-m)

The server's sections take no clock instances (the reason `clockTieInv` was not in `kvInv`, #84 7586648442), so the
KV invariant's lease-timing conjunct (`leaseTimeInvK`) carries the mirror with the instances quantified, as the
lessor's `xAnchor` does (r44). The quantified instances are **the program's own**, the ones every reading is made at:
`HasExt clockExt` pins the semantics to the program's registered one (`HasExt.sem_eq`), and the definition says so
(its pure conjunct: every semantics with a `HasExt` is that one); `ClockSemOk` and `HasExt` are propositions. So at
the instances in scope of a clock-reading proof, `clockTieX` is `clockTieInv` at those instances (`clockTieX_elim`),
not at some other semantics. -/

section noinst
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The KV names' clock mirrors the program's clock** (instance-free): `clockTieInv γk` at the program's clock
semantics `S` (with `ClockSemOk` and the `HasExt` pinning it), and `S` is the only semantics a `HasExt` admits, so the
instances are the ones the readings use (see the section header). -/
def clockTieX (γk : KVNames) : IProp GF :=
  BIBase.exists fun (S : ExtSemantics clockExt) => BIBase.exists fun (_ : @ClockSemOk S) =>
    BIBase.exists fun (_ : @HasExt _ _ _ clockExt S _) =>
      iprop(⌜∀ S' : ExtSemantics clockExt, @HasExt _ _ _ clockExt S' _ → S' = S⌝ ∗ clockTieInv (Gg := Gg) γk)

instance clockTieX_persistent (γk : KVNames) : Persistent (clockTieX (Gg := Gg) γk) := by
  unfold clockTieX
  refine BI.exists_persistent (h := fun S => ?_) _
  refine BI.exists_persistent (h := fun hok => ?_) _
  refine BI.exists_persistent (h := fun hX => ?_) _
  infer_instance

/-- **The mirror at clock name `c`, instance-free** (`clockTieX` at any KV names whose clock is `c`,
`clockTieXc_kv`): what a start hands the KV invariant's allocation (`leaseTimeInvK_alloc`). -/
def clockTieXc (c : GName) : IProp GF :=
  BIBase.exists fun (S : ExtSemantics clockExt) => BIBase.exists fun (_ : @ClockSemOk S) =>
    BIBase.exists fun (_ : @HasExt _ _ _ clockExt S _) =>
      iprop(⌜∀ S' : ExtSemantics clockExt, @HasExt _ _ _ clockExt S' _ → S' = S⌝ ∗
        inv clockTieN (clockMirror (Gg := Gg) c))

instance clockTieXc_persistent (c : GName) : Persistent (clockTieXc (Gg := Gg) c) := by
  unfold clockTieXc
  refine BI.exists_persistent (h := fun S => ?_) _
  refine BI.exists_persistent (h := fun hok => ?_) _
  refine BI.exists_persistent (h := fun hX => ?_) _
  infer_instance

theorem clockTieXc_kv (γk : KVNames) (c : GName) (h : γk.clk = c) :
    clockTieXc (Gg := Gg) c ⊢ clockTieX (Gg := Gg) γk := by
  subst h
  unfold clockTieXc clockTieX clockTieInv
  exact .rfl

/-- **A start's guarded mirror where the lease mode is not revocable**: nothing to give. -/
theorem clockTieXc_nonRev (lm : lease.Mode) (h : lm ≠ .revocable) (c : GName) :
    ⊢ (⌜lm = .revocable⌝ -∗ clockTieXc (Gg := Gg) c) := by
  iintro %hl
  exact absurd hl h

/-- (#90 pg26, S7a) **`clockTieXc_nonRev` at some clock name**: the guarded mirror a start's caller hands on where its
lease mode is not revocable (`cluster3.StartCluster`'s precondition). -/
theorem clockTieXcE_nonRev (lm : lease.Mode) (h : lm ≠ .revocable) :
    ⊢ ∃ c : GName, (⌜lm = .revocable⌝ -∗ clockTieXc (Gg := Gg) c) := by
  iexists 0
  iapply (clockTieXc_nonRev (Gg := Gg) lm h 0)

end noinst

section elim
variable [GooseExts] [GooseSemantics] [GooseInterp] [S : ExtSemantics clockExt] [hok : ClockSemOk] [hX : HasExt clockExt]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS
include S hok hX

/-- The semantics of a `HasExt clockExt` is the program's: two agree. -/
theorem clockSem_unique (S' : ExtSemantics clockExt) (hX' : @HasExt _ _ _ clockExt S' _) : S' = S :=
  hX'.sem_eq.symm.trans hX.sem_eq

/-- **The instance-free mirror at the instances in scope** (R-m's condition: the instances `clockTieX` quantifies are
these, `clockSem_unique`). -/
theorem clockTieX_elim (γk : KVNames) : clockTieX (Gg := Gg) γk ⊢ clockTieInv (Gg := Gg) γk := by
  unfold clockTieX
  iintro ⟨%S', %hok', %hX', -, #H⟩
  have h : S' = S := hX'.sem_eq.symm.trans hX.sem_eq
  subst h
  iexact H

/-- **The mirror at the instances in scope is the instance-free one** at the start's clock name. -/
theorem clockTieXc_intro (c : GName) : inv clockTieN (clockMirror (Gg := Gg) c) ⊢ clockTieXc (Gg := Gg) c := by
  iintro #H
  unfold clockTieXc
  iexists S, hok, hX
  isplitr
  · ipureintro; exact fun S' hX' => hX'.sem_eq.symm.trans hX.sem_eq
  iexact H

/-- `clockTieInv` at the instances in scope gives the instance-free mirror. -/
theorem clockTieX_intro (γk : KVNames) : clockTieInv (Gg := Gg) γk ⊢ clockTieX (Gg := Gg) γk := by
  unfold clockTieInv
  exact (clockTieXc_intro γk.clk).trans (clockTieXc_kv γk γk.clk rfl)

/-- (#90 pg26, S7a) **A revocable-capable start's guarded mirror**, at the instances in scope: a fresh clock name with
its mirror, guarded (what `leaseexpiry`'s and `authlease`'s `Main` hand their start). -/
theorem clockTieXc_alloc (lm : lease.Mode) (E : CoPset) :
    ⊢ |={E}=> ∃ c : GName, (⌜lm = .revocable⌝ -∗ clockTieXc (Gg := Gg) c) := by
  istart
  imod (clockMirror_alloc (Gg := Gg) E) with ⟨%c, #Hm⟩
  imodintro
  iexists c
  iintro %_
  iapply (clockTieXc_intro (Gg := Gg) c)
  iexact Hm

end elim

section elimH
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (#90 pg27, S7a) **`clockTieXc_alloc` at a `HeapGS`**: its update at the invariants a weakest precondition over
`hG` eliminates (`clockTieXc_alloc`'s, at `GooseGlobalGS.gooseInvGS`, is not one `imod` sees inside such a WP). -/
theorem clockTieXc_allocH (lm : lease.Mode) (E : CoPset) :
    ⊢ |={E}=> ∃ c : GName, (⌜lm = .revocable⌝ -∗ clockTieXc (Gg := hG.goose_globalGS) c) := by
  istart
  imod (clockTieXc_alloc (Gg := hG.goose_globalGS) lm E) with H
  imodintro
  iexact H

/-- (#90 pg38, S7b; coordinator-E #84 7601674157) **`clockTieInv_raise` from the instance-free mirror, at a
`HeapGS`** (as `clockTieXc_allocH`): the extension's `realTimeLb τ` makes the KV-level bound `realTimeLbK γk τ`, at
the invariants a weakest precondition over `hG` eliminates (`leaseFreshRead`'s registration). -/
theorem clockTieX_raiseH (γk : KVNames) (E : CoPset) (hE : (↑clockTieN : CoPset) ⊆ E) (τ : Nat) :
    ⊢ clockTieX (Gg := hG.goose_globalGS) γk -∗ realTimeLb (G := hG.goose_globalGS) τ -∗
      |={E}=> realTimeLbK γk (τ : Rat) := by
  iintro #Hx #Ht
  ihave #Hi := clockTieX_elim (Gg := hG.goose_globalGS) γk $$ Hx
  imod (clockTieInv_raise (Gg := hG.goose_globalGS) γk E hE τ) $$ Hi Ht with #H
  imodintro
  iexact H

end elimH

end leasetiming
end EtcdGrove
end Perennial
