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

end glob

end leasetiming
end EtcdGrove
end Perennial
