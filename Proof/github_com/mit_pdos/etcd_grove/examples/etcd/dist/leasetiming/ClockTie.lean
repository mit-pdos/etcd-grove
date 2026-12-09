/-
Lean-first (no Rocq counterpart).

# The KV names' clock is the clock extension's real time (#90, P3)

The server's promise vocabulary (`validUntilK`, `expiryEvK`, `realTimeLbK`, `InvRequest.lean`) is at the KV names'
clock name `Γ.kv.clk`; a client reads the clock extension's real time (`ownRealTime`, `realTimeLb`, at
`gooseClockGlobalGS`'s `timeName`). Coordinator-E's ruling (#84 7551496298): the start (`clusterAllocN`) will choose
`γk.clk := gooseClockGlobalGS.timeName` and `clusterFacts` will carry the equation. Until then the cache's specs take
it as a pure premise, `clockTie Γ.kv` (ledger 2026-12-09, "the cache's specs take the clock tie and S3").

- `clockTie γk`: the extension's real-time ghost state is the KV names' clock, `⟨inferInstance, γk.clk⟩` (the
  name, and the `AllG` instance `realTimeLbK` is stated at: `clk = timeName` alone does not make the two
  `realTimeAuth`s equal, since `gooseClockGlobalGS.allG` is not definitionally `inferInstance`).
- `ownRealTime_K`, `realTimeLbK_lb`: under the tie, the extension's authority and bounds are the KV names'.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.OwnOps
public import GooseLang.Ext.Clock.EnvAssumption

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Clock
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The KV names' clock is the clock extension's real time** (see the file header). -/
def clockTie (γk : KVNames) : Prop :=
  (gooseClockGlobalGS (G := hG.goose_globalGS) : ClockGlobalGS GF) = ⟨inferInstance, γk.clk⟩

/-- Under the tie, the extension's real-time authority is the KV names'. -/
theorem ownRealTime_K (γk : KVNames) (h : clockTie (hG := hG) γk) (τ : Nat) :
    ownRealTime (G := hG.goose_globalGS) τ ⊣⊢ realTimeAuthK (GF := GF) γk τ := by
  unfold clockTie at h
  unfold ownRealTime realTimeAuthK
  rw [h]
  exact .rfl

/-- Under the tie, a real-time bound at the KV names' clock is below the extension's authority. -/
theorem realTimeLbK_lb (γk : KVNames) (h : clockTie (hG := hG) γk) (τ : Nat) (X : Rat) :
    ownRealTime (G := hG.goose_globalGS) τ ∗ realTimeLbK (GF := GF) γk X ⊢ ⌜X ≤ (τ : Rat)⌝ := by
  iintro ⟨Ho, Hl⟩
  ihave Ha := (ownRealTime_K γk h τ).1 $$ Ho
  iapply realTimeAuthK_lb γk τ X
  iframe Ha Hl

end defs

end leasetiming
end EtcdGrove
end Perennial
