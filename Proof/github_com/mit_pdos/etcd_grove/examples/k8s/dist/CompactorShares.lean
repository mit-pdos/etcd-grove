/-
Lean-first (no Rocq counterpart).

# k8s-dist K12 S7 (P3): the compactor workload's shares (`notes/k8s-dist-k12-scope.md`, "K12b-1", P3)

What `CompactorNode.spec cN` and `RunCompactor.spec cO` are instantiated at (DESIGN-K11-0 §4.2). Both are
persistent: every round reuses them.

- `cO addrsL` (the orchestrator, `RunCompactor`): at some net and remote ghost names (`π`, `ρ`), the slot map
  (`mapCtx`) and every machine's compactor service (`svcAddr compSvcG a`, the bytes-only global part:
  `svcAddr_compSvc`), each address's call budget unbounded (`RunCompactor` reports every round to every
  machine: `budUnit` is `True`); `threadBound ≤ 2^30` (`CallAll`'s).
- `cN c addrsL epsL` (client machine `c`, `CompactorNode`): at some `π`, `ρ`, the machine's own service
  (`svcAddr compSvcG addrsL[c]`, what `remote.Serve` takes); the cluster at an auth-off view `Γ` with the
  compactor-capable KV names (`Γ.kv.cmp`, `Γ.kv.cret = 0`: `NewOwn`/`NewShared`'s), its members at the endpoints
  (`membersAt`, `plainEndpoints`: `ConnectRetry` and `cmpClient_of_new`), its KV invariant (`kvInv`, `Sample`'s),
  `threadBound ≤ 2^30`, and the arm's share: the writer's (`c = 0`, `writerShare`), a compactor machine's
  (`1 ≤ c`, `cmpShare`), and, for the shared compactors' machine (`c = compactorMachines - 1`), every endpoint's
  claim for `Γ.kv` (`epOf`, persistent: claimed once at the machine's boot from its own `regAuth ∅`, S8, and
  reused by every round's `NewShared`, whose client's endpoints are `epsL`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorArms
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorWire
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DispatchDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver Net k8s
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The compactor orchestrator's share** (see the file header). -/
def cO (addrsL : List GoString) : IProp GF :=
  iprop(□ (∃ (π : NetProtoGS) (ρ : RemoteGS), ⌜∀ a ∈ addrsL, ρ.bud a = none⌝ ∗
      mapCtx (Gg := hG.goose_globalGS) (I := Nat) ∗
      [∗list] a ∈ addrsL, svcAddr (Gg := hG.goose_globalGS) (compSvcG (GF := GF)) a) ∗
    ⌜threadBound GF ≤ 2 ^ 30⌝)

instance cO_persistent (addrsL : List GoString) : Persistent (cO (hG := hG) addrsL) := by
  unfold cO; infer_instance

/-- **A compactor client machine's share** (see the file header). -/
def cN (c : w64) (addrsL epsL : List GoString) : IProp GF :=
  iprop(□ (∃ (π : NetProtoGS) (ρ : RemoteGS) (Γ : etcd_dist.DistView) (γr : ServerRaftNames),
      ⌜Γ.auth = false ∧ Γ.kv.cmp = true ∧ Γ.kv.cret = 0 ∧ plainEndpoints epsL ∧
        threadBound GF ≤ 2 ^ 30 ∧ epsL.length < 2 ^ 32⌝ ∗
      (∀ a, ⌜addrsL[sint.nat c]? = some a⌝ → svcAddr (Gg := hG.goose_globalGS) (compSvcG (GF := GF)) a) ∗
      etcd_dist.membersAt (Gg := hG.goose_globalGS) epsL Γ ∗ kvInv γr Γ.kv ∗
      (⌜c = W64 0⌝ → ∃ γw, writerShare Γ.kv γw) ∗
      (⌜1 ≤ sint.Z c⌝ → ∃ γ, cmpShare Γ.kv γ) ∗
      (⌜sint.Z c = compactorMachines - 1⌝ → [∗list] ep ∈ epsL, epOf ep Γ.kv (fun _ => iprop(True)))))

instance cN_persistent (c : w64) (addrsL epsL : List GoString) :
    Persistent (cN (hG := hG) c addrsL epsL) := by
  unfold cN; infer_instance

end shares

end k8s_dist
end EtcdGrove
end Perennial
