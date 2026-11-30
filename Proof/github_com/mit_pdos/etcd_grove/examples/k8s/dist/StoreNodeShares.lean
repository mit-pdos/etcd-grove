/-
Lean-first (no Rocq counterpart).
# k8s-dist K12b-12: a store API server machine's share (S6, `notes/k8s-dist-k12-scope.md`, "K12b-10 plan" (b))

What `StoreNode.spec sN` is instantiated at. Persistent: every machine and every `remote.Serve` goroutine
reuses it. `sN w a addrsL epsL` (API server machine `a`, `StoreNode`): at some net and remote ghost names
(`π`, `ρ`), an auth-off cluster view `Γ` whose members are at the endpoints `epsL` (`membersAt`,
`plainEndpoints`: the machine's `kubernetes.New` of `Rotate(epsL, a)`, as the compactor's `cmpClient_of_new`),
and the store's pieces `Serve.spec` takes that do not depend on the machine (`StoreShares`, `cfgWith`): at the
orchestrator's configuration `c0 := storeCfgK kc0 cl0 K0 mt0 lt0 γh` and seeded state `g0`, the store's
invariant `kInvD γ c0 g0 γs γsh σ₀` (allocated: its `σ₀.rev + receiptBound GF ≤ 2 ^ 61` is inside it, discharged
where S8 allocates it), the cluster's prefix history `kvPfxHP Γ.kv regP γs (fun _ => True) γsh σ₀` and a lower
bound `monoListLbOwn γsh l0` of its changes; and, for each client `c` the machine serves (`c mod A = a`, `A` the
API server count), the store service at `addrsL[c]` (`svcAddr`, `remote.Serve`'s) whose slot update is
`storeUpdD` at the orchestrator's `c0` (`inOk := storeInOk c0 g0`, `srvOk := srvAnsOk c0 g0`, `factsOf` the
answers' facts: what `storeServe_op` runs). Pure: `threadBound GF ≤ 2 ^ 30 - 1` (`Serve.spec`'s and
`NewStoreOnly.spec`'s) and `g0`'s floor below its history (`Serve.spec`'s), and fewer than `2 ^ 32` endpoints (`client.Rotate`'s premise; K12b-13, as `cN`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreFar
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreDoOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DispatchDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI k8s k8s_etcd3 Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- The store service at the orchestrator's configuration `c0` (see the file header). -/
abbrev storeSvcAt (γ : KNames) (γl γp : GName) (g0 : HSt) (c0 : StoreCfg GF DObj) : DoSvc GF Input SOut :=
  storeSvc (storeUpdD γ γl γp g0 (fun x o => iprop(∃ oc, srvAnsOk c0 g0 x oc o)) (storeInOk c0 g0)
    (srvAnsOk c0 g0))

/-- **A store API server machine's share** (see the file header). -/
def sN (w : Workload) (a : w64) (addrsL epsL : List GoString) : IProp GF :=
  iprop(□ (∃ (π : NetProtoGS) (ρ : RemoteGS) (Γ : etcd_dist.DistView) (γ : KNames) (γl γp : GName) (g0 : HSt)
      (kc0 cl0 : Loc) (K0 : K8sEtcd GF) (mt0 lt0 : Loc) (γh γs γsh : GName) (σ₀ : KVState)
      (l0 : List (List mvcc.Change)),
      ⌜Γ.auth = false ∧ plainEndpoints epsL ∧ threadBound GF ≤ 2 ^ 30 - 1 ∧
        uint.nat g0.st.rv ≤ g0.hist.length ∧ epsL.length < 2 ^ 32⌝ ∗
      etcd_dist.membersAt (Gg := hG.goose_globalGS) epsL Γ ∗
      kInvD γ (storeCfgK kc0 cl0 K0 mt0 lt0 γh) g0 γs γsh σ₀ ∗
      etcd_dist.kvPfxHP Γ.kv regP γs (fun _ => True) γsh σ₀ ∗ monoListLbOwn γsh l0 ∗
      (∀ (c : Nat) (ad : GoString), ⌜c % sint.nat w.apiservers = sint.nat a ∧ addrsL[c]? = some ad⌝ →
        svcAddr (Gg := hG.goose_globalGS)
          (storeSvcAt γ γl γp g0 (storeCfgK kc0 cl0 K0 mt0 lt0 γh)).toRSvc ad)))

instance sN_persistent (w : Workload) (a : w64) (addrsL epsL : List GoString) :
    Persistent (sN (hG := hG) w a addrsL epsL) := by
  unfold sN; infer_instance

end shares

end k8s_dist
end EtcdGrove
end Perennial
