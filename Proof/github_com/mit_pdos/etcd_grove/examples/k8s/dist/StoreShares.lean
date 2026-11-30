/- Lean-first (no Rocq counterpart).

# k8s-dist K12b-10: the store machines' configurations (S6, `notes/k8s-dist-k12-scope.md`, "K12b-10 plan")

Every API server machine `a` of the store workload makes its own store (`StoreNode`: `newKubeClient`, then
`NewStoreOnly`), so its configuration `storeCfgK kc cl K mt lt γh` differs from machine to machine in the client
`kc`/`cl`, the client's data `K` (its endpoints are `Rotate(eps, a)`) and the metrics trackers `mt`/`lt`. The store's
invariant `kInvD` is one invariant for all of them (it owns lintest's history and the store's history `γh`), and the
orchestrator's contract `storeDoOk` (`RunStore.spec`) names one configuration. Neither depends on those fields: the
lemmas below restate `kInvD`, `kInOk`, `cachedObjOk` and `srvAnsOk` at a configuration that differs only in them
(`cfgWith`), so a machine uses the shared invariant and the orchestrator's facts at its own configuration.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreDo
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.StoreOnlyDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- **`c` at another machine**: its client, client data and metrics trackers replaced. -/
abbrev cfgWith (c : StoreCfg GF DObj) (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc) : StoreCfg GF DObj :=
  { c with kc := kc, cl := cl, K := K, mt := mt, lt := lt }

/-- A machine's configuration is the canonical one at its own fields. -/
theorem storeCfgK_with (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc) (kc' cl' : Loc) (K' : K8sEtcd GF)
    (mt' lt' : Loc) (γh : GName) :
    storeCfgK kc' cl' K' mt' lt' γh = cfgWith (storeCfgK kc cl K mt lt γh) kc' cl' K' mt' lt' := rfl

theorem KOkD_cfgWith [go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (c : StoreCfg GF DObj) (g0 : HSt) (S : linkv.PSet HSt Input) (σ : KVState) (M : GMap Nat Input) (nx : Nat)
    (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc) :
    KOkD c g0 S σ M nx = KOkD (cfgWith c kc cl K mt lt) g0 S σ M nx :=
  propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩⟩

/-- **The store's invariant does not depend on the machine.** -/
theorem kInvD_cfgWith (γ : KNames) (c : StoreCfg GF DObj) (g0 : HSt) (γs γsh : GName) (σ₀ : KVState)
    (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc) :
    kInvD γ c g0 γs γsh σ₀ = kInvD γ (cfgWith c kc cl K mt lt) g0 γs γsh σ₀ := by
  unfold kInvD kInvDBody kInvDV kInvDW
  simp only [← KOkD_cfgWith]
  rfl

theorem cachedObjOk_cfgWith (c : StoreCfg GF DObj) (ob : Obj) (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc) :
    cachedObjOk c ob = cachedObjOk (cfgWith c kc cl K mt lt) ob := rfl

theorem kInOk_cfgWith (c : StoreCfg GF DObj) (f : w64) (i : GoInterface) (kc cl : Loc) (K : K8sEtcd GF)
    (mt lt : Loc) :
    kInOk c f i = kInOk (cfgWith c kc cl K mt lt) f i := rfl

theorem srvAnsOk_cfgWith (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut)
    (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc) :
    srvAnsOk c g0 x oc o = srvAnsOk (cfgWith c kc cl K mt lt) g0 x oc o := rfl

end defs

end k8s_dist
end EtcdGrove
end Perennial
