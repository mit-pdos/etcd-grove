/- Lean-first (no Rocq counterpart).

`NewStoreOnly(kc)` (export.go; k8s-dist K8-7: an API server's store, made on its own machine): `newStore`
without the seeds, over any kubernetes-client contract `K` the client `cl` meets (`k8sClient K cl`; the
in-process one is `inProcEtcd ms V`, a dist one the shared cluster's). The features (no streaming lists:
`rangeStreamOff`; `WatchList` on: `watchListOn`), then the store `etcd3.New` makes over `kc` with the driver's
codec, versioner, transformer and decoder (`isStore` at `storeCfgK`), with its watch fields once the client's
watcher over a KV is given (`storeWatchOk` at the driver's watch contract `driverW`); or `false` if a feature
check failed (`New` does not fail).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.MDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.StoreOnlyDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev NewStoreOnly.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
    (kc cl : Loc) (K : K8sEtcd GF) (γh : GName),
  threadBound GF ≤ 2 ^ 30 - 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      (kc ↦□ (go_etcd_io.etcd.client.v3.kubernetes.Client.mk cl
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty)
          #kc))) ∗
      k8sClient K cl ∗
      (∃ cx : GoInterface, structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" cl ↦□ cx) }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.NewStoreOnly)) (Val #kc))
  {{ (s : GoInterface) (ok : Bool), RET (PairV #s #ok); ⌜ok = false⌝ ∨ (⌜ok = true⌝ ∗
        rangeStreamOff ∗ watchListOn ∗
        ∃ sp mt lt : Loc,
          ⌜s = interface.mkOk (go.GoType.PointerType k8s_io.apiserver.pkg.storage.etcd3.store.ty) #sp⌝ ∗
          k8s.isStore sp (storeCfgK kc cl K mt lt γh) ∗
          □ ∀ γk : KVNames, clientWatchOk cl γk -∗
            storeWatchOk sp (storeCfgK kc cl K mt lt γh) driverW γk) }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
