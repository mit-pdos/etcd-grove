/- Lean-first (no Rocq counterpart).

k8s-dist K8-7: the driver's store configuration over any kubernetes-client contract `K` (`storeCfgK`), for
`NewStoreOnly` (an API server's store, whose client is not the in-process one); `storeCfgD` is it at
`inProcEtcd ms V` (`storeCfgD_eq`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.WContract

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s

section cfg
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- The driver's store configuration (`storeCfgD`) over the kubernetes-client contract `K`. -/
def storeCfgK (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc) (γh : GName) : k8s.StoreCfg GF DObj :=
  { S := driverSpec, codec := codecI, vi := versionerI, ti := identityI, di := decoderI,
    pathPrefix := go!"/registry", resourcePrefix := go!"/objs", gr := ⟨[], go!"objs"⟩, kc := kc,
    cl := cl, K := K, mt := mt, lt := lt, γh := γh }

theorem storeCfgD_eq [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] (kc cl : Loc)
    (ms : List (client.SrvAt GF)) (V : client.WEnv GF) (mt lt : Loc) (γh : GName) :
    storeCfgD kc cl ms V mt lt γh = storeCfgK kc cl (inProcEtcd ms V) mt lt γh := rfl

end cfg

end k8s_etcd3
end EtcdGrove
end Perennial
