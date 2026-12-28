module
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.togRPCErrorStorage

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newHealthNotifier
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentResponse
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewMaintenanceHash

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The callee retains the reader resources and justifies error conversion. (`Defragment.spec` takes it at the header's
revision resource and the caller's `P`: the former holds the thread's level 0, which the server's `Defragment` needs.) -/
def v3rpc.defragCallee (s : Loc) (P : IProp GF) : IProp GF :=
  iprop({{ P }}
          (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Defragment")) (Val #()))
        {{ (err : GoInterface), RET #err; P ∗ storageErrOrNil err }})

abbrev v3rpc.maintenanceServer.Defragment.spec : Prop :=
  ∀ (ms s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (ctx : GoInterface) (r : Loc)
    (hn : GoInterface) (P : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.maintFields ms s hn ∗ v3rpc.healthNotifierIs hn ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
        A.revR ∗ P ∗ v3rpc.defragCallee s iprop(A.revR ∗ P) }}
      (App (App (Val (ms @!! go.GoType.PointerType v3rpc.maintenanceServer.ty @!! go!"Defragment"))
        (Val #ctx)) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        A.revR ∗ P ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ c : DefragRespC, defragRespRoC resp c) ∨
         (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)) }}

end spec
end EtcdGrove
end Perennial
