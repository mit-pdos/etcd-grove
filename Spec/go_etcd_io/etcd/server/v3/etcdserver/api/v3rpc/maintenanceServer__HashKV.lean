/- The inner HashKV call and its continuation from the hash storage. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponse
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample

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

/-- The hasher's call: under the header's revision resource and the caller's loan `L` (the store's reader), both
given back, it takes the client's continuations `P` and gives the answer's, `F` or `G`. -/
def v3rpc.hashKVCallee (A : v3rpc.KVAns GF) (q : HashKVReqC) (ty : go.GoType) (v : val)
    (L P : IProp GF) (F : HashKVRespC → IProp GF) (G : GoString → IProp GF) : IProp GF :=
  iprop({{ A.revR ∗ L ∗ P }}
          (App (Val #(methods ty go!"HashByRev" v)) (Val #q.revision))
        {{ (kh : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #kh #cur) #err);
            A.revR ∗ L ∗ mvcc.hashErrOk err ∗
            ((⌜err = GoInterface.nil⌝ ∗
              ∀ (h : Option HdrC) (uf : List w8), F ⟨h, kh.Hash', kh.CompactRevision', kh.Revision', uf⟩) ∨
             (⌜err ≠ GoInterface.nil ∧ q.revision ≠ W64 0⌝ ∗ □ ∀ d, G d)) }})

abbrev v3rpc.maintenanceServer.HashKV.spec : Prop :=
  ∀ (ms s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (ctx : GoInterface) (r : Loc)
    (q : HashKVReqC) (ty : go.GoType) (v : val) (L P : IProp GF)
    (F : HashKVRespC → IProp GF) (G : GoString → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        structFieldRef v3rpc.maintenanceServer go!"hasher" ms ↦□ (interface.mkOk ty v : GoInterface) ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
        hashKVReqCells r q ∗ A.revR ∗ L ∗ P ∗
        v3rpc.hashKVCallee A q ty v L P F G }}
      (App (App (Val (ms @!! go.GoType.PointerType v3rpc.maintenanceServer.ty @!! go!"HashKV"))
        (Val #ctx)) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        A.revR ∗ L ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ c : HashKVRespC, hashKVRespRoC resp c ∗ F c) ∨
         (⌜resp = null ∧ err ≠ GoInterface.nil ∧ q.revision ≠ W64 0⌝ ∗
           go_etcd_io.etcd.cache.v3.srvErrOk err ∗ □ ∀ d, G d)) }}

end spec
end EtcdGrove
end Perennial
