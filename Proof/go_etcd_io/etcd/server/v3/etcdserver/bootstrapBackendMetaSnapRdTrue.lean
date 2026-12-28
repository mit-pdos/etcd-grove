/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendMetaSnapRdTrue.lean` (#34, 2026-12-28):
`bootstrapBackend.metaSnap_rdTrue` over the backend's read specs. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendMetaSnapRdTrue
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrapBackendMetaSnapRdTrue.wp_proof
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hURB : backend.readTx.UnsafeRange.specBL (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackendMetaSnapRdTrue.spec (GF := GF) (hG := hG) :=
  bootstrapBackend.metaSnap_rdTrue hRT hRL hRU hUR hURB hID hName hSafe

end proof

end EtcdGrove
end Perennial
