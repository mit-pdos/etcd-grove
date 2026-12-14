/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendMetaRT0.lean` (W68 lead 3, 2026-12-13):
`bootstrapBackend.metaRT0_real` over the backend's read specs. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendMetaRT0
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaRT0Law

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

theorem bootstrapBackendMetaRT0.wp_proof
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackendMetaRT0.spec (GF := GF) (hG := hG) :=
  bootstrapBackend.metaRT0_real hRT hRL hRU hUR hID hName hSafe

end proof

end EtcdGrove
end Perennial
