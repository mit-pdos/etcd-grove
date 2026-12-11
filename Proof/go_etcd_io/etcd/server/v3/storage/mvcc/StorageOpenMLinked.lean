/-
**mvcc's storage open at the backend's mode tag, linked** (d4-hSC, 2026-12-10): the two laws of
`Spec/.../mvcc/EtcdBackendM.lean` (`etcdStorage_openM.law`, `backendRestM_open.law`) as closed
theorems over mvcc's and backend's `Link`, with `#print axioms` of each. Beside `ApiResults` rather
than in it, so that the crash line's importers of `ApiResults` do not rebuild. A linking file
(exempt from `etc/api-check.py`'s rules, as `ApiResults`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.StorageOpenM

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

namespace mvcc
namespace api

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem mvccApi_etcdStorage_openM_law_holds : etcdStorage_openM.law (GF := GF) :=
  etcdStorage_openM.law_holds

theorem mvccApi_backendRestM_open_law_holds : backendRestM_open.law (GF := GF) :=
  backendRestM_open.law_holds

end results

end api
end mvcc

set_option pp.fullNames true
#print axioms Perennial.EtcdGrove.mvcc.api.mvccApi_etcdStorage_openM_law_holds
#print axioms Perennial.EtcdGrove.mvcc.api.mvccApi_backendRestM_open_law_holds

end EtcdGrove
end Perennial
