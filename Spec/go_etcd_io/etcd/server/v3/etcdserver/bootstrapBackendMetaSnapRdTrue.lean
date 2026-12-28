/-
**`bootstrapBackend.metaSnap.law` at the read mode `rd = true`** (`lawAt true`), as a spec the server's link can name
(#34, 2026-12-28): the meta reads of the boot backend under the batch lock, for a server with auth off. Proved over the
backend's read specs, `bootstrapBackend.metaSnap_rdTrue` (`Proof/.../etcdserver/MetaSnapLaw.lean`); the law at every mode
(`bootstrapBackendMetaSnap.spec`) stays open. Not a Go function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapBackend.metaSnap.lawAt true`**, named for the server's link (see the file header). -/
abbrev bootstrapBackendMetaSnapRdTrue.spec : Prop := bootstrapBackend.metaSnap.lawAt (GF := GF) true

end spec

end EtcdGrove
end Perennial
