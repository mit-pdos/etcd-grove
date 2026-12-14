/-
**`bootstrapBackend.metaRT0.law`** (the RT0 observation of a backend opened at the boot's names: locked reads of the
meta keys and of the raft-term key while `ciRaftTerm = 0`), as a spec the server's link can name (W68 lead 3, ledger
2026-12-13): a law `bootstrapBackend`'s restart proofs take. Proved over the backend's read specs,
`bootstrapBackend.metaRT0_real` (`Proof/.../etcdserver/MetaRT0Law.lean`). Not a Go function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaRT0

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

/-- **`bootstrapBackend.metaRT0.law`**, named for the server's link (see the file header). -/
abbrev bootstrapBackendMetaRT0.spec : Prop := bootstrapBackend.metaRT0.law (GF := GF)

end spec

end EtcdGrove
end Perennial
