/-
**`bootstrapBackend.existFree.law`** (`fileutil.Exist` of a free name answers `false`), as a spec the server's link can name (claim #34 step 4, 2026-11-25): a law
`bootstrapBackend.wp_proof` takes, a hypothesis of the results that reach it (`?` in the server's link).
Proved (#85, 2026-12-04) over `fileutil.Exist.spec` at every file-extension instance,
`bootstrapBackend.existFree_law_holds` (`Proof/.../etcdserver/BootBackendExistFree.lean`); still `?` in the
server's link, which has no proof of `Exist` (the WAL Link's, at the extension's instances), as
`bootFs.touchData.law`. Not a Go function. Lean-first.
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

/-- **`bootstrapBackend.existFree.law`**, named for the server's link (see the file header). -/
abbrev bootstrapBackendExistFree.spec : Prop := bootstrapBackend.existFree.law (GF := GF)

end spec

end EtcdGrove
end Perennial
