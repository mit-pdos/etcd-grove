/-
**`bootstrapBackend.existHolds.law`** (`fileutil.Exist` of a name holding a database: `false` only on no file, the empty data), as a spec the server's link can name (bootstrap restart S4-A, 2026-12-02): a law
the canonical `bootstrapBackend`'s restart arm takes, not proved, a hypothesis of the results that reach it (`?` in the
server's link; `Proof/.../etcdserver/BootBackendLaws.lean` says why it is open). Not a Go function.
Lean-first.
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

/-- **`bootstrapBackend.existHolds.law`**, named for the server's link (see the file header). -/
abbrev bootstrapBackendExistHolds.spec : Prop := bootstrapBackend.existHolds.law (GF := GF)

end spec

end EtcdGrove
end Perennial
