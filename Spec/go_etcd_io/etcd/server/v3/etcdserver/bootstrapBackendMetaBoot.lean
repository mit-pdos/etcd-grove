/-
**`bootstrapBackend.metaBoot.law`** (the boot window's meta reads of a backend opened at the apply protocol's
names: `Proof/.../etcdserver/BootMetaView.lean`), as a spec a link can name: a law the restart arm of
`bootstrapBackend` takes, not proved, a hypothesis of the results that reach it (`?` in the server's link, as
`bootstrapBackendMetaSnap`). Not a Go function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView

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

/-- **`bootstrapBackend.metaBoot.law`**, named for a link (see the file header). -/
abbrev bootstrapBackendMetaBoot.spec : Prop := bootstrapBackend.metaBoot.law (GF := GF)

end spec

end EtcdGrove
end Perennial
