/-
(B4-R R4 task 4, 2026-12-06, ledger "`bootstrapBackend.existNamed.law`") **`fileutil.Exist` of the backend's name at a
crash-mode restart** (`bootstrap.go:256`): on a name of which code holds a fraction `q` of the claim naming a file
`i` (`nameAtFQJ`: the directory side of the path, a share of its call permission, and `osNames J {b} q h` with
`h.cur !! b = some (.file i)`), `Exist` answers `true` and gives the claim back. The crash-mode `bootstrapBackend`
arm's `Exist`: there code holds only its half of the backend path's claim (`srvOpen0Lent`'s input; the slot's rows
hold the other half), not the whole `backend.fileHolds` that `bootstrapBackend.existHolds.law` takes. Proved
(`Proof/.../etcdserver/bootstrapBackendExistNamed.lean`, as `existHolds`' file case). Not a Go function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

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

/-- See the file header: `Exist(p)` of a name naming a file, at code's fraction `q` of its claim, answers `true`. -/
abbrev bootstrapBackend.existNamed.law : Prop :=
  ∀ (p : GoString) (q : Qp) (i J : Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      backend.onFs (backend.nameAtFQJ p q i J) }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #p))
  {{ RET #true; backend.onFs (backend.nameAtFQJ p q i J) }}

/-- **`bootstrapBackend.existNamed.law`**, named for the server's link. -/
abbrev bootstrapBackendExistNamed.spec : Prop := bootstrapBackend.existNamed.law (GF := GF)

end spec

end EtcdGrove
end Perennial
