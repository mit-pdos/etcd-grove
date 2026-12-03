/-
`version.isValidDowngrade(verFrom, verTo)` (`server/etcdserver/version/downgrade.go:37-39`): translated
with its body since 2026-12-03 (recover-proof, `notes/recover-proof.md` R-B4), proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/version/isValidDowngrade.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.github_com.Masterminds.semver.v3.CompareModel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`version.isValidDowngrade(verFrom, verTo)`** of two versions the pointers point to (at any
fractions, kept) returns, without panicking, some boolean (Go: `verTo.Equal(allowedDowngradeVersion(verFrom))`;
its value is not specified: its one caller, `IsValidClusterVersionChange`, is called by
`UpdateCapability` only, whose spec does not depend on it). -/
abbrev version.isValidDowngrade.spec : Prop :=
  ∀ (vf vt : Loc) (df dt : DFrac) (x y : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗
      vf ↦{df} x ∗ vt ↦{dt} y }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.version.isValidDowngrade)) (Val #vf))
      (Val #vt))
  {{ (b : Bool), RET #b; vf ↦{df} x ∗ vt ↦{dt} y }}

end spec

end EtcdGrove
end Perennial
