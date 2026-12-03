/-
`version.IsValidClusterVersionChange(verFrom, verTo)` (`server/etcdserver/version/downgrade.go:68-76`):
translated with its body since 2026-12-03 (recover-proof, `notes/recover-proof.md` R-B4), proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/version/IsValidClusterVersionChange.lean`. Lean-first.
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

/-- **`version.IsValidClusterVersionChange(verFrom, verTo)`** of two versions the pointers point to
(at any fractions, kept) returns, without panicking, some boolean (Go: both truncated to
`major.minor.0` by `semver.New`, then `isValidDowngrade(verFrom, verTo) || (verFrom.Major() ==
verTo.Major() && verFrom.LessThan(verTo))`; its value is not specified: its one caller,
`UpdateCapability`, only decides by it whether to update the capability map, which its spec does
not describe). -/
abbrev version.IsValidClusterVersionChange.spec : Prop :=
  ∀ (vf vt : Loc) (df dt : DFrac) (x y : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗
      vf ↦{df} x ∗ vt ↦{dt} y }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.version.IsValidClusterVersionChange))
      (Val #vf)) (Val #vt))
  {{ (b : Bool), RET #b; vf ↦{df} x ∗ vt ↦{dt} y }}

end spec

end EtcdGrove
end Perennial
