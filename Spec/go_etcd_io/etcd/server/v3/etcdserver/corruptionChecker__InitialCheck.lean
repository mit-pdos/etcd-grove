/-
`(*corruptionChecker).InitialCheck()` (`corrupt.go:90-177`): at a member's restart, before it serves,
compare the local hash of the current revision with every peer's at that revision; an error on a
local hash failure or on a peer of the same compaction revision with another hash. Lean-first (#99).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver CorruptionCheck

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `cm.InitialCheck()`, of a checker over a hasher whose local hash and peer methods meet their
contracts, **returns `nil`** (the dist member panics on any error, `examples/etcd/dist/server`): the
local `HashByRev(0)` does not fail (`hasherHashOk`; it relies on the fork fix `9e431751e`, not yet
pinned: `CorruptionCheckerDefs.lean`), and a peer answering at the same revision with the same
compaction revision has the same hash (`hashAgree`), so no mismatch is counted. A failed peer's error is one `errors.Is` can compare with
`rpctypes`' `EtcdError` values (`hkvErrOk`, what `getPeerHashKVs` returns). -/
abbrev corruptionChecker.InitialCheck.spec : Prop :=
  ∀ (V : CheckerVocab GF) (cm : Loc) (hz : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      checkerOk cm hz ∗ hasherHashOk V hz ∗ hasherPeerOk V hz ∗
      (□ ∀ e, V.PErr e -∗ hkvErrOk e) ∗ V.Tok }}
    (App (Val (cm @!! go.GoType.PointerType corruptionChecker.ty @!! go!"InitialCheck")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ V.Tok }}

end spec

end EtcdGrove
end Perennial
