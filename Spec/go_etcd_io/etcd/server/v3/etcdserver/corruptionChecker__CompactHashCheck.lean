/-
`(*corruptionChecker).CompactHashCheck()` (`corrupt.go:277-296`): for each stored compaction hash not
yet checked, newest first, ask the peers at its revision (`checkPeerHashes`), until one is checked on
the whole cluster or an alarm is raised. Lean-first (#99).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs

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

/-- `cm.CompactHashCheck()`, of a checker over a hasher whose local hash and peer methods meet their
contracts, with a reader token of the checker's `mux`, returns and **raises no alarm** (the contract
has no `TriggerCorruptAlarm`): every unchecked stored hash has a positive revision
(`uncheckedRevisions`), and the peers of its compaction revision agree with it (`checkPeerHashes`). -/
abbrev corruptionChecker.CompactHashCheck.spec : Prop :=
  ∀ (V : CheckerVocab GF) (cm : Loc) (hz : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      checkerOk cm hz ∗ hasherHashOk V hz ∗ hasherPeerOk V hz ∗ checkerReader cm ∗ V.Tok }}
    (App (Val (cm @!! go.GoType.PointerType corruptionChecker.ty @!! go!"CompactHashCheck"))
      (Val #()))
  {{ RET #(); checkerReader cm ∗ V.Tok }}

end spec

end EtcdGrove
end Perennial
