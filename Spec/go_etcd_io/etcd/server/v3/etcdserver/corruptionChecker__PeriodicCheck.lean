/-
`(*corruptionChecker).PeriodicCheck()` (`corrupt.go:179-264`): the local hash of the current
revision, the peers' at that revision, a linearizable read, the local hash again; `CORRUPT` on a local
hash change at the same revision and compaction revision, on a peer ahead of the local revision or
compaction revision, or on a peer of the first hash's compaction revision with another hash.
Lean-first (#99).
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

/-- `cm.PeriodicCheck()`, of a checker over a hasher whose local hash, peer and read methods meet
their contracts, returns some error and **raises no alarm**: the contract has no `TriggerCorruptAlarm`
(`CorruptionCheckerDefs.lean`). Its four arms: the local recheck and the same-compaction peer
comparison by `hashAgree`; a peer's header revision and compaction revision by the floors the read
gives (`hasherReadOk`), which the second `HashByRev(0)` bounds (`hasherHashOk`). -/
abbrev corruptionChecker.PeriodicCheck.spec : Prop :=
  ∀ (V : CheckerVocab GF) (cm : Loc) (hz : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      context.isClosedchanInit ∗
      checkerOk cm hz ∗ hasherHashOk V hz ∗ hasherPeerOk V hz ∗ hasherReadOk V hz ∗ V.Tok }}
    (App (Val (cm @!! go.GoType.PointerType corruptionChecker.ty @!! go!"PeriodicCheck")) (Val #()))
  {{ (err : GoInterface), RET #err; V.Tok }}

end spec

end EtcdGrove
end Perennial
