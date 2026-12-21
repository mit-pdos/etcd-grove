/-
`(*corruptionChecker).uncheckedRevisions()` (`corrupt.go:416-433`): the stored hashes (`Hashes()`),
sorted by revision, newest first (`sort.Slice`), up to the first at or below the last checked
revision. Lean-first (#99).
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

/-- `cm.uncheckedRevisions()`, with a reader token of `cm.mux`, returns a slice of hash answers (some
of `Hashes()`'s entries), each of a revision above the last checked one, so **positive**. The order is
not stated: no caller's safety needs it (the loop's cut-off, not the sort, excludes the checked
revisions). -/
abbrev corruptionChecker.uncheckedRevisions.spec : Prop :=
  ∀ (V : CheckerVocab GF) (cm : Loc) (hz : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      checkerOk cm hz ∗ hasherHashOk V hz ∗ checkerReader cm ∗ V.Tok }}
    (App (Val (cm @!! go.GoType.PointerType corruptionChecker.ty @!! go!"uncheckedRevisions"))
      (Val #()))
  {{ (sl : GoSlice), RET #sl; checkerReader cm ∗ V.Tok ∗
      ∃ hs : List go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash, sl ↦* hs ∗
        ([∗list] h ∈ hs, □ V.H h.Revision' h.CompactRevision' h.Hash') ∗
        ⌜∀ h ∈ hs, 0 < sint.Z h.Revision'⌝ }}

end spec

end EtcdGrove
end Perennial
