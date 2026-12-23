/- Restore can receive a backup before or after publication of the sole
member. The removed-members bucket is empty in both cases. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimEmptyLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimStoreLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimContentsLinked

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode backend backend.SnapshotPipe
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

/-- The member key visited by the trim callback, if any. -/
def sourceMembers (D : Data) (old : Option w64) : Prop :=
  match old with
  | none => bktEnts (bktOf D mvcc.membersBI.name) = []
  | some id => ∃ v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)]

/-- An empty trim preserves the distinction between an absent and an empty bucket. -/
def trimmedData (D : Data) (old : Option w64) : Data :=
  match old with
  | none => D
  | some _ => D.insert mvcc.membersBI.name ∅

theorem trimSource_rewritten [GooseExts] (D : Data) (old : Option w64)
    (hmem : sourceMembers D old) (peers : List apply.MemberM) :
    Restore.rewritten (trimmedData D old) [] [] peers =
      Restore.rewritten D (old.toList.map types.idStr) [] peers := by
  cases old with
  | none => rfl
  | some id =>
    obtain ⟨v, hv⟩ := hmem
    exact trimRewritten D id v hv peers

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- Both executions unlock the batch and return the complete backend image. -/
theorem wp_trimSource (γ : BNames) (b mb lg : Loc) (D : Data) (old : Option w64)
    (hmem : sourceMembers D old)
    (hrem : bktEnts (bktOf D mvcc.membersRemovedBI.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        structFieldRef schema.membershipBackend go!"be" mb ↦□
          (interface.mkOk (go.GoType.PointerType backend.backend.ty) #b : GoInterface) ∗
        structFieldRef schema.membershipBackend go!"lg" mb ↦□ lg ∗ zapLoggerOk lg ∗
        isBackend γ trimP iprop(True) iprop(True) b ∗ (bOpen γ 1 ∗ wbTok γ ∗ rbOwn γ D) }}
      (App (Val (mb @!! go.GoType.PointerType schema.membershipBackend.ty @!! go!"TrimMembershipFromBackend")) (Val #()))
    {{ RET #GoInterface.nil; bOpen γ 1 ∗ rbOwn γ (trimmedData D old) }} := by
  cases old with
  | none => exact wp_trimStore_empty γ b mb lg D hmem hrem
  | some id =>
    obtain ⟨v, hv⟩ := hmem
    exact wp_trimStore γ b mb lg D id v hv hrem

end Perennial.EtcdGrove.restore
