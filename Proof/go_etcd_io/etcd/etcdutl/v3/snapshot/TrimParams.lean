/- A plain backend for restoring the copied image. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ClientLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.StopLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.WbTokLaws
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode backend


/-- Restore touches the membership buckets and the consistent index. The
plain backend uses no hooks. Track every bucket, including those never
visited by the restore, so Close can recover the whole data map. -/
def trimP : BParams :=
  { BT := ((((∅ : GMap GoString w64).insert mvcc.metaBI.name mvcc.metaBI.id).insert
      mvcc.membersBI.name mvcc.membersBI.id).insert mvcc.membersRemovedBI.name
      mvcc.membersRemovedBI.id).insert mvcc.clusterBI.name mvcc.clusterBI.id
    HB := fun _ => true
    HK := fun _ _ => false
    SB := fun _ => false
    RB := fun _ => true
    hookMax := 0
    limit := W64 10000 }

private theorem trimP_lookup (n : GoString) (i : w64) (h : trimP.BT.lookup n = some i) :
    (n = mvcc.metaBI.name ∧ i = mvcc.metaBI.id) ∨
    (n = mvcc.membersBI.name ∧ i = mvcc.membersBI.id) ∨
    (n = mvcc.membersRemovedBI.name ∧ i = mvcc.membersRemovedBI.id) ∨
    (n = mvcc.clusterBI.name ∧ i = mvcc.clusterBI.id) := by
  simp only [trimP, GMap.lookup_insert_eq_iff, GMap.lookup_empty] at h
  repeat' split at h
  all_goals (cases h <;> (subst_vars; try simp))

theorem trimP_wf : trimP.Wf := by
  refine ⟨?_, by decide, by decide, by decide, fun _ h => False.elim (Bool.false_ne_true h)⟩
  intro n₁ n₂ i h₁ h₂
  rcases trimP_lookup n₁ i h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases trimP_lookup n₂ _ h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first | rfl | (exfalso; revert h; decide)

theorem trimP_has_members : trimP.has mvcc.membersBI := by unfold BParams.has; decide
theorem trimP_has_removed : trimP.has mvcc.membersRemovedBI := by unfold BParams.has; decide
theorem trimP_has_cluster : trimP.has mvcc.clusterBI := by unfold BParams.has; decide
theorem trimP_has_meta : trimP.has mvcc.metaBI := by unfold BParams.has; decide

theorem trimP_data (D : Data) : rbData trimP D = D := by
  apply GMap.ext
  intro n
  rw [rbData_lookup]
  rfl

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

abbrev trimUnit (_ : BNames) : IProp GF := iprop(True)

omit [go.Semantics] [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] in
/-- Leave the open and writeback tokens with the caller. -/
theorem trim_fresh (D : Data) :
    ⊢ ∀ γ : BNames, hkOwn γ (hkData trimP D) ∗ bFresh γ ={⊤}=∗
      trimUnit γ ∗ trimUnit γ ∗ bFresh (GF := GF) γ := by
  iintro %γ ⟨-, H⟩
  imodintro
  iframe H

/-- The resources for one membership edit, with the remaining writeback
tokens and backend view kept for subsequent restore operations. -/
theorem trim_open (γ : BNames) (b : Loc) (D : Data) :
    newPostK (GF := GF) γ trimP trimUnit trimUnit bFresh b D ⊢
      isBackend γ trimP iprop(True) iprop(True) b ∗
      isBackendS γ trimP iprop(True) iprop(True) iprop(True) iprop(True) b ∗
      isStopChans γ trimP iprop(True) iprop(True) b ∗ bOpen γ 1 ∗ wbTok γ ∗
      ownToks γ.wb (wbInit - 1) ∗ rbOwn γ D ∗
      bViewC γ 1 (vData trimP (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil := by
  iintro Hnew
  ihave H := newPost_of_K γ trimP trimUnit trimUnit b D $$ Hnew
  ihave Hpost := newPost_named γ trimP trimUnit trimUnit b D $$ H
  iNamed Hpost
  ihave #Hbe := isBackendS_isBackend γ trimP _ _ _ _ b $$ HnB
  isimp only [trimP_data] at HnRB
  icases (ownToks_add 1 (wbInit - 1) γ.wb).1 $$ [HnWb] with ⟨Hrest, H1⟩
  · rw [show wbInit - 1 + 1 = wbInit by decide]; iexact HnWb
  iframe Hbe HnB HnSC HnOpen HnV HnRB Hrest HnH
  iapply (wbTok_toks γ).2 $$ H1

end Perennial.EtcdGrove.restore
