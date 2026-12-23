/- Use a fresh restore backend for a one-voter membership trim. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimParams
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.NewMembershipBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.TrimMembershipLinked

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode backend _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

private theorem wp_lockTrimStore (γ : BNames) (b t : Loc) (D : Data) (id : w64) (v : GoString)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf D mvcc.membersRemovedBI.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
       isBackend γ trimP iprop(True) iprop(True) b ∗ bF go!"batchTx" b ↦□ t ∗
       (bOpen γ 1 ∗ wbTok γ ∗ rbOwn γ D) }}
      (App (Val (t @!! go.GoType.PointerType backend.batchTxBuffered.ty @!! go!"LockOutsideApply")) (Val #()))
    {{ RET #(); schema.Trim.ready γ trimP b t id v
        (iprop(bOpen γ 1 ∗ rbOwnIn γ (fun _ => True) (D.insert mvcc.membersBI.name ∅))) }} := by
  rw [← schema.Trim.after_eq D id v hmem]
  iintro %Φ ⟨#Hpkg, #HB, #Ht, Ho, Hwb, Hrb⟩ HΦ
  iunfold rbOwn at Hrb
  ihave HU := rbUpdS_true (GF := GF) (fun _ => True) D (schema.Trim.after D id)
  iapply (schema.Trim.wp_lock batchTxBuffered.wp_LockOutsideApply batchTxBuffered.wp_Unlock
    γ trimP iprop(True) iprop(True) (fun _ => iprop(True)) b t 1 (fun _ => True) D id v
    trimP_has_members trimP_has_removed rfl rfl rfl rfl rfl trivial trivial hmem hrem)
    $$ %Φ [$Hpkg $HB $Ht $Ho $Hwb $Hrb $HU] HΦ

/-- Trimming consumes a writeback token and returns the complete data map with
the members bucket empty. In particular the MVCC and lease buckets survive. -/
theorem wp_trimStore (γ : BNames) (b mb lg : Loc) (D : Data) (id : w64) (v : GoString)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf D mvcc.membersRemovedBI.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        structFieldRef schema.membershipBackend go!"be" mb ↦□
          (interface.mkOk (go.GoType.PointerType backend.backend.ty) #b : GoInterface) ∗
        structFieldRef schema.membershipBackend go!"lg" mb ↦□ lg ∗ zapLoggerOk lg ∗
        isBackend γ trimP iprop(True) iprop(True) b ∗ (bOpen γ 1 ∗ wbTok γ ∗ rbOwn γ D) }}
      (App (Val (mb @!! go.GoType.PointerType schema.membershipBackend.ty @!! go!"TrimMembershipFromBackend")) (Val #()))
    {{ RET #GoInterface.nil; bOpen γ 1 ∗ rbOwn γ (D.insert mvcc.membersBI.name ∅) }} := by
  iintro %Φ ⟨#Hpkg, #Hbe, #Hlg, #Hok, #HB, HX⟩ HΦ
  wp_apply (schema.membershipBackend.TrimMembershipFromBackend.wp_proofSingle
    backend.backend.wp_BatchTx bbolt.Tx.wp_Bucket
    (batchTxBuffered.UnsafeDelete.wp_proofCellG false
      (batchTx.UnsafeDelete.wp_proofG bbolt.Tx.wp_Bucket backend.zap.wp_Stringer backend.zap.wp_Stack
        backend.zap.Logger.wp_Fatal bbolt.Bucket.wp_Delete backend.zap.wp_Error))
    batchTxBuffered.wp_UnsafeForEach backend.zap.Logger.wp_Info
    (zap.Logger.Debug.wp_proof backend.zap.Logger.wp_check backend.zapcore.CheckedEntry.wp_Write)
    backend.zap.wp_Stringer
    (schema.mustParseMemberIDFromBytes.wp_proof (snapshotmeta.MustParseMemberID.wp_proof
      (types.IDFromString.wp_proof _root_.Perennial.strconv.wp_ParseUint
        _root_.Perennial.strconv.NumError.wp_Error _root_.Perennial.strconv.NumError.wp_Unwrap)))
    γ trimP iprop(True) iprop(True) (fun _ => iprop(True)) b mb lg id v _ _
    (fun t => wp_lockTrimStore γ b t D id v hmem hrem))
    $$ [$Hpkg $Hbe $Hlg $Hok $HB $HX] as ⟨Ho, Hr⟩
  iapply HΦ
  iframe Ho
  iunfold rbOwn
  simp only [mvcc.membersBI] at *
  iapply rbOwnIn_part γ _ _ $$ Hr

end Perennial.EtcdGrove.restore
