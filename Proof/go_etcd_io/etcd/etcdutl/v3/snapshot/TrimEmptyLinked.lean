/- When neither membership bucket contains an entry, the translated trim
walks both buckets and unlocks without modifying the restore image. -/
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

set_option maxHeartbeats 3000000 in
/-- The empty walks never invoke a deletion callback. In particular even
a missing bucket stays missing. The deferred unlock consumes the writeback token. -/
theorem wp_trimStore_empty (γ : BNames) (b mb lg : Loc) (D : Data)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [])
    (hrem : bktEnts (bktOf D mvcc.membersRemovedBI.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        structFieldRef schema.membershipBackend go!"be" mb ↦□
          (interface.mkOk (go.GoType.PointerType backend.backend.ty) #b : GoInterface) ∗
        structFieldRef schema.membershipBackend go!"lg" mb ↦□ lg ∗ zapLoggerOk lg ∗
        isBackend γ trimP iprop(True) iprop(True) b ∗ (bOpen γ 1 ∗ wbTok γ ∗ rbOwn γ D) }}
      (App (Val (mb @!! go.GoType.PointerType schema.membershipBackend.ty @!! go!"TrimMembershipFromBackend")) (Val #()))
    {{ RET #GoInterface.nil; bOpen γ 1 ∗ rbOwn γ D }} := by
  wp_start as ⟨#Hbe, #Hlg, #Hok, #HB, HX⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave Hsi : (_root_.Perennial.go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bm, #HM, -⟩, -, ⟨%bmr, #HMR, -⟩, -⟩
  ihave #Hbm := schema.members_isBucket schema.bucket.ID.wp_proof schema.bucket.Name.wp_proof
    schema.bucket.IsSafeRangeBucket.wp_proof bm $$ [$Hpkg $HM]
  ihave #Hbmr := schema.membersRemoved_isBucket schema.bucket.ID.wp_proof schema.bucket.Name.wp_proof
    schema.bucket.IsSafeRangeBucket.wp_proof bmr $$ [$Hpkg $HMR]
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply backend.zap.Logger.wp_Info lg _ _
  · iframe #
  try wp_auto
  wp_apply backend.backend.wp_BatchTx γ trimP iprop(True) iprop(True) (fun _ => iprop(True)) b $$ [$Hbpkg $HB] as %t #Ht
  try wp_auto
  icases HX with ⟨Ho, Hwb, Hrb⟩
  iunfold rbOwn at Hrb
  wp_apply (batchTxBuffered.wp_LockOutsideApply γ trimP iprop(True) iprop(True)
    (fun _ => iprop(True)) b t 1) $$ [$Hbpkg $HB $Ht $Ho] as
    ⟨%st, Hl, ⟨%Hfree, %-⟩, -, Ho⟩
  icases batchLocked_rbPart γ trimP b st (fun _ => True) D $$ [$Hl $Hrb] with ⟨Hl, Hrb, %Hag⟩
  have hem : bktEnts (bktOf st.S mvcc.membersBI.name) = [] := by
    rw [rbAgree_bktOf (P := trimP) (S := fun _ => True) (bk := D) Hag
      (n := mvcc.membersBI.name) rfl trivial]
    exact hmem
  have her : bktEnts (bktOf st.S mvcc.membersRemovedBI.name) = [] := by
    rw [rbAgree_bktOf (P := trimP) (S := fun _ => True) (bk := D) Hag
      (n := mvcc.membersRemovedBI.name) rfl trivial]
    exact hrem
  try wp_auto
  ipersist s
  ipersist tx
  wp_apply (batchTxBuffered.UnsafeForEach.wp_empty batchTxBuffered.wp_UnsafeForEach
    γ trimP iprop(True) iprop(True) (fun _ => iprop(True)) b t st false bm mvcc.membersBI _ hem)
    $$ [$Hbpkg $HB $Ht $Hl $Hbm] as Hl
  try wp_auto
  wp_apply (batchTxBuffered.UnsafeForEach.wp_empty batchTxBuffered.wp_UnsafeForEach
    γ trimP iprop(True) iprop(True) (fun _ => iprop(True)) b t st false bmr mvcc.membersRemovedBI _ her)
    $$ [$Hbpkg $HB $Ht $Hl $Hbmr] as Hl
  try wp_auto
  have hroom : sint.Z st.pend + trimP.hookMax < 2 ^ 58 := by
    have hb := Hfree.2.1
    have hm : sint.Z trimP.limit + trimP.hookMax < 2 ^ 58 := by decide
    omega
  ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ trimP st (viewSame_of_freeOk Hfree)
  wp_apply (batchTxBuffered.Unlock.spec_free batchTxBuffered.wp_Unlock γ trimP
    iprop(True) iprop(True) b t st iprop(True) (fun _ => True) D Hfree.2.2.2.2.1 hroom)
    $$ [$Hbpkg $HB $Ht $Hl $Hwb $Hrb] as ⟨-, Hrb⟩
  · ileft; iframe Hth; ipureintro; exact ⟨Hnw, trivial, trivial, trivial⟩
  try wp_auto
  iapply HΦ
  iframe Ho
  iunfold rbOwn
  iapply rbOwnIn_part γ _ _ $$ Hrb

end Perennial.EtcdGrove.restore
