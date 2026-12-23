/- The pinned membership trim for a one-voter backup. The first visitor
deletes the member and logs its id, reading the key while the transaction
is live. The second walk is empty. The session contract pays for the
deferred unlock and returns both membership buckets. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.schema.TrimSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.mustParseMemberIDFromBytes
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.MustParseMemberID
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.IDFromString
public import Proof.go_uber_org.zap.Logger__Debug
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DeleteKeyLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ForEachEmptyLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ForEachSoleLinked
public import Perennial.Proof.strconv.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode backend _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

set_option maxHeartbeats 3000000 in
theorem schema.membershipBackend.TrimMembershipFromBackend.wp_proofSingle
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hBucket : bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.specCellG (GF := GF) (hG := hG) false)
    (hFE : backend.batchTxBuffered.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hStringer : zap.Stringer.spec (GF := GF) (hG := hG))
    (hParse : schema.mustParseMemberIDFromBytes.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b mb lg : Loc) (id : w64) (v : GoString) (X R : IProp GF)
    (hLock : ∀ t : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
          isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ X }}
        (App (Val (t @!! go.GoType.PointerType backend.batchTxBuffered.ty @!! go!"LockOutsideApply")) (Val #()))
      {{ RET #(); schema.Trim.ready γ P b t id v R }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        structFieldRef schema.membershipBackend go!"be" mb ↦□
          (interface.mkOk (go.GoType.PointerType backend.backend.ty) #b : GoInterface) ∗
        structFieldRef schema.membershipBackend go!"lg" mb ↦□ lg ∗ zapLoggerOk lg ∗
        isBackend γ P W Pk b Pr ∗ X }}
      (App (Val (mb @!! go.GoType.PointerType schema.membershipBackend.ty @!! go!"TrimMembershipFromBackend")) (Val #()))
    {{ RET #GoInterface.nil; R }} := by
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
  wp_apply hInfo lg _ _
  · iframe #
  try wp_auto
  wp_apply hBT γ P W Pk Pr b $$ [$Hbpkg $HB] as %t #Ht
  try wp_auto
  wp_apply hLock t $$ [$Hbpkg $HB $Ht $HX] as Hready
  iunfold schema.Trim.ready at Hready
  icases Hready with ⟨%st, Hl, Hrb, %hr, HU⟩
  obtain ⟨hm, -, hsb, hhk, he, he', hs, hp⟩ := hr
  try wp_auto
  ipersist s
  ipersist tx
  let st' := st.del mvcc.membersBI (types.idStr id) false
  wp_apply (batchTxBuffered.UnsafeForEach.wp_proofSole hBucket γ P W Pk Pr b t st false false bm
    mvcc.membersBI (types.idStr id, v) _ (rbPut γ P mvcc.membersBI.name st.S false)
    (rbPut γ P mvcc.membersBI.name st'.S false) he hs)
    $$ [$Hbpkg $HB $Ht $Hl $Hbm $Hrb] as ⟨Hl, Hrb⟩
  · iintro !> %G %key %value %Φ !> ⟨Hrb, Hl, -, #Hkey, -⟩ HΦ
    wp_auto
    ihave Hd := dlPut_other (GF := GF) γ P mvcc.membersBI.name hsb
    ihave Hr := srdPut_other (GF := GF) γ P b mvcc.membersBI.name 1 hsb
    have hD := hDel G γ P W Pk Pr b t st bm mvcc.membersBI key (types.idStr id)
      DFrac.discard false 1 hm hp hhk (fun h => absurd h.1 (by decide))
      (fun h => absurd h (by rw [hsb]; decide)) false false (_hkc := by decide)
    simp only [Bool.false_eq_true, ↓reduceIte, rbPutCell] at hD
    wp_apply hD $$ [$Hbpkg $HB $Ht $Hl $Hbm $Hkey $Hrb $Hd $Hr] as ⟨Hl, #Hkey', Hrb, -⟩
    icases batchLockedG_key γ P b st' G false key (types.idStr id) $$ [$Hl] with
      ⟨%dq, Hk, Hback⟩
    · simp only [show st'.tx = st.tx from rfl, show st'.nm = st.nm from rfl]
      iexact Hkey'
    try wp_auto
    wp_apply hParse lg key dq id $$ [$Hpkg $Hk] as Hk
    ihave Hl := Hback $$ Hk
    try wp_auto
    wp_apply hStringer as %f -
    try wp_auto
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
    isplitr
    · ipureintro; rfl
    iintro %fs ⟨-, -⟩
    try wp_auto
    wp_apply hDebug lg _ _
    · iframe #
    try wp_auto
    iapply HΦ
    iframe Hl
    simp only [mvcc.membersBI, st', BSess.del] at *
    iexact Hrb
  have he'': bktEnts (bktOf st'.S mvcc.membersRemovedBI.name) = [] := by
    unfold st' BSess.del bktOf
    simp only [GMap.lookup_insert_ne _ _ (show mvcc.membersBI.name ≠ mvcc.membersRemovedBI.name by decide)]
    exact he'
  try wp_auto
  wp_apply (batchTxBuffered.UnsafeForEach.wp_empty hFE γ P W Pk Pr b t st' false bmr
    mvcc.membersRemovedBI _ he'') $$ [$Hbpkg $HB $Ht $Hl $Hbmr] as Hl
  ihave Hu := HU $$ [$Hl Hrb]
  · simp only [mvcc.membersBI, st'] at *
    iexact Hrb
  try wp_auto
  wp_apply Hu as HR
  try wp_auto
  iapply HΦ
  iexact HR

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

theorem schema.membershipBackend.wp_TrimMembershipFromBackendSingle
    (d : mvcc.KBReal) (W Pk : IProp GF) (mb lg : Loc)
    (qo : Qp) (S : GoString → Prop) (r : Data) (id : w64) (v : GoString)
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI)
    (hS : S mvcc.membersBI.name) (hSr : S mvcc.membersRemovedBI.name)
    (hmem : bktEnts (bktOf r mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf r mvcc.membersRemovedBI.name) = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        structFieldRef schema.membershipBackend go!"be" mb ↦□
          (interface.mkOk (go.GoType.PointerType backend.backend.ty) #d.be : GoInterface) ∗
        structFieldRef schema.membershipBackend go!"lg" mb ↦□ lg ∗ zapLoggerOk lg ∗
        isBackend d.γB d.P W Pk d.be ∗ (bOpen d.γB qo ∗ wbTok d.γB ∗ rbPart d.γB S r) }}
      (App (Val (mb @!! go.GoType.PointerType schema.membershipBackend.ty @!! go!"TrimMembershipFromBackend")) (Val #()))
    {{ RET #GoInterface.nil; bOpen d.γB qo ∗ rbOwnIn d.γB S (r.insert mvcc.membersBI.name ∅) }} :=
  schema.membershipBackend.TrimMembershipFromBackend.wp_proofSingle backend.backend.wp_BatchTx bbolt.Tx.wp_Bucket
    (batchTxBuffered.UnsafeDelete.wp_proofCellG false
      (batchTx.UnsafeDelete.wp_proofG bbolt.Tx.wp_Bucket backend.zap.wp_Stringer backend.zap.wp_Stack
        backend.zap.Logger.wp_Fatal bbolt.Bucket.wp_Delete backend.zap.wp_Error))
    batchTxBuffered.wp_UnsafeForEach backend.zap.Logger.wp_Info
    (zap.Logger.Debug.wp_proof backend.zap.Logger.wp_check backend.zapcore.CheckedEntry.wp_Write)
    backend.zap.wp_Stringer
    (schema.mustParseMemberIDFromBytes.wp_proof (snapshotmeta.MustParseMemberID.wp_proof
      (types.IDFromString.wp_proof _root_.Perennial.strconv.wp_ParseUint
        _root_.Perennial.strconv.NumError.wp_Error _root_.Perennial.strconv.NumError.wp_Unwrap)))
    d.γB d.P W Pk (fun _ => iprop(True)) d.be mb lg id v _ _
    (fun t => schema.Trim.wp_lock_standalone batchTxBuffered.wp_LockOutsideApply
      batchTxBuffered.wp_Unlock d W Pk t qo S r id v hm hmr hS hSr hmem hrem)

end Perennial.EtcdGrove
