/- During restore the cluster owns its backend field. Creating the three
membership buckets uses one ordinary batch and keeps every other bucket. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimParams
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBktsFresh
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode backend restore _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

theorem schema.membershipBackend.MustCreateBackendBuckets.wp_proofStore
    (γ : BNames) (b mbl : Loc) (D : Data) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
       structFieldRef schema.membershipBackend go!"be" mbl ↦□
         (interface.mkOk (go.GoType.PointerType backend.backend.ty) #b : GoInterface) ∗
       isBackend γ trimP iprop(True) iprop(True) b ∗ bOpen γ 1 ∗ wbTok γ ∗ rbOwn γ D }}
      (App (Val (mbl @!! go.GoType.PointerType schema.membershipBackend.ty
        @!! go!"MustCreateBackendBuckets")) (Val #()))
    {{ RET #(); bOpen γ 1 ∗ rbOwn γ (schema.withMemBkts D) }} := by
  wp_start as ⟨#Hbe, #HB, Ho, Hwb, Hrb⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bm, #HM, -⟩, -, ⟨%bmr, #HMR, -⟩,
    ⟨%bc, #HC, -⟩, -⟩
  ihave #Hbm := schema.members_isBucket schema.bucket.ID.wp_proof schema.bucket.Name.wp_proof
    schema.bucket.IsSafeRangeBucket.wp_proof bm $$ [$Hpkg $HM]
  ihave #Hbmr := schema.membersRemoved_isBucket schema.bucket.ID.wp_proof schema.bucket.Name.wp_proof
    schema.bucket.IsSafeRangeBucket.wp_proof bmr $$ [$Hpkg $HMR]
  ihave #Hbc := schema.cluster_isBucket schema.bucket.ID.wp_proof schema.bucket.Name.wp_proof
    schema.bucket.IsSafeRangeBucket.wp_proof bc $$ [$Hpkg $HC]
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply (backend.backend.wp_BatchTx γ trimP iprop(True) iprop(True) (fun _ => iprop(True)) b)
    $$ [$Hbpkg $HB] as %t #Ht
  try wp_auto
  wp_apply (batchTxBuffered.wp_LockOutsideApply γ trimP iprop(True) iprop(True)
    (fun _ => iprop(True)) b t 1) $$ [$Hbpkg $HB $Ht $Ho] as ⟨%st, Hl, ⟨%Hfree, -⟩, -, Ho⟩
  iunfold rbOwn at Hrb
  have hlim := trimP_wf.2.2.1
  have hp0 := Hfree.2.1
  try wp_auto
  wp_apply (schema.create_any batchTxBuffered.wp_UnsafeCreateBucket γ trimP iprop(True) iprop(True)
    b t st bm mvcc.membersBI (fun _ => True) D trivial rfl trimP_has_members (by decide) (by decide)
    (by omega)) $$ [$Hbpkg $HB $Ht $Hl $Hbm $Hrb] as ⟨Hl, Hrb⟩
  have hp1 : sint.Z (st.create mvcc.membersBI).pend = sint.Z st.pend + 1 := by
    show sint.Z (st.pend + W64 1) = _; word
  try wp_auto
  wp_apply (schema.create_any batchTxBuffered.wp_UnsafeCreateBucket γ trimP iprop(True) iprop(True)
    b t _ bmr mvcc.membersRemovedBI (fun _ => True) _ trivial rfl trimP_has_removed (by decide) (by decide)
    (by omega)) $$ [$Hbpkg $HB $Ht $Hl $Hbmr $Hrb] as ⟨Hl, Hrb⟩
  have hp2 : sint.Z ((st.create mvcc.membersBI).create mvcc.membersRemovedBI).pend =
      sint.Z st.pend + 2 := by
    show sint.Z (st.pend + W64 1 + W64 1) = _; word
  try wp_auto
  wp_apply (schema.create_any batchTxBuffered.wp_UnsafeCreateBucket γ trimP iprop(True) iprop(True)
    b t _ bc mvcc.clusterBI (fun _ => True) _ trivial rfl trimP_has_cluster (by decide) (by decide)
    (by omega)) $$ [$Hbpkg $HB $Ht $Hl $Hbc $Hrb] as ⟨Hl, Hrb⟩
  have hvs := mvcc.viewSame_create mvcc.clusterBI (mvcc.viewSame_create mvcc.membersRemovedBI
    (mvcc.viewSame_create mvcc.membersBI (viewSame_of_freeOk Hfree)))
  let st3 := ((st.create mvcc.membersBI).create mvcc.membersRemovedBI).create mvcc.clusterBI
  have hroom : sint.Z st3.pend + trimP.hookMax < 2 ^ 58 := by
    have h2 := trimP_wf.2.2.2.1
    have : sint.Z st3.pend = sint.Z st.pend + 3 := by
      show sint.Z (st.pend + W64 1 + W64 1 + W64 1) = _; word
    omega
  ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ trimP _ hvs
  try wp_auto
  wp_apply (batchTxBuffered.Unlock.spec_freeR batchTxBuffered.wp_Unlock γ trimP
    iprop(True) iprop(True) (fun _ => iprop(True)) b t st3 iprop(True) (fun _ => True)
    (schema.withMemBkts D) Hfree.2.2.2.2.1 hroom) $$ [$Hbpkg $HB $Ht $Hl $Hwb Hrb] as ⟨-, Hrb⟩
  · isplitl [Hrb]
    · simp only [schema.withMemBkts, mvcc.membersBI, mvcc.membersRemovedBI, mvcc.clusterBI, bktOf,
        GMap.lookup_insert_ne _ _ (show go!"members" ≠ go!"members_removed" by decide),
        GMap.lookup_insert_ne _ _ (show go!"members" ≠ go!"cluster" by decide),
        GMap.lookup_insert_ne _ _ (show go!"members_removed" ≠ go!"cluster" by decide)] at *
      iexact Hrb
    ileft; iframe Hth; ipureintro; exact ⟨Hnw, trivial, trivial, trivial, trivial⟩
  iapply HΦ
  iframe Ho
  iunfold rbOwn
  iapply rbOwnIn_part γ _ _ $$ Hrb

variable [go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

abbrev restore.setBackendStoreSpec (γ : BNames) (b c : Loc) (oldv : GoInterface) (mbl : Loc)
    (D : Data) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
       structFieldRef membership.RaftCluster go!"be" c ↦ oldv ∗
       structFieldRef schema.membershipBackend go!"be" mbl ↦□
         (interface.mkOk (go.GoType.PointerType backend.backend.ty) #b : GoInterface) ∗
       isBackend γ trimP iprop(True) iprop(True) b ∗ bOpen γ 1 ∗ wbTok γ ∗ rbOwn γ D }}
      (App (Val (c @!! go.GoType.PointerType membership.RaftCluster.ty @!! go!"SetBackend"))
        (Val #(interface.mkOk (go.GoType.PointerType schema.membershipBackend.ty) #mbl)))
    {{ RET #(); structFieldRef membership.RaftCluster go!"be" c ↦
         (interface.mkOk (go.GoType.PointerType schema.membershipBackend.ty) #mbl : GoInterface) ∗
       bOpen γ 1 ∗ rbOwn γ (schema.withMemBkts D) }}

theorem membership.RaftCluster.SetBackend.wp_proofStore
    (γ : BNames) (b c : Loc) (oldv : GoInterface) (mbl : Loc) (D : Data) :
    setBackendStoreSpec (GF := GF) γ b c oldv mbl D := by
  unfold setBackendStoreSpec
  wp_start as ⟨Hfld, #Hbe, #HB, Ho, Hwb, Hrb⟩
  wp_auto
  wp_apply (schema.membershipBackend.MustCreateBackendBuckets.wp_proofStore γ b mbl D)
    $$ [$Hpkg2 $Hbe $HB $Ho $Hwb $Hrb] as ⟨Ho, Hrb⟩
  try wp_auto
  iapply HΦ
  iframe Hfld Ho Hrb

theorem restore.wp_setBackendStore (γ : BNames) (b c : Loc) (oldv : GoInterface) (mbl : Loc)
    (D : Data) : setBackendStoreSpec (GF := GF) γ b c oldv mbl D :=
  membership.RaftCluster.SetBackend.wp_proofStore γ b c oldv mbl D

end Perennial.EtcdGrove
