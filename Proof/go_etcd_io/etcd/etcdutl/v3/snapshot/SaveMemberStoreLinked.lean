/- Saving the replacement member during restore. The backend has no
post-lock hook, so LockInsideApply acquires the plain batch lock. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimParams
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.BackendMemberKey
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Proof.strconv.FormatUint
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__JSONModelMarshalPtr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jenc_S_string
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.jenc_Member
public import Proof.encoding.json.MarshalMemberPtr
public import Proof.encoding.json.Results
public import Net.Proof.models_lab.jsoncodec.Linked

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode backend _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

set_option maxHeartbeats 2000000 in
theorem wp_saveMemberStore (γ : BNames) (b mb m : Loc) (D : Data) (mm : apply.MemberM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
       schema.mbF go!"be" mb ↦□ (interface.mkOk (go.GoType.PointerType backend.backend.ty)
          #b : GoInterface) ∗ isBackend γ trimP iprop(True) iprop(True) b ∗
       bOpen γ 1 ∗ plHook γ func.nil ∗ wbTok γ ∗ rbOwn γ D ∗ membership.memberAt m 1 mm }}
      (App (Val (mb @!! go.GoType.PointerType schema.membershipBackend.ty @!!
        go!"MustSaveMemberToBackend")) (Val #m))
    {{ RET #(); bOpen γ 1 ∗ plHook γ func.nil ∗
       rbOwn γ (apply.bkPut D go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)) ∗
       membership.memberAt m 1 mm }} := by
  have hKey := schema.BackendMemberKey.wp_proof (GF := GF)
    (types.ID.String_ptr.wp_proof (types.ID.String.wp_proof strconv.FormatUint.wp_proof))
  have hMarshal := encoding.json.MarshalMemberPtr.wp_proof (GF := GF)
    _root_.Perennial.encoding.json.Marshal.wp
    (membership.Member.JSONModelMarshalPtr.wp_proof
      (membership.jenc_Member.wp_proof
        (membership.jenc_S_string.wp_proof _root_.Perennial.models_lab.jsoncodec.AppendString.wp
          _root_.Perennial.models_lab.jsoncodec.AppendRaw.wp)
        _root_.Perennial.models_lab.jsoncodec.AppendString.wp _root_.Perennial.models_lab.jsoncodec.AppendRaw.wp
        _root_.Perennial.models_lab.jsoncodec.AppendUint.wp _root_.Perennial.models_lab.jsoncodec.AppendBool.wp))
  wp_start as ⟨#Hbe, #HB, Ho, Hhk, Hwb, Hrb, Hmem⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hjpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bm, #HM, -⟩, -, -, -⟩
  ihave #Hbm := schema.members_isBucket schema.bucket.ID.wp_proof schema.bucket.Name.wp_proof
    schema.bucket.IsSafeRangeBucket.wp_proof bm $$ [$Hpkg $HM]
  icases membership.memberAt_rec m mm $$ Hmem with ⟨%pu, %cu, Hm, Hpus, #Hcus, %Hjs, Hback⟩
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply hKey mm.id $$ [$Hpkg] as %ks Hks
  ipersist Hks
  try wp_auto
  wp_apply (hMarshal m (DFrac.own 1) (membership.memberRec mm pu cu) (DFrac.own 1) DFrac.discard
      mm.peerURLs mm.clientURLs) $$ [Hm Hpus] as %vs ⟨Hm, Hpus, -, Hvs⟩
  · iframe Hm Hpus; iframe #
  ihave Hmem := Hback $$ Hm Hpus
  ipersist Hvs
  ihave #Hvs' : (vs ↦*□ apply.memberEnc mm : IProp GF) $$ []
  · rw [← Hjs]; iexact Hvs
  try wp_auto
  wp_apply (backend.backend.wp_BatchTx γ trimP iprop(True) iprop(True) (fun _ => iprop(True)) b)
    $$ [$Hbpkg $HB] as %t #Ht
  try wp_auto
  wp_apply (batchTxBuffered.wp_LockInsideApply γ trimP iprop(True) iprop(True)
    (fun _ => iprop(True)) b t 1 (DFrac.own (1 : Qp).half) func.nil iprop(True) iprop(True))
    $$ [$Hbpkg $HB $Ht $Ho $Hhk] as ⟨%st, Hl, %Hfree, -, -, -, Ho, Hhk⟩
  · isplitr
    · itrivial
    ileft
    isplitr
    · ipureintro; rfl
    iintro -; itrivial
  try wp_auto
  iunfold rbOwn at Hrb
  icases batchLocked_rbPart γ trimP b st (fun _ => True) D $$ [$Hl $Hrb] with ⟨Hl, Hrb, %Hag⟩
  have hD : D = st.S := by
    rw [trimP_data] at Hag
    exact GMap.ext fun n => (Hag n trivial).symm
  subst D
  have allMembers (r : Data) : rbPutAll (GF := GF) γ trimP mvcc.membersBI.name r = rbOwn γ r := by
    unfold rbPutAll
    rw [ite_eq_left (show trimP.RB mvcc.membersBI.name = true from rfl), trimP_data]
  icases rbPutAll_split γ trimP mvcc.membersBI.name st.S $$ [Hrb] with ⟨Hm, Hrest⟩
  · rw [allMembers]
    iunfold rbOwn
    iexact Hrb
  ihave Hhkp := hkPut_of_not_HK (GF := GF) γ trimP mvcc.membersBI.name (types.idStr mm.id) st.S rfl
  have hfk : ¬ fkKey mvcc.membersBI.name (types.idStr mm.id) :=
    fun h => absurd h.1 (by decide)
  ihave Hfkp := fkPut_other (GF := GF) γ mvcc.membersBI.name (types.idStr mm.id) hfk
  have hlen0 : 0 < (types.idStr mm.id).length := by
    have := types.hexNatF_ne_nil (mm.id.toNat + 1) mm.id.toNat (by omega)
    unfold types.idStr
    exact List.length_pos_iff.mpr this
  have hlen1 : (types.idStr mm.id).length ≤ maxKeySize := by
    have := types.idStr_length mm.id
    unfold maxKeySize; omega
  have hlim := trimP_wf.2.2.1
  have hp0 := Hfree.2.1
  wp_apply (batchTxBuffered.wp_UnsafePut γ trimP iprop(True) iprop(True) (fun _ => iprop(True))
    b t st bm mvcc.membersBI ks vs (types.idStr mm.id) (apply.memberEnc mm)
    trimP_has_members hlen0 hlen1 (by omega)
    (fun h => absurd h (by decide)) (fun h => absurd h hfk)
    (fun h => False.elim (Bool.false_ne_true h)) (fun h => False.elim (Bool.false_ne_true h))
    false false (_hkc := by decide)) $$ [$Hbpkg $HB $Ht $Hl $Hbm $Hks $Hvs' $Hhkp $Hm $Hfkp]
    as ⟨-, Hl, -, Hm, -⟩
  let s1 := st.put mvcc.membersBI (types.idStr mm.id) (apply.memberEnc mm) false
  have hsame : ∀ n, n ≠ mvcc.membersBI.name → s1.S.lookup n = st.S.lookup n := by
    intro n hn
    simp only [s1, BSess.put, GMap.lookup_insert_ne _ _ (Ne.symm hn)]
  ihave Hr := Hrest $$ %s1.S %hsame [Hm]
  · iExactEq Hm; rfl
  isimp only [allMembers] at Hr
  iunfold rbOwn at Hr
  have hv1 : viewSame trimP s1 :=
    mvcc.viewSame_putHB trimP_wf rfl trimP_has_members (viewSame_of_freeOk Hfree)
  have hroom : sint.Z s1.pend + trimP.hookMax < 2 ^ 58 := by
    have := trimP_wf.2.2.2.1
    have hp1 : sint.Z s1.pend = sint.Z st.pend + 1 := by
      show sint.Z (st.pend + W64 1) = _; word
    omega
  ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ trimP _ hv1
  try wp_auto
  wp_apply (batchTxBuffered.Unlock.spec_freeR batchTxBuffered.wp_Unlock γ trimP
    iprop(True) iprop(True) (fun _ => iprop(True)) b t s1 iprop(True) (fun _ => True) s1.S
    Hfree.2.2.2.2.1 hroom) $$ [$Hbpkg $HB $Ht $Hl $Hwb $Hr] as ⟨-, Hrb⟩
  · ileft; iframe Hth; ipureintro; exact ⟨Hnw, trivial, trivial, trivial, trivial⟩
  try wp_auto
  iapply HΦ
  iframe Ho Hhk Hmem
  iunfold rbOwn
  rw [show apply.bkPut st.S go!"members" (apply.memberKey mm.id) (apply.memberEnc mm) = s1.S from rfl]
  iapply rbOwnIn_part γ (fun _ => True) s1.S $$ Hrb

end Perennial.EtcdGrove.restore
