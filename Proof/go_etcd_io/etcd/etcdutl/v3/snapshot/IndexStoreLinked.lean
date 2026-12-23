/- Restore writes the new WAL's index and term under the ordinary batch lock.
The file contents for Close include both writes even when Unlock leaves
them pending. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimParams
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.cindex.UpdateConsistentIndexForceLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestModel
public import Proof.encoding.binary.bigEndian__PutUint64

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode backend _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

private def indexStep (γ : BNames) (b : Loc) (st : BSess) : IProp GF :=
  iprop(batchLocked γ trimP b st ∗ rbPut γ trimP mvcc.metaBI.name st.S)

private theorem indexPut (γ : BNames) (b t : Loc) (st : BSess) (k : GoString) (x : w64)
    (hk : 0 < k.length) (hfit : k.length ≤ maxKeySize) (hfk : ¬ fkKey mvcc.metaBI.name k)
    (hp : sint.Z st.pend + 1 < 2 ^ 58) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ trimP iprop(True) iprop(True) b ∗ bF go!"batchTx" b ↦□ t ⊢
    schema.forcePut t k x (indexStep γ b st)
      (indexStep γ b (st.put mvcc.metaBI k (u64Be x) false)) := by
  unfold schema.forcePut indexStep
  iintro ⟨#Hpkg, #HB, #Ht⟩ %bk %key %val %Φ !> ⟨#Hmb, #Hk, Hv, Hl, Hr⟩ HΦ
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hbk := mvcc.meta_isBucket schema.bucket.ID.wp_proof schema.bucket.Name.wp_proof
    schema.bucket.IsSafeRangeBucket.wp_proof bk $$ [$Hpkg $Hmb]
  ihave Hhk := hkPut_of_not_HK (GF := GF) γ trimP mvcc.metaBI.name k st.S rfl
  ihave Hfk := fkPut_other (GF := GF) γ mvcc.metaBI.name k hfk
  ipersist Hv
  wp_apply (batchTxBuffered.wp_UnsafePut γ trimP iprop(True) iprop(True) (fun _ => iprop(True))
    b t st bk mvcc.metaBI key val k (u64Be x) trimP_has_meta hk hfit hp
    (fun h => absurd h (by decide)) (fun h => absurd h hfk)
    (fun h => False.elim (Bool.false_ne_true h)) (fun h => False.elim (Bool.false_ne_true h))
    false false (_hkc := by decide)) $$ [$Hbpkg $HB $Ht $Hl $Hbk $Hk $Hv $Hhk $Hr $Hfk]
    as ⟨-, Hl, -, Hr, -⟩
  iapply HΦ
  simp only [mvcc.metaBI, BSess.put] at *
  iframe Hl Hr

variable [HasExt reflectExt]

set_option maxHeartbeats 2000000 in
private theorem wp_indexLock (γ : BNames) (b t : Loc) (D : Data) (index term : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
       isBackend γ trimP iprop(True) iprop(True) b ∗ bF go!"batchTx" b ↦□ t ∗
       bOpen γ 1 ∗ wbTok γ ∗ rbOwn γ D }}
      (App (Val (t @!! go.GoType.PointerType backend.batchTxBuffered.ty @!! go!"LockOutsideApply")) (Val #()))
    {{ RET #(); schema.forceReady t index term
      (iprop(bOpen γ 1 ∗ rbOwn γ (apply.bkPut (apply.bkPut D schema.metaName schema.ciKeyBytes
        (u64Be index)) schema.metaName schema.termKeyBytes (u64Be term)))) }} := by
  iintro %Φ ⟨#Hpkg, #HB, #Ht, Ho, Hwb, Hrb⟩ HΦ
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  wp_apply (batchTxBuffered.wp_LockOutsideApply γ trimP iprop(True) iprop(True)
    (fun _ => iprop(True)) b t 1) $$ [$Hbpkg $HB $Ht $Ho] as
    ⟨%st, Hl, ⟨%Hfree, %-⟩, -, Ho⟩
  iunfold rbOwn at Hrb
  icases batchLocked_rbPart γ trimP b st (fun _ => True) D $$ [$Hl $Hrb] with ⟨Hl, Hrb, %Hag⟩
  have hD : D = st.S := by
    rw [trimP_data] at Hag
    exact GMap.ext fun n => (Hag n trivial).symm
  subst D
  have allMeta (r : Data) : rbPutAll (GF := GF) γ trimP mvcc.metaBI.name r = rbOwn γ r := by
    unfold rbPutAll
    rw [ite_eq_left (show trimP.RB mvcc.metaBI.name = true from rfl), trimP_data]
  icases rbPutAll_split γ trimP mvcc.metaBI.name st.S $$ [Hrb] with ⟨Hm, Hback⟩
  · rw [allMeta]
    iunfold rbOwn
    iexact Hrb
  let s1 := st.put mvcc.metaBI schema.ciKeyBytes (u64Be index) false
  let s2 := s1.put mvcc.metaBI schema.termKeyBytes (u64Be term) false
  have hlim := trimP_wf.2.2.1
  have hp0 := Hfree.2.1
  have hp1 : sint.Z s1.pend = sint.Z st.pend + 1 := by
    show sint.Z (st.pend + W64 1) = _; word
  have hp2 : sint.Z s2.pend = sint.Z s1.pend + 1 := by
    show sint.Z (s1.pend + W64 1) = _; word
  ihave Hci := indexPut γ b t st schema.ciKeyBytes index (by decide) (by decide) (by decide)
    (by omega) $$ [$Hpkg $HB $Ht]
  ihave Hterm := indexPut γ b t s1 schema.termKeyBytes term (by decide) (by decide) (by decide)
    (by omega) $$ [$Hpkg $HB $Ht]
  iapply HΦ
  iunfold schema.forceReady
  iexists indexStep γ b st, indexStep γ b s1, indexStep γ b s2
  iframe Hci Hterm
  isplitl [Hl Hm]
  · iunfold indexStep
    iframe Hl Hm
  iintro Hs %Ψ HΨ
  iunfold indexStep at Hs
  icases Hs with ⟨Hl, Hm⟩
  have hsame : ∀ n, n ≠ mvcc.metaBI.name → s2.S.lookup n = st.S.lookup n := by
    intro n hn
    simp only [s2, s1, BSess.put, GMap.lookup_insert_ne _ _ (Ne.symm hn)]
  ihave Hr := Hback $$ %s2.S %hsame Hm
  isimp only [allMeta] at Hr
  iunfold rbOwn at Hr
  have hv1 : viewSame trimP s1 :=
    mvcc.viewSame_putHB trimP_wf rfl trimP_has_meta (viewSame_of_freeOk Hfree)
  have hv2 : viewSame trimP s2 := mvcc.viewSame_putHB trimP_wf rfl trimP_has_meta hv1
  have hroom : sint.Z s2.pend + trimP.hookMax < 2 ^ 58 := by
    have := trimP_wf.2.2.2.1
    omega
  ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ trimP _ hv2
  wp_apply (batchTxBuffered.Unlock.spec_freeR batchTxBuffered.wp_Unlock γ trimP
    iprop(True) iprop(True) (fun _ => iprop(True)) b t s2 iprop(True) (fun _ => True) s2.S
    Hfree.2.2.2.2.1 hroom) $$ [$Hbpkg $HB $Ht $Hl $Hwb $Hr] as ⟨-, Hrb⟩
  · ileft; iframe Hth; ipureintro; exact ⟨Hnw, trivial, trivial, trivial, trivial⟩
  iapply HΨ
  iframe Ho
  iunfold rbOwn
  rw [show apply.bkPut (apply.bkPut st.S schema.metaName schema.ciKeyBytes (u64Be index))
    schema.metaName schema.termKeyBytes (u64Be term) = s2.S from rfl]
  iapply rbOwnIn_part γ (fun _ => True) s2.S $$ Hrb


/-- The restore path bypasses monotonicity checks, so the new term and
index need no ordering hypothesis relative to the old metadata. -/
theorem wp_indexStore (γ : BNames) (b t : Loc) (D : Data) (index term : w64)
    (hindex : index ≠ W64 0) (hterm : term ≠ W64 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
       isBackend γ trimP iprop(True) iprop(True) b ∗ bF go!"batchTx" b ↦□ t ∗
       bOpen γ 1 ∗ wbTok γ ∗ rbOwn γ D }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.cindex.UpdateConsistentIndexForce))
        (Val #(interface.mkOk (go.GoType.PointerType backend.batchTxBuffered.ty) #t)))
        (Val #index)) (Val #term))
    {{ RET #(); bOpen γ 1 ∗ rbOwn γ (apply.bkPut (apply.bkPut D schema.metaName schema.ciKeyBytes
        (u64Be index)) schema.metaName schema.termKeyBytes (u64Be term)) }} := by
  iintro %Φ ⟨#Hpkg, #HB, #Ht, Ho, Hwb, Hrb⟩ HΦ
  ihave #Hschema : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iapply (cindex.UpdateConsistentIndexForce.wp_proof binary.bigEndian.PutUint64.wp_proof
    t index term hindex hterm _ _ (wp_indexLock γ b t D index term))
    $$ %Φ [$Hpkg $Hschema $HB $Ht $Ho $Hwb $Hrb] HΦ

end Perennial.EtcdGrove.restore
