/-
Proof of `Spec/.../schema/membershipBackend__MustSaveMemberToBackend.lean` (msm-noax, 2026-12-04): the member's
record put back together from `memberAt` (`memberAt_rec`), `BackendMemberKey`, `json.Marshal(m)` over the
encoding/json model (`encoding.json.MarshalMemberPtr`: the generated `Member.JSONModelMarshalPtr`, no error, so no
panic; its bytes are `apply.memberEnc mm`, `memberJson_eq_encB`), the backend's `BatchTx`, `LockInsideApply` (the
caller's critical-section contract: its hook's triple, then its update), `UnsafePut(Members, key, value)` (a hook
bucket: nothing the readers see changes) and the deferred `Unlock`, which gives the part back idle. As
`MustDeleteMemberFromBackend`'s proof. Until 2026-12-04 a trust-boundary axiom (names-only; D43 M5b′, 2026-10-26).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.BackendMemberKey
public import Spec.encoding.json.MarshalMemberPtr
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberEnc
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section member
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.etcd.server.v3.etcdserver.api

/-- The record of a member of value `mm` whose URL slices are `pu`, `cu`. -/
abbrev membership.memberRec (mm : apply.MemberM) (pu cu : GoSlice) : membership.Member :=
  membership.Member.mk mm.id (membership.RaftAttributes.mk pu mm.isLearner)
    (membership.Attributes.mk mm.name cu)

open Classical in
/-- **The model's `json.Marshal` of a member's record is `apply.memberEnc`** of its value, the peer-URL slice's
nil-ness the value's flag. -/
theorem membership.memberJson_rec (mm : apply.MemberM) (pu cu : GoSlice)
    (hpn : mm.peerNil = true ↔ pu = slice.nil) (hp : pu = slice.nil → mm.peerURLs = [])
    (hc : cu = slice.nil → mm.clientURLs = []) :
    membership.memberJson (membership.memberRec mm pu cu) mm.peerURLs mm.clientURLs =
      apply.memberEnc mm := by
  rw [membership.memberJson_eq_encB _ _ _ hp hc]
  have hb : decide (pu = slice.nil) = mm.peerNil :=
    Bool.eq_iff_iff.mpr ⟨fun h => hpn.2 (of_decide_eq_true h), fun h => decide_eq_true (hpn.1 h)⟩
  try simp only []
  rw [hb]
  rfl

/-- **A member's record, whole** (msm-noax): `memberAt m 1 mm` is the record's points-to (`typedPointsto_combine`,
at the member and at its two embedded structs, whose addresses `memberAt` holds non-nil), its URL slices, the
model's `json.Marshal` of it, and the way back. -/
theorem membership.memberAtPeer_rec (m : Loc) (mm : apply.MemberM) (pu : GoSlice) :
    membership.memberAtPeer (GF := GF) m pu 1 mm ⊢ ∃ cu : GoSlice,
      m ↦ membership.memberRec mm pu cu ∗ pu ↦* mm.peerURLs ∗ cu ↦*□ mm.clientURLs ∗
      ⌜membership.memberJson (membership.memberRec mm pu cu) mm.peerURLs mm.clientURLs =
        apply.memberEnc mm⌝ ∗
      (m ↦ membership.memberRec mm pu cu -∗ pu ↦* mm.peerURLs -∗ membership.memberAtPeer m pu 1 mm) := by
  unfold membership.memberAtPeer
  iintro ⟨%Hnn, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, #Hcus, %Hpn⟩
  obtain ⟨hpn, hra, hat⟩ := Hpn
  ihave %Hpul := ownSlice_len _ _ _ $$ Hpus
  ihave %Hcul := ownSlice_len _ _ _ $$ Hcus
  have hp : pu = slice.nil → mm.peerURLs = [] := fun h => by
    subst h; exact List.eq_nil_of_length_eq_zero (by rw [Hpul.1]; rfl)
  have hc : cu = slice.nil → mm.clientURLs = [] := fun h => by
    subst h; exact List.eq_nil_of_length_eq_zero (by rw [Hcul.1]; rfl)
  ihave Hra : (membership.mRaftAttrAddr m ↦ membership.RaftAttributes.mk pu mm.isLearner : IProp GF)
    $$ [Hpu Hil]
  · iapply typedPointsto_combine _ _ _ hra
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hat : (membership.mAttrAddr m ↦ membership.Attributes.mk mm.name cu : IProp GF) $$ [Hnm Hcu]
  · iapply typedPointsto_combine _ _ _ hat
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iexists cu
  isplitl [Hid Hra Hat]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iframe Hpus Hcus
  isplitr
  · ipureintro; exact membership.memberJson_rec mm pu cu hpn hp hc
  iintro Hm Hpus
  iStructNamed Hm
  iStructNamed RaftAttributes
  iStructNamed Attributes
  isplitr; (ipureintro; exact Hnn)
  iexists cu
  iframe
  try iframe Hcus
  try (ipureintro; exact ⟨hpn, hra, hat⟩)

theorem membership.memberAt_rec (m : Loc) (mm : apply.MemberM) :
    membership.memberAt (GF := GF) m 1 mm ⊢ ∃ pu cu : GoSlice,
      m ↦ membership.memberRec mm pu cu ∗ pu ↦* mm.peerURLs ∗ cu ↦*□ mm.clientURLs ∗
      ⌜membership.memberJson (membership.memberRec mm pu cu) mm.peerURLs mm.clientURLs =
        apply.memberEnc mm⌝ ∗
      (m ↦ membership.memberRec mm pu cu -∗ pu ↦* mm.peerURLs -∗ membership.memberAt m 1 mm) := by
  iintro Hm
  icases (membership.memberAt_peer m 1 mm).1 $$ Hm with ⟨%pu, Hm⟩
  icases membership.memberAtPeer_rec m mm pu $$ Hm with ⟨%cu, Hm, Hpus, Hcus, %Hjs, Hback⟩
  iexists pu, cu
  iframe Hm Hpus Hcus
  isplitr; (ipureintro; exact Hjs)
  iintro Hm Hpus
  iapply (membership.memberAt_peer m 1 mm).2
  iexists pu
  iapply Hback $$ Hm Hpus

end member

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]


set_option maxHeartbeats 1600000 in
theorem schema.membershipBackend.MustSaveMemberToBackend.wp_proofClosePeer
    (hKey : schema.BackendMemberKey.spec (GF := GF) (hG := hG))
    (hMarshal : encoding.json.MarshalMemberPtr.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustSaveMemberToBackend.specClosePeer (GF := GF) (hG := hG) := by
  intro pu mb lg d P f Pre Q Post S bk m mm W Pr hS _hbm hm
  wp_start as ⟨#Hbe, #Hlgf, %Hlg, #Hhk, %Hf, Hpre, Hrun, Hwt, Hrt, #HB, Hrb, Hmem, HU⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hjpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bm, #HM, -⟩, -, -, -⟩
  ihave #Hbm := schema.members_isBucket hID hName hSafe bm $$ [$Hpkg $HM]
  icases backend.isBackend_b d.γB d.P W P d.be Pr $$ HB with ⟨%t', %rt, %db, %lg', -, -, -, -, -, -, -, -,
    -, -, -, %HPw⟩
  -- the bucket's parameters
  have hRBm : d.P.RB mvcc.membersBI.name = true := schema.kb_RB d _ (by decide)
  have hSBm : d.P.SB mvcc.membersBI.name = false := schema.kb_SB d _ (by decide)
  have hHBm : d.P.HB mvcc.membersBI.name = true := schema.kb_HB d _ (by decide)
  -- the member's record, whole
  icases membership.memberAtPeer_rec m mm pu $$ Hmem with ⟨%cu, Hm, Hpus, #Hcus, %Hjs, Hback⟩
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- `mkey := BackendMemberKey(m.ID)`
  wp_apply (hKey mm.id) $$ [$Hpkg] as %ks Hks
  ipersist Hks
  (try wp_auto)
  -- `mvalue, err := json.Marshal(m)`: no error
  wp_apply (hMarshal m (DFrac.own 1) (membership.memberRec mm pu cu) (DFrac.own 1) DFrac.discard
      mm.peerURLs mm.clientURLs) $$ [Hm Hpus] as %vs ⟨Hm, Hpus, -, Hvs⟩
  · iframe Hm Hpus; iframe #
  ihave Hmem := Hback $$ Hm Hpus
  ipersist Hvs
  ihave #Hvs' : (vs ↦*□ apply.memberEnc mm : IProp GF) $$ []
  · rw [← Hjs]; iexact Hvs
  (try wp_auto)
  wp_apply (hBT d.γB d.P W P Pr d.be) $$ [$Hbpkg $HB] as %t #Ht
  (try wp_auto)
  -- `LockInsideApply()`: the hook's triple from the caller's contract
  ihave Hrun := mvcc.api.hookRun_lent (GF := GF) P f Pre Q _ Hf $$ Hrun
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLI d.γB d.P W P Pr d.be t backend.rdOpen DFrac.discard f Pre Q)
    $$ [$Hbpkg $HB $Ht $Ho $Hhk $Hpre Hrun] as ⟨%st, Hl, %Hfree, HW, HQ, HPr, Ho, -⟩
  · iright
    isplitr
    · ipureintro; exact Hf
    iexact Hrun
  (try wp_auto)
  have hlim := HPw.2.2.1
  have hp0 := Hfree.2.1
  -- `UnsafePut(Members, mkey, mvalue)`
  icases backend.batchLocked_rbPart d.γB d.P d.be st S bk $$ [$Hl $Hrb] with ⟨Hl, Hrb, %HagS⟩
  icases schema.rbPart_focus d.γB S bk mvcc.membersBI.name hS $$ Hrb with ⟨Hr, Hback2⟩
  icases backend.batchLocked_rbPart d.γB d.P d.be st (· = mvcc.membersBI.name) bk $$ [$Hl $Hr]
    with ⟨Hl, Hr, %Hag⟩
  have hSm : st.S.lookup mvcc.membersBI.name = bk.lookup mvcc.membersBI.name := by
    have h := Hag _ rfl
    rw [backend.rbData_lookup, hRBm] at h
    simpa using h
  ihave Hr : backend.rbPut d.γB d.P mvcc.membersBI.name st.S $$ [Hr]
  · rw [schema.rbPut_tracked _ _ _ _ hRBm]
    iapply (backend.rbPart_congr _ _ (backend.rbData d.P st.S) bk (fun n hn => Hag n hn)).2 $$ Hr
  ihave Hhkp := backend.hkPut_of_not_HK (GF := GF) d.γB d.P mvcc.membersBI.name (types.idStr mm.id)
    st.S (schema.kb_HK d _ _ (by decide))
  ihave Hfkp := backend.fkPut_other (GF := GF) d.γB mvcc.membersBI.name (types.idStr mm.id)
    (fun h => by unfold backend.fkKey at h; exact absurd h.1 (by decide))
  have hlen0 : 0 < (types.idStr mm.id).length := by
    have := types.hexNatF_ne_nil (mm.id.toNat + 1) mm.id.toNat (by omega)
    unfold types.idStr
    exact List.length_pos_iff.mpr this
  have hlen1 : (types.idStr mm.id).length ≤ backend.maxKeySize := by
    have := types.idStr_length mm.id
    unfold backend.maxKeySize; omega
  wp_apply (hUP d.γB d.P W P Pr d.be t st bm mvcc.membersBI ks vs (types.idStr mm.id)
      (apply.memberEnc mm) hm hlen0 hlen1 (by omega) (fun h => absurd h (by rw [hSBm]; decide))
      (fun h => by unfold backend.fkKey at h; exact absurd h.1 (by decide))
      (mvcc.KBReal.P_hv_of_ne d (by decide))
      (mvcc.KBReal.P_hw_of_ne d (by decide)) false false
      (_hkc := by decide))
    $$ [$Hbpkg $HB $Ht $Hl $Hbm $Hks $Hvs' $Hhkp $Hr $Hfkp] as ⟨-, Hl, -, Hr, -⟩
  -- the part of `members`, at the entry put
  let st1 := st.put mvcc.membersBI (types.idStr mm.id) (apply.memberEnc mm) false false
  have hl1 : ∀ n, n = mvcc.membersBI.name →
      (backend.rbData d.P st1.S).lookup n =
        (bk.insert mvcc.membersBI.name
          (((bk.lookup mvcc.membersBI.name).getD ∅).insert (types.idStr mm.id)
            (apply.memberEnc mm))).lookup n := by
    intro n hn
    subst hn
    rw [backend.rbData_lookup, if_pos hRBm]
    show (st.S.insert _ ((backend.bktOf st.S _).insert _ _)).lookup _ = _
    rw [GMap.lookup_insert, GMap.lookup_insert]
    unfold backend.bktOf
    rw [hSm]
  ihave Hr : backend.rbPart d.γB (· = mvcc.membersBI.name) (bk.insert mvcc.membersBI.name
      (((bk.lookup mvcc.membersBI.name).getD ∅).insert (types.idStr mm.id)
        (apply.memberEnc mm))) $$ [Hr]
  · iapply (backend.rbPart_congr _ _ _ _ hl1).1
    rw [← schema.rbPut_tracked (GF := GF) d.γB d.P mvcc.membersBI.name _ hRBm]
    iExactEq Hr
    rfl
  ihave Hrb := Hback2 $$ %(((bk.lookup mvcc.membersBI.name).getD ∅).insert (types.idStr mm.id)
    (apply.memberEnc mm)) Hr
  (try wp_auto)
  -- the deferred `Unlock()`: a write into a hook bucket, nothing the readers see changed
  have hvs : backend.viewSame d.P st1 :=
    mvcc.viewSame_putHB HPw hHBm hm (backend.viewSame_of_freeOk Hfree)
  have hroom : sint.Z st1.pend + d.P.hookMax < 2 ^ 58 := by
    have h2 := HPw.2.2.2.1
    have : sint.Z st1.pend = sint.Z st.pend + 1 := by
      show sint.Z (st.pend + W64 1) = _; word
    omega
  ihave ⟨#Hth, %Hnw⟩ := backend.viewSame_thin d.γB d.P _ hvs
  -- the caller's update of `Pr`, from the session's start to its end (D11 (b) slice 4)
  have hmod := backend.rbAgree_modify (P := d.P) (S := S) (D := st.S) (bk := bk) (n := mvcc.membersBI.name)
    (fun b => b.insert (types.idStr mm.id) (apply.memberEnc mm)) HagS hRBm hS
  icases backend.batchLocked_rb_split d.γB d.P d.be st1 $$ Hl with ⟨Hrb1, Hback1⟩
  iunfold backend.rbCloseS at HU
  imod HU $$ %(backend.rbData d.P st.S) %(backend.rbData d.P st1.S) %HagS %hmod.1 %hmod.2 HQ HPr Hrb1 with ⟨HP, HPost, HPr, Hrb1⟩
  ihave Hl := Hback1 $$ Hrb1
  iunfold apply.bkWT at Hwt
  wp_apply (backend.batchTxBuffered.Unlock.spec_freeR hUL d.γB d.P W P Pr d.be t st1 Post S _
      Hfree.2.2.2.2.1 hroom) $$ [$Hbpkg $HB $Ht $Hl $Hwt $Hrb HW HP HPost HPr] as ⟨HPost, Hrb⟩
  · ileft; iframe HW HP HPost Hth HPr; ipureintro; exact Hnw
  (try wp_auto)
  iapply HΦ
  iframe HPost Hmem
  isplitl [Hrd Ho]
  · iunfold apply.bkRT; iframe Hrd Ho
  iExactEq Hrb
  rfl

theorem schema.membershipBackend.MustSaveMemberToBackend.wp_proofClose
    (hKey : schema.BackendMemberKey.spec (GF := GF) (hG := hG))
    (hMarshal : encoding.json.MarshalMemberPtr.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustSaveMemberToBackend.specClose (GF := GF) (hG := hG) := by
  have h := schema.membershipBackend.MustSaveMemberToBackend.wp_proofClosePeer
    hKey hMarshal hBT hLI hUP hUL hID hName hSafe
  intro mb lg d P f Pre Q Post S bk m mm W Pr hS hbm hm
  iintro %Φ ⟨Hpkg, Hbe, Hlg, Hnn, Hhk, Hf, Hpre, Hrun, Hwt, Hrt, HB, Hrb, Hmem, HU⟩ HΦ
  icases (membership.memberAt_peer m 1 mm).1 $$ Hmem with ⟨%pu, Hmem⟩
  iapply (h pu mb lg d P f Pre Q Post S bk m mm W Pr hS hbm hm)
    $$ [Hpkg Hbe Hlg Hnn Hhk Hf Hpre Hrun Hwt Hrt HB Hrb Hmem HU]
  · iframe
  inext
  iintro ⟨Hpost, Hrt, Hrb, Hmem⟩
  iapply HΦ
  iframe Hpost Hrt Hrb
  iapply (membership.memberAt_peer m 1 mm).2
  iexists pu
  iexact Hmem

theorem schema.membershipBackend.MustSaveMemberToBackend.ofClose
    (h : schema.membershipBackend.MustSaveMemberToBackend.specClose (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustSaveMemberToBackend.specPlain (GF := GF) (hG := hG) := by
  intro mb lg d P f Pre Q Post S bk m mm W Pr hS hbm hm
  iintro %Φ ⟨#Hpkg, #Hbe, #Hlgf, %Hlg, #Hhk, %Hf, Hcs, Hwt, Hrt, #HB, Hrb, Hmem, HU⟩ HΦ
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨Hpre, Hrun, Hcl⟩
  iapply (h mb lg d P f Pre Q Post S bk m mm W Pr hS hbm hm) $$ [Hpre Hrun Hcl Hwt Hrt Hrb Hmem HU] HΦ
  iframe Hpkg Hbe Hlgf Hhk Hpre Hrun Hwt Hrt HB Hrb Hmem
  isplitr
  · ipureintro; exact Hlg
  isplitr
  · ipureintro; exact Hf
  iunfold backend.rbCloseS
  iintro %v0 %v1 %h0 %h1 %hoff HQ HPr Hrb1
  imod Hcl $$ HQ with ⟨HP, HPost⟩
  iframe HP HPost Hrb1
  iunfold backend.rbUpdS at HU
  iapply HU $$ %v0 %v1 %h0 %h1 %hoff HPr

theorem schema.membershipBackend.MustSaveMemberToBackend.wp_proof
    (hKey : schema.BackendMemberKey.spec (GF := GF) (hG := hG))
    (hMarshal : encoding.json.MarshalMemberPtr.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    schema.membershipBackend.MustSaveMemberToBackend.spec (GF := GF) (hG := hG) := by
  have h := schema.membershipBackend.MustSaveMemberToBackend.wp_proofClose hKey hMarshal hBT hLI hUP hUL hID hName hSafe
  exact ⟨schema.membershipBackend.MustSaveMemberToBackend.ofClose h, h⟩

end proof

end EtcdGrove
end Perennial
