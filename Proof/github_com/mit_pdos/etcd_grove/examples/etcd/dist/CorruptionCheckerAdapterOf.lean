/-
**The adapter laws from their callees' specs** (#99, 2026-12-19): `adapterPeer.law` (and the others, as they
are proved) from the specs of the methods it calls, as hypotheses (`hasherAdapter.PeerHashByRev.spec`, ...).
A linking module applies them to the linked results (`<law>_holds`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptionCheckerAdapter
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.hasherAdapter__PeerHashByRev
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LinearizableReadNotify
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.hasherAdapter__ReqTimeout

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- An entry of `getPeerHashKVs`' result at a positive revision, made read-only, is a peer answer of a
member's vocabulary. -/
theorem peerAnsOk_of_entry (U : w64 → Option (List GoString)) (me rev : w64) (γ : ServerRaftNames)
    (γk : KVNames) (γr : ReadNames) (T : IProp GF) (l : Loc) (hrev : 0 < sint.Z rev) :
    hkvPeerEntry U me (fun _ => hkvMemberAns γ γk) rev l ⊢
      |==> peerAnsOk (memberVocab γ γk γr T) rev l := by
  iintro He
  iunfold hkvPeerEntry at He
  icases He with ⟨%p, %us, Hl, #Heps, %hU, Hcase⟩
  ipersist Hl
  icases Hcase with (⟨%herr, Hrcv⟩ | ⟨%hnil, #Herr⟩)
  · iunfold hkvRespRcvd at Hrcv
    icases Hrcv with ⟨%v, %hd, Hr, Hh, %hnn, #Hans⟩
    ipersist Hr
    ipersist Hh
    iunfold hkvMemberAns at Hans
    ihave Hans' := Hans $$ %(by omega)
    icases Hans' with ⟨#HH, %hhrev, %A, #HA, %hA⟩
    have hrq : (hkvAnsOf v hd).hrev = rev := hhrev (by intro h0; subst h0; simp at hrev)
    imodintro
    iunfold peerAnsOk
    iexists p
    iframe Hl
    iright
    iexists v, hd
    isplitr
    · ipureintro; exact hnn.1
    iframe Hr
    isplitr
    · ipureintro; exact hnn.2
    iframe Hh
    isplitr
    · imodintro
      simp only [memberVocab, hkvAnsOf] at hrq ⊢
      rw [← hrq]
      iexact HH
    · imodintro
      simp only [memberVocab, hkvAnsOf] at hA ⊢
      iunfold peerSeen
      iexists A
      iframe HA
      ipureintro; exact hA
  · imodintro
    iunfold peerAnsOk
    iexists p
    iframe Hl
    ileft
    isplitr
    · ipureintro; exact hnil.1
    imodintro
    simp only [memberVocab]
    iexact Herr

/-- The entries of `getPeerHashKVs`' result, made read-only. -/
theorem peerAnsOk_of_entries (U : w64 → Option (List GoString)) (me rev : w64) (γ : ServerRaftNames)
    (γk : KVNames) (γr : ReadNames) (T : IProp GF) (ls : List Loc) (hrev : 0 < sint.Z rev) :
    ([∗list] l ∈ ls, hkvPeerEntry U me (fun _ => hkvMemberAns γ γk) rev l) ⊢
      |==> [∗list] l ∈ ls, peerAnsOk (memberVocab γ γk γr T) rev l := by
  induction ls with
  | nil =>
    iintro -
    imodintro
    iapply BigSepL.bigSepL_nil.2; iempintro
  | cons l ls ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hl, Hls⟩
    imod peerAnsOk_of_entry U me rev γ γk γr T l hrev $$ Hl with #Hl
    imod ih $$ Hls with Hls
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe Hl Hls

/-- `adapterPeer.law` from `hasherAdapter.PeerHashByRev`'s spec. -/
theorem adapterPeer.law_of
    (hPH : hasherAdapter.PeerHashByRev.spec (GF := GF) (hG := hG)) :
    adapterPeer.law (GF := GF) := by
  intro s cl lg U cid me et tm rt h γ γk γr Th Tr
  iintro #Hpkg #Hcc #Hcl #HU #Hcid #Hme #Hlg #Hzl #Hrt #HrtOk #Het #Htm #Hpeers
  iunfold hasherPeerOk
  iexists hasherAdapter.ty, #(hasherAdapter.mk s h)
  isplitr
  · ipureintro; rfl
  iintro !> %rev %hrev %Φ !> HT HΦ
  simp only [memberVocab]
  icases HT with ⟨Hlr, HTh, HTr⟩
  iapply wp_fupd
  wp_apply (hPH (hasherAdapter.mk s h) cl lg U cid me et tm rt (fun _ => hkvMemberAns γ γk) rev)
    $$ [Hlr] as %sl ⟨Hlr, %ls, Hsl, Hents⟩
  · iframe #; iframe Hlr
  imod peerAnsOk_of_entries U me rev γ γk γr iprop(srvLgReader s ∗ Th ∗ Tr) ls hrev $$ Hents with Hents
  imodintro
  iapply HΦ
  iframe Hlr HTh HTr
  iexists ls
  iframe

/-- The reports' witnesses, for a member of the history: a committed prefix of the member's log per report,
bounding it in the member's KV model. -/
theorem peerSeen_choose (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (obs : List (w64 × w64)) :
    ([∗list] o ∈ obs, □ peerSeen (GF := GF) γ γk o.1 o.2) ⊢
      ∃ L : List (List EntryModel × (w64 × w64)), ⌜L.map Prod.snd = obs⌝ ∗
        ([∗list] t ∈ L, srvRLogLb γr.raft t.1) ∗
        ⌜∀ t ∈ L, sint.Z t.2.1 < (kvModel γr.kv t.1).length ∧ sint.Z t.2.2 ≤ crevOf γr.kv t.1⌝ := by
  obtain ⟨hg, hc0, hch, hlog⟩ := hm
  induction obs with
  | nil =>
    iintro -
    iexists []
    isplitr
    · ipureintro; rfl
    isplitl
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · ipureintro; intro t ht; simp at ht
  | cons o obs ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Ho, Hs⟩
    icases ih $$ Hs with ⟨%L, %hL, HL, %hb⟩
    iunfold peerSeen at Ho
    icases Ho with ⟨%A, #HA, %hA⟩
    iexists ((A, o) :: L)
    isplitr
    · ipureintro; simp [hL]
    isplitl
    · iapply BigSepL.bigSepL_cons.2
      iframe HL
      rw [← hg]
      iExactEq HA; rfl
    · ipureintro
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · rw [kvModel_congr γk γr.kv hc0 hch hlog]
        unfold crevOf
        rw [hc0, hch]
        exact hA
      · exact hb t ht

/-- The committed prefixes' last indices fit a word. -/
theorem srvRLogLb_fits (γ : ServerRaftNames) (Ps : List (List EntryModel)) :
    ([∗list] P ∈ Ps, srvRLogLb (GF := GF) γ P) ⊢ ⌜∀ P ∈ Ps, uint.Z γ.ai0 + P.length < 2 ^ 64⌝ := by
  induction Ps with
  | nil => iintro -; ipureintro; intro P hP; simp at hP
  | cons P Ps ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨HP, Hs⟩
    ihave %h1 := srvRLogLb_idx γ P $$ HP
    ihave %h2 := ih $$ Hs
    ipureintro
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact srvIdxOkW_fits _ _ h1
    · exact h2 Q hQ

/-- The applied prefixes give the floors. -/
theorem localFloor_of_applied (γr : ReadNames) (L : List (List EntryModel × (w64 × w64)))
    (hb : ∀ t ∈ L, sint.Z t.2.1 < (kvModel γr.kv t.1).length ∧ sint.Z t.2.2 ≤ crevOf γr.kv t.1) :
    ([∗list] P ∈ L.map Prod.fst, appliedPrefixLb (GF := GF) γr P) ⊢
      [∗list] o ∈ L.map Prod.snd, □ localFloor γr o.1 o.2 := by
  induction L with
  | nil => iintro -; simp only [List.map_nil]; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons t L ih =>
    simp only [List.map_cons]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#HP, Hs⟩
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · imodintro
      iunfold localFloor
      iexists t.1
      iframe HP
      ipureintro; exact hb t List.mem_cons_self
    · iapply (ih (fun u hu => hb u (List.mem_cons_of_mem _ hu))) $$ Hs

/-- `adapterRead.law` from `EtcdServer.LinearizableReadNotify`'s spec. -/
theorem adapterRead.law_of
    (hLRN : EtcdServer.LinearizableReadNotify.spec (GF := GF) (hG := hG)) :
    adapterRead.law (GF := GF) := by
  intro s r h γ γk γr Tl Th hm
  iintro #Hpkg #Hr #Hrn
  iunfold hasherReadOk
  iexists hasherAdapter.ty, #(hasherAdapter.mk s h)
  isplitr
  · ipureintro; rfl
  iintro !> %ctx %cd %obs %Φ !> ⟨HT, #Hctx, #Hobs⟩ HΦ
  simp only [memberVocab]
  icases HT with ⟨HTl, HTh, Hrd⟩
  icases peerSeen_choose γ γk γr hm obs $$ Hobs with ⟨%L, %hL, #HL, %hb⟩
  ihave #HPs : [∗list] P ∈ L.map Prod.fst, srvRLogLb γr.raft P $$ []
  · rw [BigSepL.bigSepL_map]; iexact HL
  ihave %hsm := srvRLogLb_fits γr.raft (L.map Prod.fst) $$ HPs
  imod appliedPrefixLb_of_reads γr (L.map Prod.fst) hsm $$ HPs with ⟨%i, #Hc, Hrdp⟩
  imod saved_pred_alloc (fun (_ : List EntryModel) => (iprop(True) : IProp GF)) DFrac.discard
    DFrac.valid_discard with ⟨%g, #Hg⟩
  rw [method_unfold (t := hasherAdapter.ty) (m := go!"LinearizableReadNotify")]
  wp_auto
  wp_apply hLRN s r γr ctx cd i g (fun _ => iprop(True)) $$ [Hrd] as %err ⟨Hrd, -, -, Hok⟩
  · iframe #; iframe Hrd
    isplitl
    · unfold mvcc.txnCtx; iright; iexact Hctx
    · unfold kvDep; iright; ipureintro; rfl
  iapply HΦ
  iframe HTl HTh Hrd
  iintro %herr
  icases Hok $$ %herr with ⟨#Hri, -⟩
  ihave Hap := Hrdp $$ Hri
  rw [← hL]
  iapply localFloor_of_applied γr L hb $$ Hap

/-- `adapterHash.law` from `EtcdServer.MemberID`'s and `hasherAdapter.ReqTimeout`'s specs; the storage's
clauses are framed with the thread's other resources, and the agreement law is `maintHashAgree_holds`. -/
theorem adapterHash.law_of
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hRT : hasherAdapter.ReqTimeout.spec (GF := GF) (hG := hG)) :
    adapterHash.law (GF := GF) := by
  intro s h γ γk γr me et tm Th Tl Tr
  iintro #Hpkg #Hme #Het #Htm #Hst
  iunfold storageHashOk at Hst
  icases Hst with ⟨%ty, %v, %hh, #HB, #HHs⟩
  subst hh
  iunfold hasherHashOk
  isplitr
  · simp only [memberVocab]
    iunfold hashAgree
    ihave #Hag := maintHashAgree_holds (GF := GF) γ γk
    iunfold etcd_dist.maintHashAgree at Hag
    iexact Hag
  iexists hasherAdapter.ty, #(hasherAdapter.mk s (interface.mkOk ty v))
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ HΦ
    rw [method_unfold (t := hasherAdapter.ty) (m := go!"MemberID")]
    wp_auto
    wp_apply hMID s me $$ []
    · iframe #
    iapply HΦ
  isplitr
  · iintro !> %Φ HΦ
    wp_apply hRT (hasherAdapter.mk s (interface.mkOk ty v)) et tm $$ [] as %d -
    · iframe #
    iapply HΦ
  isplitr
  · iintro !> %obs %Φ !> ⟨HT, #Hfl⟩ HΦ
    simp only [memberVocab]
    icases HT with ⟨HTl, HTh, HTr⟩
    rw [method_unfold (t := hasherAdapter.ty) (m := go!"HashByRev")]
    wp_auto
    ihave #HB0 := HB $$ %obs
    wp_apply HB0 $$ [HTh] as %kh %cur %err ⟨HTh, Hrest⟩
    · iframe HTh Hfl
    iapply HΦ
    iframe HTl HTh HTr Hrest
  · iintro !> %Φ !> HT HΦ
    simp only [memberVocab]
    icases HT with ⟨HTl, HTh, HTr⟩
    rw [method_unfold (t := hasherAdapter.ty) (m := go!"Hashes")]
    wp_auto
    wp_apply HHs $$ [HTh] as %sl ⟨HTh, Hrest⟩
    · iframe HTh
    iapply HΦ
    iframe HTl HTh HTr Hrest

end Perennial.EtcdGrove.CorruptionCheck

end
