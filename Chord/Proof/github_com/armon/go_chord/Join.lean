/- Lean-first (no Rocq counterpart).

The proof of `Join.spec` (`Chord/Spec/github_com/armon/go_chord/Join.lean`), over its callees'
specs: `hashBits` as in `Create`; the existing ring's vnodes (`TCPTransport.ListVnodes`); the ring
(`Ring.init`); then, per vnode, the nearest remote vnode (`nearestVnodeToKey`), its successors
(`TCPTransport.FindSuccessors`), inserted under the vnode's lock into its successors, all nil before
(its flag `started` is false: the creator's half), one at a time (`insertSuccessor`, which keeps the
list an ordered set, `succList`); if that left it no successor (the answer named only the vnode
itself), the existing host's vnodes are inserted the same way (`issues/go-chord-rejoin-no-successor`);
after which the flag is set; last, a stabilization round per vnode (`localVnode.stabilize`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.Join
public import Chord.Spec.github_com.armon.go_chord.Ring__init
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__ListVnodes
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__FindSuccessors
public import Chord.Spec.github_com.armon.go_chord.nearestVnodeToKey
public import Chord.Spec.github_com.armon.go_chord.localVnode__stabilize
public import Chord.Spec.crypto.sha1.New
public import Chord.Spec.crypto.sha1.digest__Size
public import Perennial.Spec.fmt.Errorf
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Chord.Proof.github_com.armon.go_chord.Defs
public import Chord.Spec.github_com.armon.go_chord.localVnode__insertSuccessor
public import Chord.Proof.github_com.armon.go_chord.SuccList
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : Net.NetProtoGS]

theorem Join.wp_proof
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_New : crypto.sha1.New.spec (GF := GF) (hG := hG))
    (wp_Size : crypto.sha1.digest.Size.spec (GF := GF) (hG := hG))
    (wp_ListVnodes : TCPTransport.ListVnodes.spec (GF := GF) (hG := hG))
    (wp_FindSuccessors : TCPTransport.FindSuccessors.spec (GF := GF) (hG := hG))
    (wp_nearestVnodeToKey : nearestVnodeToKey.spec (GF := GF) (hG := hG))
    (wp_init : Ring.init.spec (GF := GF) (hG := hG))
    (wp_stabilize : localVnode.stabilize.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_insertSuccessor : localVnode.insertSuccessor.spec (GF := GF) (hG := hG)) :
    Join.spec (GF := GF) (hG := hG) := by
  intro ok c cv t existing Hoff Hcfg Hown Hb
  wp_start as ⟨Hc, #Htcp, Htok, #Hex⟩
  obtain ⟨Hnv, Hns, Hhf, Hdel⟩ := Hcfg
  ihave #Hout : isTCPOut ok t $$ [Htcp]
  · unfold isTCP; icases Htcp with ⟨#H, -⟩; iexact H
  ihave #Hin : isTCPIn ok t $$ [Htcp]
  · unfold isTCP; icases Htcp with ⟨-, #H⟩; iexact H
  wp_auto
  rw [Hhf]
  wp_apply wp_New as %d ⟨%v, Hd, %Hv⟩
  wp_apply wp_Size
  wp_apply (wp_ListVnodes ok t existing) as %hs %err ⟨#Herr, Hres⟩
  · iframe Hout Hex
  icases Hres with (%Hne | ⟨%Heq, %hps, Hhps, #Hhpsv⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok e =>
      wp_auto
      iapply HΦ
      iframe Htok
      ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  ihave %Hhl := ownSlice_len _ _ _ $$ Hhps
  wp_if_destruct
  · wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e -
    · iframe
      isplitl
      · iapply ownSlice_nil
      · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
    iapply HΦ
    iframe Htok
    ileft; ipureintro; intro h; cases h
  wp_if_destruct
  · wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e -
    · iframe
      isplitl
      · iapply ownSlice_nil
      · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
    iapply HΦ
    iframe Htok
    ileft; ipureintro; intro h; cases h
  wp_apply (wp_init ok _ c { cv with hashBits' := W64 20 * W64 8 } t Hoff
      ⟨Hnv, Hns, Hhf, Hdel⟩ (by word) Hown Hb) $$ [Hc «$r0»] as
    ⟨%lt, %vsl, %lvs, %γs, #Hsh, #Hc', Hvn, Hvs, %Hlen, #Hlvs, Hγs⟩
  · iframe; iexact Htcp
  ipersist Hvn
  ipersist Hvs
  ihave %Hγl := BigSepL2.bigSepL2_length $$ Hγs
  ihave %Hsl := ownSlice_len _ _ _ $$ Hvs
  iStructNamed Hc'
  ihave HI : (∃ (i : w64) (v : Loc), "i" ∷ i_ptr ↦ i ∗ "vn" ∷ vn_ptr ↦ v ∗
      "Hγs" ∷ ([∗list] lv; γ ∈ lvs.drop (sint.nat i); γs.drop (sint.nat i),
          vnLocalG ok «$r0_ptr» lv γ ∗ dghostVar γ (DFrac.own (1 : Qp).half) false) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z vsl.len⌝ : IProp GF) $$ [i vn Hγs]
  · iexists W64 0, _
    iframe
    ipureintro; word
  wp_for HI
  wp_if_destruct
  · simp only [Hi.1, Hif, and_self, ↓reduceIte]
    list_elem lvs (sint.nat i) as lv
    have hγi : sint.nat i < γs.length := by word
    obtain ⟨γ, Hγ_lookup⟩ : ∃ γ, γs[sint.nat i]? = some γ :=
      ⟨γs[sint.nat i], List.getElem?_eq_getElem hγi⟩
    wp_apply wp_load_slice_index vsl (sint.Z i) lvs _ lv Hi.1 $$ [] with -
    · iframe Hvs; ipureintro; exact Hlv_lookup
    have hd1 : lvs.drop (sint.nat i) = lv :: lvs.drop (sint.nat i + 1) := by
      rw [List.drop_eq_getElem_cons (by word)]
      congr 1
      exact (List.getElem?_eq_some_iff.mp Hlv_lookup).2
    have hd2 : γs.drop (sint.nat i) = γ :: γs.drop (sint.nat i + 1) := by
      rw [List.drop_eq_getElem_cons hγi]
      congr 1
      exact (List.getElem?_eq_some_iff.mp Hγ_lookup).2
    rw [hd1, hd2] at *
    ihave ⟨⟨#Hlv, Hg⟩, Hγs⟩ := BigSepL2.bigSepL2_cons.1 $$ Hγs
    iunfold vnLocalG at Hlv
    icases Hlv with ⟨#Hvp, #Hring, #Hmu⟩
    iunfold vnodePtr at Hvp
    icases Hvp with ⟨%vv, %vid, %Hvnn, #Hvv, #Hvid, %Hvok⟩
    iStructNamed Hvv
    have hpsne : hps ≠ [] := by
      intro h; subst h; simp at Hhl; word
    wp_apply (IntoValTyped.wp_load (t := go.SliceType go.byte) _ DFrac.discard vv.Id') $$ [Id] as -
    · iexact Id
    wp_apply (wp_nearestVnodeToKey ok hs hps _ vv.Id' vid _) $$ [Hhps] as %np ⟨%Hnp, Hhps, -⟩
    · iframe Hhps Hhpsv Hvid
      ipureintro; exact hpsne
    ihave #Hnpv := BigSepL.bigSepL_mem Hnp $$ Hhpsv
    rw [Hns]
    wp_apply (wp_FindSuccessors ok t np (W64 8) vv.Id' vid _) as %ss %err ⟨-, #Herr2, Hres2⟩
    · iframe Hout Hnpv Hvid
    icases Hres2 with (%Hne2 | ⟨%Heq2, %news, Hnews, %Hnewsl, #Hnewsv, -⟩)
    · cases err with
      | nil => exact absurd rfl Hne2
      | ok e =>
        wp_auto
        wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok e]
        isplitr
        · ipureintro; rfl
        iintro %esl ⟨Hesl, -⟩
        wp_apply (wp_Errorf _ _ [GoInterface.ok e] (DFrac.own 1)) $$ [Hesl] as %e' -
        · iframe Hesl
          iapply (errOk_argsOk_s _ (by decide) _) $$ Herr2
        wp_for_post
        iapply HΦ
        iframe Htok
        ileft; ipureintro; intro h; cases h
    subst Heq2
    wp_auto
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnews
    ihave %Hnn := vnodePtrs_nonnull ok news $$ Hnewsv
    wp_if_destruct
    · wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e -
      · iframe
        isplitl
        · iapply ownSlice_nil
        · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
      wp_for_post
      iapply HΦ
      iframe Htok
      ileft; ipureintro; intro h; cases h
    wp_if_destruct
    · wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e -
      · iframe
        isplitl
        · iapply ownSlice_nil
        · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
      wp_for_post
      iapply HΦ
      iframe Htok
      ileft; ipureintro; intro h; cases h
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply (wp_Lock _ _ _) $$ [$Hmu] as ⟨Hlocked, Hinv⟩
    iunfold vnLockInv at Hinv
    icases Hinv with ⟨%succS, %fingS, %olds, %fings, %lastf, %pred, %stab, %tmr, %started,
      Hsf, Hss, Hff, Hfs, Hlf, Hpred, Hstab, Htmr, Hγ, %Hp, Hsopt, Hfopt, Hpopt⟩
    ihave %Hst := dghostVar_agree γ _ _ _ _ $$ Hγ Hg
    subst Hst
    obtain ⟨Hol, Hfl, Hlf0, Hlf1, -, Hold⟩ := Hp
    have Holdn := eq_replicate_null Hol (Hold rfl)
    subst Holdn
    try wp_auto
    ihave HJ : (∃ (j : w64) (x : Loc) (cur : List Loc), "i" ∷ i_ptr ↦ j ∗ "s" ∷ s_ptr ↦ x ∗
        "Hsf" ∷ lv.[localVnode, go!"successors"] ↦ succS ∗ "Hss" ∷ succS ↦* cur ∗
        "#Hsuc" ∷ succList ok lv cur ∗
        "%Hj" ∷ ⌜cur.length = 8 ∧ 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z ss.len⌝ : IProp GF) $$ [i s Hsf Hss Hsopt]
    · iexists W64 0, _, List.replicate 8 null
      iframe i s Hsf Hss Hsopt
      ipureintro; refine ⟨by simp, ?_⟩; word
    wp_for HJ
    obtain ⟨Hcl, Hj⟩ := Hj
    by_cases Hlt : sint.Z j < sint.Z ss.len
    · simp only [decide_eq_true Hlt, ↓reduceIte]
      try wp_auto
      simp only [Hj.1, Hlt, _root_.and_self, ↓reduceIte]
      list_elem news (sint.nat j) as x
      wp_apply wp_load_slice_index ss (sint.Z j) news _ x Hj.1 $$ [Hnews] with Hnews
      · iframe Hnews; ipureintro; exact Hx_lookup
      ihave #Hxv := BigSepL.bigSepL_lookup Hx_lookup $$ Hnewsv
      try wp_auto
      wp_apply (wp_insertSuccessor ok lv x succS cur Hcl) $$ [Hsf Hss]
        as ⟨%cur', Hsf, Hss, #Hsuc', %Hl'⟩
      · iframe Hsf Hss Hsuc
        iunfold optVnodePtr; iright; iexact Hxv
      try wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, x, cur'
      iframe i s Hsf Hss Hsuc'
      ipureintro; refine ⟨Hl', ?_⟩; word
    · simp only [decide_eq_false Hlt, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      obtain ⟨c0, Hc0⟩ : ∃ c0, cur[0]? = some c0 := by
        cases cur with
        | nil => simp at Hcl
        | cons a l => exact ⟨a, rfl⟩
      ihave %Hssl := ownSlice_len $$ Hss
      have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z succS.len := by
        have := Hssl.1; constructor <;> word
      rw [ite_eq_left h0]
      wp_apply (wp_load_slice_index succS (sint.Z (W64 0)) cur (DFrac.own 1) c0 h0.1) $$ [Hss] as Hss
      · iframe Hss; ipureintro; simpa using Hc0
      wp_if_destruct
      · -- the answer named no vnode but this one: the existing host's vnodes
        try wp_auto
        ihave HJ2 : (∃ (j : w64) (x : Loc) (cur2 : List Loc), "i" ∷ i_ptr ↦ j ∗ "h" ∷ h_ptr ↦ x ∗
            "Hsf" ∷ lv.[localVnode, go!"successors"] ↦ succS ∗ "Hss" ∷ succS ↦* cur2 ∗
            "#Hsuc" ∷ succList ok lv cur2 ∗
            "%Hj2" ∷ ⌜cur2.length = 8 ∧ 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z hs.len⌝ : IProp GF) $$ [i h Hsf Hss Hsuc]
        · iexists W64 0, _, cur
          iframe i h Hsf Hss Hsuc
          ipureintro; refine ⟨Hcl, ?_⟩; word
        wp_for HJ2
        obtain ⟨Hcl2, Hj2⟩ := Hj2
        by_cases Hlt2 : sint.Z j < sint.Z hs.len
        · simp only [decide_eq_true Hlt2, ↓reduceIte]
          try wp_auto
          simp only [Hj2.1, Hlt2, _root_.and_self, ↓reduceIte]
          list_elem hps (sint.nat j) as x
          wp_apply wp_load_slice_index hs (sint.Z j) hps _ x Hj2.1 $$ [Hhps] with Hhps
          · iframe Hhps; ipureintro; exact Hx_lookup
          ihave #Hxv := BigSepL.bigSepL_lookup Hx_lookup $$ Hhpsv
          try wp_auto
          wp_apply (wp_insertSuccessor ok lv x succS cur2 Hcl2) $$ [Hsf Hss]
            as ⟨%cur', Hsf, Hss, #Hsuc', %Hl'⟩
          · iframe Hsf Hss Hsuc
            iunfold optVnodePtr; iright; iexact Hxv
          try wp_auto
          wp_for_post
          iframe
          iexists j + W64 1, x, cur'
          iframe i h Hsf Hss Hsuc'
          ipureintro; refine ⟨Hl', ?_⟩; word
        · simp only [decide_eq_false Hlt2, Bool.false_eq_true, ↓reduceIte]
          try wp_auto
          imod dghostVar_update_halves true γ false false $$ Hγ Hg with ⟨Hγ, -⟩
          imod dghostVar_persist γ _ true $$ Hγ with Hγ
          ihave %Hshape := succList_shape ok lv cur2 $$ Hsuc
          wp_apply (wp_Unlock _ _ _) $$ [Hlocked Hsf Hss Hff Hfs Hlf Hpred Hstab Htmr Hγ Hfopt Hpopt]
          · iframe Hmu Hlocked
            inext
            iunfold vnLockInv
            iexists succS, fingS, cur2, fings, lastf, pred, stab, tmr, true
            iframe
            isplitr
            · ipureintro
              exact ⟨Hcl2, Hfl, Hlf0, Hlf1, Hshape, fun h => by cases h⟩
            iexact Hsuc
          wp_for_post
          iframe
          iexists i + W64 1, lv
          rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]
          iframe
          ipureintro; word
      · try wp_auto
        imod dghostVar_update_halves true γ false false $$ Hγ Hg with ⟨Hγ, -⟩
        imod dghostVar_persist γ _ true $$ Hγ with Hγ
        ihave %Hshape := succList_shape ok lv cur $$ Hsuc
        wp_apply (wp_Unlock _ _ _) $$ [Hlocked Hsf Hss Hff Hfs Hlf Hpred Hstab Htmr Hγ Hfopt Hpopt]
        · iframe Hmu Hlocked
          inext
          iunfold vnLockInv
          iexists succS, fingS, cur, fings, lastf, pred, stab, tmr, true
          iframe
          isplitr
          · ipureintro
            exact ⟨Hcl, Hfl, Hlf0, Hlf1, Hshape, fun h => by cases h⟩
          iexact Hsuc
        wp_for_post
        iframe
        iexists i + W64 1, lv
        rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]
        iframe
        ipureintro; word
  · ihave #Hsh' : isRingSharedAt ok «$r0_ptr» lt t $$ []
    · iexact Hsh
    iunfold isRingSharedAt at Hsh'
    icases Hsh' with ⟨%cfg, %cv0, #Hcfg, #Hcv0, %Hcok, #Htr, #Hrmu, #Hlt⟩
    obtain ⟨⟨-, -, -, Hdel0⟩, -⟩ := Hcok
    iStructNamed Hcv0
    wp_auto
    rw [Hdel0]
    wp_auto
    ihave HK : (∃ (k : w64) (v : Loc), "i" ∷ i_ptr ↦ k ∗ "vn" ∷ vn_ptr ↦ v ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z vsl.len⌝ : IProp GF) $$ [i vn]
    · iexists W64 0, _
      iframe
      ipureintro; word
    wp_for HK
    by_cases Hklt : sint.Z k < sint.Z vsl.len
    · simp only [decide_eq_true Hklt, ↓reduceIte]
      try wp_auto
      simp only [Hk.1, Hklt, _root_.and_self, ↓reduceIte]
      list_elem lvs (sint.nat k) as lv
      wp_apply wp_load_slice_index vsl (sint.Z k) lvs _ lv Hk.1 $$ [] with -
      · iframe Hvs; ipureintro; exact Hlv_lookup
      ihave #Hlvl := BigSepL.bigSepL_lookup Hlv_lookup $$ Hlvs
      wp_apply (wp_stabilize ok lv) $$ [Htok] as Htok
      · iframe Htok
        unfold isVnodeCore isRingShared
        iexists «$r0_ptr»
        iframe Hlvl
        iexists lt, t
        iexact Hsh
      wp_for_post
      iframe
      iexists k + W64 1, lv
      iframe
      ipureintro; word
    · simp only [decide_eq_false Hklt, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      iapply HΦ
      iframe Htok
      iright
      isplitr
      · ipureintro; rfl
      unfold isRing
      iexists lt, t, vsl, lvs
      iframe Hsh Hin Hvn Hvs Hlvs
      ipureintro; exact Hlen

end proof

end github_com.armon.go_chord

end Perennial
