/- Lean-first (no Rocq counterpart).

The proof of `Join.spec` (`Chord/Spec/github_com/armon/go_chord/Join.lean`), over its callees'
specs: `hashBits` as in `Create`; the existing ring's vnodes (`TCPTransport.ListVnodes`); the ring
(`Ring.init`); then, per vnode, the nearest remote vnode (`nearestVnodeToKey`), its successors
(`TCPTransport.FindSuccessors`), copied under the vnode's lock into its successors, all nil before
(its flag `started` is false: the creator's half), one index at a time (`succFill`), after which
the flag is set; last, a stabilization round per vnode (`localVnode.stabilize`).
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
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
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
    icases Hres2 with (%Hne2 | ⟨%Heq2, %news, Hnews, %Hnewsl, #Hnewsv⟩)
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
    wp_apply (wp_Lock _ _ _) $$ [] as ⟨Hlocked, Hinv⟩
    · iexact Hmu
    iunfold vnLockInv at Hinv
    icases Hinv with ⟨%succS, %fingS, %olds, %fings, %lastf, %pred, %stab, %tmr, %started,
      Hsf, Hss, Hff, Hfs, Hlf, Hpred, Hstab, Htmr, Hγ, %Hp, Hsopt, Hfopt, Hpopt⟩
    ihave %Hst := dghostVar_agree γ _ _ _ _ $$ Hγ Hg
    subst Hst
    obtain ⟨Hol, Hfl, Hlf0, Hlf1, -, Hold⟩ := Hp
    have Holdn := eq_replicate_null Hol (Hold rfl)
    subst Holdn
    wp_auto
    ihave HJ : (∃ (j k : w64) (x : Loc), "i" ∷ i_ptr ↦ j ∗ "idx" ∷ idx_ptr ↦ k ∗ "s" ∷ s_ptr ↦ x ∗
        "Hss" ∷ succS ↦* succFill news (sint.nat j) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z ss.len⌝ : IProp GF) $$ [i idx s Hss]
    · iexists W64 0, _, _
      rw [show sint.nat (W64 0) = 0 from rfl, succFill_zero]
      iframe
      ipureintro; word
    wp_for HJ
    wp_if_destruct
    · simp only [Hj.1, Hif, and_self, ↓reduceIte]
      list_elem news (sint.nat j) as x
      wp_apply wp_load_slice_index ss (sint.Z j) news _ x Hj.1 $$ [Hnews] with Hnews
      · iframe Hnews; ipureintro; exact Hx_lookup
      ihave %Hssl := ownSlice_len _ _ _ $$ Hss
      rw [succFill_length (by word)] at Hssl
      wp_if_destruct
      · have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z succS.len := ⟨Hj.1, by word⟩
        simp only [hb, and_self, ↓reduceIte]
        wp_apply wp_store_slice_index succS (sint.Z j) (succFill news (sint.nat j)) x $$ [Hss] as Hss
        · iframe Hss; ipureintro; constructor; word; rw [succFill_length (by word)]; word
        have hset := succFill_set (j := sint.nat j) (by word) (by word) Hx_lookup
        wp_for_post
        iframe
        iexists j + W64 1, j, x
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
        rw [show (sint.Z j).toNat = sint.nat j from rfl, hset]
        iframe
        ipureintro; word
      · wp_for_post
        iframe
        iexists j + W64 1, j, x
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, succFill_ge (by word)]
        iframe
        ipureintro; word
    · have hjn : sint.nat j = news.length := by word
      rw [hjn]
      imod dghostVar_update_halves true γ false false $$ Hγ Hg with ⟨Hγ, -⟩
      imod dghostVar_persist γ _ true $$ Hγ with Hγ
      ihave Hsopt2 := succFill_opt ok news news.length $$ Hnewsv
      wp_apply (wp_Unlock _ _ _) $$ [Hlocked Hsf Hss Hff Hfs Hlf Hpred Hstab Htmr Hγ Hfopt Hpopt Hsopt2]
      · iframe Hmu Hlocked
        inext
        iunfold vnLockInv
        iexists succS, fingS, succFill news news.length, fings, lastf, pred, stab, tmr, true
        iframe
        isplitr
        · ipureintro
          exact ⟨succFill_length (Nat.le_refl _), Hfl, Hlf0, Hlf1, succFill_shape Hnn, fun h => by cases h⟩
        · iexact Hsopt2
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
    wp_if_destruct
    · simp only [Hk.1, Hif, and_self, ↓reduceIte]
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
    · iapply HΦ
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
