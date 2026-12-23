/- Lean-first (no Rocq counterpart). The proof of `walReadFrom`. -/
module

public import Proof.AbstractBullets
public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.walReadFrom
public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.walLastHS
public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.walSaveSnap
public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.phsNext
public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.readEnt
public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.walSnapDisc
public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.dropped
public import WalTester.Proof.github_com.mit_pdos.etcd_grove.examples.etcd.wal.RefLemmas

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -6% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.wal

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.wal.Assumptions]

theorem tNewest_snoc (F : List TOp) (o : TOp) :
    tNewest (F ++ [o]) = if o.snap then
      (match tNewest F with
        | none => some (o.idx, o.term)
        | some b => if uint.nat b.1 ≤ uint.nat o.idx then some (o.idx, o.term) else some b)
      else tNewest F := by
  unfold tNewest
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  split
  · split <;> simp_all
  · rfl

/-- `walReadFrom`'s first loop, after `n` operations of the suffix: the operations kept. -/
abbrev tFromL (h : List TOp) (k n : Nat) : List TOp :=
  tFiltIdx (h.drop k) (tFromKeep (h.drop k) (tLastHS h).commit') n

theorem tFromL_step (h : List TOp) (k n : Nat) (op : TOp) (hop : (h.drop k)[n]? = some op) :
    tFromL h k (n + 1) =
      tFromL h k n ++ (if tFromKeep (h.drop k) (tLastHS h).commit' n op then [op] else []) := by
  unfold tFromL; rw [tFiltIdx_succ, hop]

theorem tFromL_noDrop (h : List TOp) (k : Nat) :
    ∀ o ∈ tFromL h k (h.drop k).length, o.drop = false := by
  intro o ho
  unfold tFromL at ho
  rw [tFiltIdx_from] at ho
  exact tLiveR_noDrop _ _ o ho

theorem walReadFrom.wp_proof (wp_walLastHS : walLastHS.spec (GF := GF) (hG := hG))
    (wp_walSaveSnap : walSaveSnap.spec (GF := GF) (hG := hG))
    (wp_phsNext : phsNext.spec (GF := GF) (hG := hG)) (wp_readEnt : readEnt.spec (GF := GF) (hG := hG))
    (wp_walSnapDisc : walSnapDisc.spec (GF := GF) (hG := hG))
    (wp_dropped : dropped.spec (GF := GF) (hG := hG)) :
    walReadFrom.spec (GF := GF) (hG := hG) := by
  intro s h k hw hk0 hk
  wp_start as #Hr
  ihave Hr2 := Hr
  iunfold opsRep at Hr2
  icases Hr2 with ⟨%es, #Hs, #Hel⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hel_len := opsElems_length $$ Hel
  ihave %Hwf := ownSlice_wf $$ Hs
  have hkl : sint.Z k ≤ sint.Z s.len := by
    have : sint.nat k ≤ sint.nat s.len := by omega
    word
  have hb0 : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap := ⟨hk0, hkl, Hwf.2⟩
  wp_auto
  simp only [hb0, _root_.and_self, ↓reduceIte]
  wp_auto
  wp_apply wp_walLastHS
  · iexact Hr
  iintro -
  wp_auto
  wp_apply +noauto (wp_slice_make2 (V := TEnt) (W64 0)) as %e0 ⟨He0, -⟩
  · ipureintro; word
  simp only [show sint.nat (W64 0) = 0 from rfl, List.replicate_zero]
  ipersist He0
  wp_auto
  have hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.cap :=
    ⟨by word, hk0, by omega⟩
  simp only [hb1, _root_.and_self, ↓reduceIte]
  ihave Hpre := opsRep_slice s h (W64 0) k ⟨by word, hk0, hkl⟩ $$ Hr
  wp_apply wp_walLastHS
  · iexact Hpre
  iintro -
  have hpre : subslice (sint.nat (W64 0)) (sint.nat k) h = h.take (sint.nat k) := by
    rw [show sint.nat (W64 0) = 0 from rfl]; simp [subslice]
  rw [hpre]
  wp_auto
  -- the suffix `s[k:]`
  ihave Hsuf := opsRep_slice s h k s.len ⟨hk0, hkl, by omega⟩ $$ Hr
  have hD : subslice (sint.nat k) (sint.nat s.len) h = h.drop (sint.nat k) := by
    simp only [subslice]; rw [show sint.nat s.len = h.length by omega, List.take_length]
  rw [hD]
  iunfold opsRep at Hsuf
  icases Hsuf with ⟨%dvs, #Hd, #Hde⟩
  ihave %Hdlen := ownSlice_len $$ Hd
  ihave %Hde_len := opsElems_length $$ Hde
  have hsl : (slice.slice s walOp k s.len).len = s.len - k := rfl
  have hdl : dvs.length = sint.nat (s.len - k) := by rw [← hsl]; exact Hdlen.1
  wp_apply +noauto (wp_slice_make3 (V := walOp) (W64 0) (s.len - k) (by constructor <;> word))
    as %f0 ⟨Hf0, Hf0cap, -⟩
  simp only [show sint.nat (W64 0) = 0 from rfl, List.replicate_zero]
  ipersist Hf0
  wp_auto
  ihave HI : (∃ (i : w64) (fs : GoSlice) (fvs : List walOp),
      "i" ∷ i_ptr ↦ i ∗ "f" ∷ f_ptr ↦ fs ∗ "s" ∷ s_ptr ↦ slice.slice s walOp k s.len ∗
      "Hf" ∷ fs ↦*□ fvs ∗ "Hfcap" ∷ ownSliceCap walOp fs (DFrac.own 1) ∗
      "Hfe" ∷ opsElems fvs (tFromL h (sint.nat k) (sint.nat i)) ∗
      "found" ∷ found_ptr ↦ (tNewest (tFromL h (sint.nat k) (sint.nat i))).isSome ∗
      "base" ∷ base_ptr ↦ contents.mk (tLastHS (h.take (sint.nat k)))
        ((tNewest (tFromL h (sint.nat k) (sint.nat i))).getD
          (W64 0, W64 0)).1
        ((tNewest (tFromL h (sint.nat k) (sint.nat i))).getD
          (W64 0, W64 0)).2 e0 ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z (s.len - k)⌝ : IProp GF) $$ [i f s Hf0cap found base]
  · iexists W64 0, f0, []
    simp only [show sint.nat (W64 0) = 0 from rfl]
    rw [show tFromL h (sint.nat k) 0 = [] from rfl]
    iframe
    isplitl []
    · iexact Hf0
    isplitl []
    · iapply opsElems_nil
    ipureintro; constructor <;> word
  wp_for HI
  icases Hf with #Hf
  icases Hfe with #Hfe
  cleanup_bool_decide
  wp_if_destruct
  · have hil : sint.nat i < dvs.length := by
      have : sint.nat i < sint.nat (s.len - k) := by word
      omega
    obtain ⟨v, Hv⟩ : ∃ v, dvs[sint.nat i]? = some v := ⟨_, List.getElem?_eq_getElem hil⟩
    have hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z (s.len - k) := ⟨Hi.1, Hif⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    icases ownSlice_elem_acc (sint.Z i) v (slice.slice s walOp k s.len) DFrac.discard dvs Hi.1
      (by simpa [sint.nat] using Hv) $$ Hd with ⟨Hv, -⟩
    icases opsElems_lookup dvs (h.drop (sint.nat k)) (sint.nat i) v Hv $$ Hde with ⟨%op, #Hop⟩
    icases Hop with ⟨%Hop, #Hopr⟩
    ihave Hopr2 := Hopr
    iunfold opRep at Hopr2
    icases Hopr2 with ⟨%Hf, -⟩
    obtain ⟨hsn, hdr, hhs, hix, htm⟩ := Hf
    iStructNamed Hv
    have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    have hstep := tFromL_step h (sint.nat k) (sint.nat i) op Hop
    wp_auto
    rw [hsn]
    have hki : sint.nat (k + i) = sint.nat k + sint.nat i := by
      have : sint.nat i < sint.nat (s.len - k) := by word
      word
    have hkil : sint.nat (k + i) < h.length := by
      have : sint.nat i < sint.nat (s.len - k) := by word
      have : sint.nat (s.len - k) = sint.nat s.len - sint.nat k := by word
      omega
    have hki0 : 0 ≤ sint.Z (k + i) := by
      have : sint.nat i < sint.nat (s.len - k) := by word
      word
    cases hos : op.snap
    · -- not a snapshot record: kept unless a drop record
      wp_auto
      repeat (simp only [hb, _root_.and_self, ↓reduceIte]; try wp_auto)
      rw [hdr]
      cases hod : op.drop
      · have hk : tFromKeep (h.drop (sint.nat k)) (tLastHS h).commit' (sint.nat i) op = true := by
          simp [tFromKeep, tReadSkip, hos, hod]
        have hnew : tNewest ((tFromL h (sint.nat k) (sint.nat i)) ++ [op]) = tNewest (tFromL h (sint.nat k) (sint.nat i)) := by
          rw [tNewest_snoc, hos]; rfl
        wp_auto
        repeat (simp only [hb, _root_.and_self, ↓reduceIte]; try wp_auto)
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %osl ⟨Hosl, -⟩
        wp_auto
        wp_apply wp_slice_append_persistent (sl := fs) (vs := fvs) $$ [$Hfcap $Hosl] as %fs' ⟨Hf', Hfcap, -⟩
        · iexact Hf
        wp_for_post
        iframe
        iexists i + W64 1, fs', fvs ++ [v]
        rw [hi1, hstep]
        simp only [hk, ↓reduceIte, hnew]
        iframe
        isplitl []
        · iapply opsElems_snoc
          isplitl []
          · iexact Hfe
          · iexact Hopr
        ipureintro; constructor <;> word
      · have hk : tFromKeep (h.drop (sint.nat k)) (tLastHS h).commit' (sint.nat i) op = false := by
          simp [tFromKeep, tReadSkip, hos, hod]
        wp_auto
        simp only [hk, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hstep
        wp_for_post
        iframe
        iexists i + W64 1, fs, fvs
        rw [hi1, hstep]
        iframe
        isplitl []
        · iexact Hf
        isplitl []
        · iexact Hfe
        ipureintro; constructor <;> word
    · wp_auto
      simp only [hb, _root_.and_self, ↓reduceIte]
      wp_auto
      rw [hix]
      wp_if_destruct
      · have hlt := uint_nat_lt_of_Z _ _ Hif
        have hk : tFromKeep (h.drop (sint.nat k)) (tLastHS h).commit' (sint.nat i) op = false := by
          simp [tFromKeep, tReadSkip, hos, hlt]
        simp only [hk, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hstep
        wp_for_post
        iframe
        iexists i + W64 1, fs, fvs
        rw [hi1, hstep]
        iframe
        isplitl []
        · iexact Hf
        isplitl []
        · iexact Hfe
        ipureintro; constructor <;> word
      · have hnlt := uint_nat_nlt_of_Z _ _ Hif
        wp_apply wp_dropped s h (k + i) hki0 hkil $$ [Hr]
        · iexact Hr
        rw [hki, ← tDropped_drop]
        rcases Bool.eq_false_or_eq_true (tDropped (h.drop (sint.nat k)) (sint.nat i)) with hdp | hdp
        · rw [hdp]
          wp_auto
          have hk : tFromKeep (h.drop (sint.nat k)) (tLastHS h).commit' (sint.nat i) op = false := by
            simp [tFromKeep, tReadSkip, hos, hdp]
          simp only [hk, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hstep
          wp_for_post
          iframe
          iexists i + W64 1, fs, fvs
          rw [hi1, hstep]
          iframe
          isplitl []
          · iexact Hf
          isplitl []
          · iexact Hfe
          ipureintro; constructor <;> word
        · rw [hdp]
          wp_auto
          repeat (simp only [hb, _root_.and_self, ↓reduceIte]; try wp_auto)
          rw [hdr]
          cases hod : op.drop
          · have hk : tFromKeep (h.drop (sint.nat k)) (tLastHS h).commit' (sint.nat i) op = true := by
              simp only [tFromKeep, tReadSkip, hos, hod, hdp, Bool.true_and, Bool.or_false, Bool.not_false,
                Bool.and_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
              exact hnlt
            simp only [hk, ↓reduceIte] at hstep
            wp_auto
            cases hN : tNewest (tFromL h (sint.nat k) (sint.nat i)) with
            | none =>
              have hnew : tNewest ((tFromL h (sint.nat k) (sint.nat i)) ++ [op]) = some (op.idx, op.term) := by
                rw [tNewest_snoc, hos, hN]; rfl
              simp only [hN, Option.isSome_none]
              repeat (simp only [hb, _root_.and_self, ↓reduceIte]; try wp_auto)
              rw [htm]
              repeat (simp only [hb, _root_.and_self, ↓reduceIte]; try wp_auto)
              wp_apply wp_slice_literal
              isplitr
              · ipureintro; rfl
              iintro %osl ⟨Hosl, -⟩
              wp_auto
              wp_apply wp_slice_append_persistent (sl := fs) (vs := fvs) $$ [$Hfcap $Hosl] as %fs' ⟨Hf', Hfcap, -⟩
              · iexact Hf
              wp_for_post
              iframe
              iexists i + W64 1, fs', fvs ++ [v]
              rw [hi1, hstep]
              simp only [hk, ↓reduceIte, hnew]
              iframe
              isplitl []
              · iapply opsElems_snoc
                isplitl []
                · iexact Hfe
                · iexact Hopr
              ipureintro; constructor <;> word
            | some b =>
              simp only [hN, Option.isSome_some, Option.getD_some]
              repeat (simp only [hb, _root_.and_self, ↓reduceIte]; try wp_auto)
              wp_if_destruct
              · have hnew : tNewest ((tFromL h (sint.nat k) (sint.nat i)) ++ [op]) = some (op.idx, op.term) := by
                  rw [tNewest_snoc, hos, hN]; simp only [↓reduceIte]; rw [if_pos (by word)]
                rw [htm]
                repeat (simp only [hb, _root_.and_self, ↓reduceIte]; try wp_auto)
                wp_apply wp_slice_literal
                isplitr
                · ipureintro; rfl
                iintro %osl ⟨Hosl, -⟩
                wp_auto
                wp_apply wp_slice_append_persistent (sl := fs) (vs := fvs) $$ [$Hfcap $Hosl] as %fs' ⟨Hf', Hfcap, -⟩
                · iexact Hf
                wp_for_post
                iframe
                iexists i + W64 1, fs', fvs ++ [v]
                rw [hi1, hstep]
                simp only [hk, ↓reduceIte, hnew]
                iframe
                isplitl []
                · iapply opsElems_snoc
                  isplitl []
                  · iexact Hfe
                  · iexact Hopr
                ipureintro; constructor <;> word
              · have hnew : tNewest ((tFromL h (sint.nat k) (sint.nat i)) ++ [op]) = some b := by
                  rw [tNewest_snoc, hos, hN]; simp only [↓reduceIte]; rw [if_neg (by intro h'; apply Hif; word)]
                repeat (simp only [hb, _root_.and_self, ↓reduceIte]; try wp_auto)
                wp_apply wp_slice_literal
                isplitr
                · ipureintro; rfl
                iintro %osl ⟨Hosl, -⟩
                wp_auto
                wp_apply wp_slice_append_persistent (sl := fs) (vs := fvs) $$ [$Hfcap $Hosl] as %fs' ⟨Hf', Hfcap, -⟩
                · iexact Hf
                wp_for_post
                iframe
                iexists i + W64 1, fs', fvs ++ [v]
                rw [hi1, hstep]
                simp only [hk, ↓reduceIte, hnew]
                iframe
                isplitl []
                · iapply opsElems_snoc
                  isplitl []
                  · iexact Hfe
                  · iexact Hopr
                ipureintro; constructor <;> word
          · have hk : tFromKeep (h.drop (sint.nat k)) (tLastHS h).commit' (sint.nat i) op = false := by
              simp [tFromKeep, tReadSkip, hos, hod]
            wp_auto
            simp only [hk, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hstep
            wp_for_post
            iframe
            iexists i + W64 1, fs, fvs
            rw [hi1, hstep]
            iframe
            isplitl []
            · iexact Hf
            isplitl []
            · iexact Hfe
            ipureintro; constructor <;> word
  · have hin : sint.nat i = (h.drop (sint.nat k)).length := by
      have : sint.nat i = sint.nat (s.len - k) := by word
      omega
    rw [hin]
    cases hN : tNewest (tFromL h (sint.nat k) (h.drop (sint.nat k)).length) with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      wp_end
      simp only [tReadFrom, hN, readRes]
      itrivial
    | some p =>
      obtain ⟨bi, bt⟩ := p
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      have hRF : tReadFrom h (sint.nat k) =
          tFoldChkFrom ⟨tLastHS (h.take (sint.nat k)), bi, bt, []⟩
            (tFromL h (sint.nat k) (h.drop (sint.nat k)).length) := by
        simp only [tReadFrom, hN]
      obtain ⟨FF, hFF⟩ : ∃ FF, FF = (tFromL h (sint.nat k) (h.drop (sint.nat k)).length) := ⟨_, rfl⟩
      obtain ⟨base0, hbase0⟩ : ∃ b : TContents, b = ⟨tLastHS (h.take (sint.nat k)), bi, bt, []⟩ := ⟨_, rfl⟩
      rw [← hFF] at hN hRF
      rw [← hFF]
      rw [← hbase0] at hRF
      have hwF : tHistWf FF := fun o ho => by
        rw [hFF] at ho; exact hw o (List.mem_of_mem_drop (tFiltIdx_sub ho))
      have hndF : ∀ o ∈ FF, o.drop = false := by
        rw [hFF]; exact tFromL_noDrop h (sint.nat k)
      ihave %Hflen := ownSlice_len $$ Hf
      ihave %Hfe_len := opsElems_length $$ Hfe
      ihave HI2 : (∃ (i : w64) (sv : contents) (cur : TContents) (dv : Bool),
          "i" ∷ i_ptr ↦ i ∗ "st" ∷ st_ptr ↦ sv ∗ "f" ∷ f_ptr ↦ fs ∗ "d" ∷ d_ptr ↦ dv ∗ "Hc" ∷ contentsRep sv cur ∗
          "%Hfold" ∷ ⌜tFoldChkD base0 (FF.take (sint.nat i)) false = some (cur, dv)⌝ ∗
          "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z fs.len⌝ : IProp GF) $$ [i st f d]
      · iexists W64 0, _, base0, false
        iframe
        simp only [show sint.nat (W64 0) = 0 from rfl, List.take_zero, contentsRep]
        isplitl []
        · isplitr
          · ipureintro; subst hbase0; exact ⟨rfl, rfl, rfl⟩
          · subst hbase0; iexact He0
        isplit
        · ipureintro; rfl
        · ipureintro; constructor <;> word
      wp_for HI2
      cleanup_bool_decide
      wp_if_destruct
      · have hil : sint.nat i < fvs.length := by
          have : sint.nat i < sint.nat fs.len := by word
          omega
        obtain ⟨v, Hv⟩ : ∃ v, fvs[sint.nat i]? = some v := ⟨_, List.getElem?_eq_getElem hil⟩
        have hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z fs.len := ⟨Hi.1, Hif⟩
        simp only [hb, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index fs (sint.Z i) fvs DFrac.discard v hb.1 as -
        · isplitl []
          · iexact Hf
          ipureintro
          simpa [sint.nat] using Hv
        icases opsElems_lookup fvs FF (sint.nat i) v Hv $$ Hfe with ⟨%op, %Hop, Hopr⟩
        iunfold opRep at Hopr
        icases Hopr with ⟨%Hopf, #Hoe⟩
        obtain ⟨hsn, hdr, hhs, hix, htm⟩ := Hopf
        have hwo := hwF op (List.mem_of_getElem? Hop)
        have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
        have hstep := tFoldChkD_take_succ base0 false FF (sint.nat i) op Hop
        rw [Hfold, Option.bind_some] at hstep
        rw [hsn]
        cases hos : op.snap
        · -- a Save
          rw [tFoldChkD_save cur dv op (hndF op (List.mem_of_getElem? Hop)) hos] at hstep
          wp_auto
          iunfold contentsRep at Hc
          icases Hc with ⟨%Hcf, #Hce⟩
          obtain ⟨hchs, hcbi, hcbt⟩ := Hcf
          wp_apply wp_phsNext
          ihave %Hoel := ownSlice_len $$ Hoe
          ihave HJ : (∃ (jj : w64) (es_s : GoSlice) (x : List TEnt) (dd : Bool),
              "j" ∷ j_ptr ↦ jj ∗ "d" ∷ d_ptr ↦ dd ∗
              "st" ∷ st_ptr ↦ contents.mk (tPhsNext sv.hs' v.hs') sv.baseIdx' sv.baseTerm' es_s ∗
              "Hxs" ∷ es_s ↦*□ x ∗
              "%Hx" ∷ ⌜(op.ents.take (sint.nat jj)).foldlM (tReadEnt cur.baseIdx) (cur.ents, dv) =
                some (x, dd)⌝ ∗
              "%Hj" ∷ ⌜0 ≤ sint.Z jj ∧ sint.Z jj ≤ sint.Z v.ents'.len⌝ : IProp GF) $$ [j st d]
          · iexists W64 0, sv.ents', cur.ents, dv
            iframe
            isplitl []
            · iexact Hce
            isplit
            · ipureintro; rfl
            · ipureintro; constructor <;> word
          wp_for HJ
          icases Hxs with #Hxs
          cleanup_bool_decide
          wp_if_destruct
          · have hjl : sint.nat jj < op.ents.length := by
              have : sint.nat jj < sint.nat v.ents'.len := by word
              omega
            obtain ⟨e, He⟩ : ∃ e, op.ents[sint.nat jj]? = some e := ⟨_, List.getElem?_eq_getElem hjl⟩
            have hb : 0 ≤ sint.Z jj ∧ sint.Z jj < sint.Z v.ents'.len := ⟨Hj.1, Hif⟩
            simp only [hb, _root_.and_self, ↓reduceIte]
            wp_apply wp_load_slice_index v.ents' (sint.Z jj) op.ents DFrac.discard e hb.1 as -
            · isplitl []
              · iexact Hoe
              ipureintro
              simpa [sint.nat] using He
            have hwe := hwo.2.2.1 hos e (List.mem_of_getElem? He)
            wp_apply wp_readEnt sv.baseIdx' es_s x dd e hwe.2.2.1 as %r %d' %ok Hres
            · iexact Hxs
            have hj1 : sint.nat (jj + W64 1) = sint.nat jj + 1 := by word
            have hxs := tReadEnts_take_succ cur.baseIdx op.ents (sint.nat jj) e He (cur.ents, dv)
            rw [Hx, Option.bind_some] at hxs
            rw [hcbi]
            cases hre : tReadEnt cur.baseIdx (x, dd) e with
            | none =>
              simp only [hre, entsRes]
              icases Hres with %hok
              subst hok
              wp_auto
              wp_for_post
              wp_for_post
              iapply HΦ
              have hall := tReadEnts_prefix_none cur.baseIdx op.ents (sint.nat jj + 1) (cur.ents, dv) (by rw [hxs, hre])
              rw [hall] at hstep
              simp only [Option.map_none] at hstep
              simp only [hRF, tFoldChkD_prefix_none base0 false FF (sint.nat i + 1) hstep, readRes]
              itrivial
            | some y =>
              simp only [hre, entsRes]
              icases Hres with ⟨%hok, #Hr⟩
              obtain ⟨rfl, rfl⟩ := hok
              wp_auto
              wp_for_post
              iframe
              iexists jj + W64 1, r, y.1, y.2
              iframe
              isplitl []
              · iexact Hr
              isplit
              · ipureintro; rw [hj1, hxs, hre]
              · ipureintro; constructor <;> word
          · have hjn : sint.nat jj = op.ents.length := by
              have : sint.nat jj = sint.nat v.ents'.len := by word
              omega
            rw [hjn, List.take_length] at Hx
            rw [Hx, Option.map_some] at hstep
            wp_for_post
            iframe
            iexists i + W64 1, _, { cur with hs := tPhsNext cur.hs op.hs, ents := x }, dd
            iframe
            iunfold contentsRep
            isplitl []
            · isplitr
              · ipureintro; simp [hchs, hhs, hcbi, hcbt]
              · iexact Hxs
            isplit
            · ipureintro; rw [hi1, hstep]
            · ipureintro; constructor <;> word
        · -- a snapshot record
          rw [tFoldChkD_snap cur dv op (hndF op (List.mem_of_getElem? Hop)) hos] at hstep
          wp_auto
          icases Hc with #Hc
          wp_apply (wp_walSnapDisc sv cur) $$ [$Hc]
          wp_apply wp_walSaveSnap $$ [$Hc] as %sv' Hc
          wp_for_post
          iframe
          iexists i + W64 1, sv', _, _
          iframe
          rw [hi1, hstep, hix, htm]
          ipureintro; exact ⟨rfl, by word, by word⟩
      · have hin : sint.nat i = FF.length := by
          have : sint.nat i = sint.nat fs.len := by word
          omega
        rw [hin, List.take_length] at Hfold
        wp_end
        simp only [hRF, tFoldChkFrom_eq_D, Hfold, Option.map_some, readRes]
        iframe

end proof

end etcd_wal
end EtcdGrove
end Perennial
