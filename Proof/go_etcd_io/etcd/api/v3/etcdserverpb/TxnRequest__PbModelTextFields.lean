/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/TxnRequest__PbModelTextFields.lean`: a loop per list, by induction on the nesting.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelTextFields
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelTextFields
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelTextFields
public import Net.Proof.models_lab.pbtext.WireLemmas
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Net.Proof.models_lab.pbtext.AnySpecs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.CompareAny
public import Net.Spec.models_lab.pbtext.Encoder__WriteName
public import Net.Spec.models_lab.pbtext.Encoder__StartMessage
public import Net.Spec.models_lab.pbtext.Encoder__EndMessage
public import Net.Spec.models_lab.pbtext.Encoder__WriteUnknown

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem TxnRequest.PbModelTextFields.wp_proof
    (wp_WriteName : models_lab.pbtext.Encoder.WriteName.spec (GF := GF) (hG := hG))
    (wp_StartMessage : models_lab.pbtext.Encoder.StartMessage.spec (GF := GF) (hG := hG))
    (wp_EndMessage : models_lab.pbtext.Encoder.EndMessage.spec (GF := GF) (hG := hG))
    (wp_WriteUnknown : models_lab.pbtext.Encoder.WriteUnknown.spec (GF := GF) (hG := hG))
    (wp_Compare : Compare.PbModelTextFields.spec (GF := GF) (hG := hG))
    (wp_RequestOp : RequestOp.PbModelTextFields.spec (GF := GF) (hG := hG)) :
    TxnRequest.PbModelTextFields.spec (GF := GF) (hG := hG) := by
  have wp_WriteName := models_lab.pbtext.Encoder.WriteName.any wp_WriteName
  have wp_StartMessage := models_lab.pbtext.Encoder.StartMessage.any wp_StartMessage
  have wp_EndMessage := models_lab.pbtext.Encoder.EndMessage.any wp_EndMessage
  have wp_WriteUnknown := models_lab.pbtext.Encoder.WriteUnknown.any wp_WriteUnknown
  have wp_Compare := Compare.PbModelTextFields.any wp_Compare
  have hN : ∀ (n : Nat) (l e : Loc),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ TxnRequest.textRoN n l ∗ models_lab.pbtext.ownEncoder e }}
        (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelTextFields")) (Val #e))
      {{ RET #(); models_lab.pbtext.ownEncoder e }} := by
    intro n
    induction n with
    | zero =>
      intro l e
      iintro %Φ ⟨-, H, -⟩ -
      iunfold TxnRequest.textRoN at H
      icases H with %h
      exact h.elim
    | succ n IH =>
      intro l e
      wp_start as ⟨#Hro, He⟩
      iunfold TxnRequest.textRoN at Hro
      icases Hro with ⟨%Hl, ⟨%f1, %b1, #F1, #B1, #R1⟩, ⟨%f2, %b2, #F2, #B2, #R2⟩, ⟨%f3, %b3, #F3, #B3, #R3⟩, %uf, #HU, %Huf⟩
      have hft : (#false : val) ≠ #true := false_neq_true
      iunfold EtcdPb.pbUfRo at HU
      icases HU with ⟨%us, #HUc, #HUs⟩
      wp_auto
      simp only [decide_eq_false Hl]
      wp_auto
      -- `Compare`
      ihave HI : (∃ (j : Nat) (nv : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ v_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "e" ∷ e_ptr ↦ e ∗
          "He" ∷ models_lab.pbtext.ownEncoder e ∗ "%Hj" ∷ ⌜j ≤ b1.length⌝ : IProp GF) $$ [i v m e He]
      · iexists 0, _
        iframe
        ipureintro; omega
      wp_for HI
      ihave %Hsl := ownSlice_len _ _ _ $$ B1
      by_cases hj : j < b1.length
      · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j f1.len Hsl.2 (by omega)
        simp only [decide_eq_true hc]
        try simp only [_root_.decide_true, ↓reduceIte]
        wp_auto
        simp only [h0, hc, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index (V := Loc) f1 (sint.Z (W64 (j : Int))) b1 DFrac.discard (b1[j]'hj) h0) $$ [] as -
        · iframe B1; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
        try wp_auto
        wp_apply wp_WriteName $$ [$He] as He
        try wp_auto
        ihave #Rj := BigSepL.bigSepL_lookup (Φ := fun _ q => Compare.textRo q) (List.getElem?_eq_getElem hj) $$ R1
        wp_apply wp_StartMessage $$ [$He] as He
        try wp_auto
        wp_apply wp_Compare $$ [$Hpkg $Rj $He] as He
        try wp_auto
        wp_apply wp_EndMessage $$ [$He] as He
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _
        rw [hw]
        iframe
        ipureintro; exact hj
      have hc := rangeIdx_end j f1.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      clear Hsl hj hc Hj
      try wp_auto
      -- `Success`
      ihave HI : (∃ (j : Nat) (nv : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ v_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "e" ∷ e_ptr ↦ e ∗
          "He" ∷ models_lab.pbtext.ownEncoder e ∗ "%Hj" ∷ ⌜j ≤ b2.length⌝ : IProp GF) $$ [i v m e He]
      · iexists 0, _
        iframe
        ipureintro; omega
      wp_for HI
      ihave %Hsl := ownSlice_len _ _ _ $$ B2
      by_cases hj : j < b2.length
      · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j f2.len Hsl.2 (by omega)
        simp only [decide_eq_true hc]
        try simp only [_root_.decide_true, ↓reduceIte]
        wp_auto
        simp only [h0, hc, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index (V := Loc) f2 (sint.Z (W64 (j : Int))) b2 DFrac.discard (b2[j]'hj) h0) $$ [] as -
        · iframe B2; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
        try wp_auto
        wp_apply wp_WriteName $$ [$He] as He
        try wp_auto
        ihave #Rj := BigSepL.bigSepL_lookup (Φ := fun _ q => RequestOp.textRoWith (TxnRequest.textRoN n) q none) (List.getElem?_eq_getElem hj) $$ R2
        wp_apply wp_StartMessage $$ [$He] as He
        try wp_auto
        iunfold models_lab.pbtext.ownEncoder at He
        icases He with ⟨%ne, He⟩
        wp_apply (wp_RequestOp _ IH) $$ [$Hpkg $Rj $He] as %ne' ⟨He, -⟩
        ihave He := models_lab.pbtext.ownEncoder_intro e ne' $$ He
        try wp_auto
        wp_apply wp_EndMessage $$ [$He] as He
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _
        rw [hw]
        iframe
        ipureintro; exact hj
      have hc := rangeIdx_end j f2.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      clear Hsl hj hc Hj
      try wp_auto
      -- `Failure`
      ihave HI : (∃ (j : Nat) (nv : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ v_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "e" ∷ e_ptr ↦ e ∗
          "He" ∷ models_lab.pbtext.ownEncoder e ∗ "%Hj" ∷ ⌜j ≤ b3.length⌝ : IProp GF) $$ [i v m e He]
      · iexists 0, _
        iframe
        ipureintro; omega
      wp_for HI
      ihave %Hsl := ownSlice_len _ _ _ $$ B3
      by_cases hj : j < b3.length
      · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j f3.len Hsl.2 (by omega)
        simp only [decide_eq_true hc]
        try simp only [_root_.decide_true, ↓reduceIte]
        wp_auto
        simp only [h0, hc, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index (V := Loc) f3 (sint.Z (W64 (j : Int))) b3 DFrac.discard (b3[j]'hj) h0) $$ [] as -
        · iframe B3; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
        try wp_auto
        wp_apply wp_WriteName $$ [$He] as He
        try wp_auto
        ihave #Rj := BigSepL.bigSepL_lookup (Φ := fun _ q => RequestOp.textRoWith (TxnRequest.textRoN n) q none) (List.getElem?_eq_getElem hj) $$ R3
        wp_apply wp_StartMessage $$ [$He] as He
        try wp_auto
        iunfold models_lab.pbtext.ownEncoder at He
        icases He with ⟨%ne, He⟩
        wp_apply (wp_RequestOp _ IH) $$ [$Hpkg $Rj $He] as %ne' ⟨He, -⟩
        ihave He := models_lab.pbtext.ownEncoder_intro e ne' $$ He
        try wp_auto
        wp_apply wp_EndMessage $$ [$He] as He
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _
        rw [hw]
        iframe
        ipureintro; exact hj
      have hc := rangeIdx_end j f3.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      clear Hsl hj hc Hj
      try wp_auto
      wp_apply (wp_WriteUnknown e us DFrac.discard uf Huf) $$ [$He $HUs] as ⟨He, -⟩
      try wp_auto
      iapply HΦ $$ He
  intro l e
  iintro %Φ ⟨#Hpkg, #H, He⟩ HΦ
  iunfold TxnRequest.textRo at H
  icases H with ⟨%n, #H⟩
  iapply (hN n l e) $$ [$Hpkg $H $He] HΦ

end proof

end EtcdGrove
end Perennial
