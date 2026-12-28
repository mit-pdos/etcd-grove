/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/txnRequestStringer__String.lean`: by induction on the nesting.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.txnRequestStringer__String
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.RedactLemmas
public import Perennial.Spec.strings.Join
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.newLoggableValueCompare
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggableValueCompare__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.newLoggableRequestOp
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.requestOpStringer__String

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

private theorem le_sum_of_getElem : ∀ (l : List Nat) (j : Nat) (h : j < l.length), l[j] + 1 ≤ (l.map (· + 1)).sum
  | _ :: _, 0, _ => by simp
  | a :: l, j + 1, h => by
    have := le_sum_of_getElem l j (by simpa using h)
    simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
    omega

set_option maxHeartbeats 4000000 in
theorem txnRequestStringer.String.wp_proof
    (wp_newLoggableValueCompare : newLoggableValueCompare.spec (GF := GF) (hG := hG))
    (wp_valueString : loggableValueCompare.String.spec (GF := GF) (hG := hG))
    (wp_compareString : Compare.String.spec (GF := GF) (hG := hG))
    (wp_newLoggableRequestOp : newLoggableRequestOp.spec (GF := GF) (hG := hG))
    (wp_opString : requestOpStringer.String.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    txnRequestStringer.String.spec (GF := GF) (hG := hG) := by
  intro n
  induction n with
  | zero =>
    intro p r k
    iintro %Φ ⟨-, -, H, -⟩ -
    iunfold TxnRequest.redactN at H
    icases H with %h
    exact h.elim
  | succ n IH =>
    intro p r k
    wp_start as ⟨#Hp, #Hro, %Hk⟩
    iunfold TxnRequest.redactN at Hro
    icases Hro with ⟨%Hr, %s1, %s2, %s3, %b1, %b2, %b3, %k1, %k2, %k3, #F1, #B1, #R1, #F2, #B2, #R2, #F3, #B3, #R3, %Hsum⟩
    have hft : (#false : val) ≠ #true := false_neq_true
    iStructNamed Hp
    wp_auto
    -- `compare`
    ihave HI : (∃ (j : Nat) (nv : Loc) (sl : GoSlice) (xs : List GoString), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ c_ptr ↦ nv ∗
        "asv" ∷ as_ptr ↦ p ∗ "out" ∷ compare_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* xs ∗ "Hcap" ∷ ownSliceCap GoString sl (DFrac.own 1) ∗
        "%Hj" ∷ ⌜j ≤ b1.length⌝ ∗ "%Hxs" ∷ ⌜lensLe xs (k1.take j)⌝ : IProp GF) $$ [i c «as» compare]
    · iexists 0, _, slice.nil, []
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      ipureintro; exact ⟨by omega, by simpa using lensLe_nil⟩
    wp_for HI
    ihave %Hlen := ownSlice_len _ _ _ $$ B1
    ihave %Hks := BigSepL2.bigSepL2_length $$ R1
    by_cases hj : j < b1.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hlen.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index (V := Loc) s1 (sint.Z (W64 (j : Int))) b1 DFrac.discard (b1[j]'hj) h0) $$ [] as -
      · iframe B1; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
      have hkj : j < k1.length := by omega
      ihave #Rj := BigSepL2.bigSepL2_lookup (Φ := fun _ q c => Compare.textRoK q c)
        (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hkj) $$ R1
      have hkc : k1[j] + 1 ≤ (k1.map (· + 1)).sum := le_sum_of_getElem k1 j hkj
      try wp_auto
      ihave #Rj' := Rj
      iunfold Compare.textRoK at Rj'
      icases Rj' with ⟨%Hq, %b3, %bv, %b5, %uf, -, -, -, ⟨%u, #HU, #HUn⟩, -, -, -, -⟩
      try wp_auto
      iunfold Compare.unionRo at HUn
      icases HUn with (%hu | ⟨%w, %x, %hu, #W⟩ | ⟨%w, %x, %hu, #W⟩ | ⟨%w, %x, %hu, #W⟩ | ⟨%w, %x, %hu, #W, -⟩ | ⟨%w, %x, %hu, #W⟩)
      all_goals subst hu
      all_goals wp_auto
      all_goals first
        | (wp_apply wp_newLoggableValueCompare $$ [$Hpkg $Rj $W] as %l #Hl
           try wp_auto
           wp_apply wp_valueString $$ [$Hpkg $Hl] as %s %Hs)
        | (wp_apply wp_compareString $$ [$Hpkg $Rj] as %s %Hs)
      all_goals
        try wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hs1, -⟩
        try wp_auto
        wp_apply wp_slice_append $$ [$Hsl $Hcap $Hs1] as %sl2 ⟨Hsl, Hcap, -⟩
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, _, _
        rw [hw]
        iframe
        ipureintro; exact ⟨hj, lensLe_snoc Hxs (List.getElem?_eq_getElem hkj) Hs⟩
    have hc := rangeIdx_end j s1.len Hlen.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hx1 := lensLe_join Hxs (by omega) go!" " rfl
    clear Hxs Hlen hj hc Hj Hks
    irename out => O1
    irename Hsl => S1
    iclear Hcap
    try wp_auto
    -- `success`
    ihave HI : (∃ (j : Nat) (nv : Loc) (sl : GoSlice) (xs : List GoString), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ s_ptr ↦ nv ∗
        "asv" ∷ as_ptr ↦ p ∗ "out" ∷ success_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* xs ∗ "Hcap" ∷ ownSliceCap GoString sl (DFrac.own 1) ∗
        "%Hj" ∷ ⌜j ≤ b2.length⌝ ∗ "%Hxs" ∷ ⌜lensLe xs (k2.take j)⌝ : IProp GF) $$ [i s asv success]
    · iexists 0, _, slice.nil, []
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      ipureintro; exact ⟨by omega, by simpa using lensLe_nil⟩
    wp_for HI
    ihave %Hlen := ownSlice_len _ _ _ $$ B2
    ihave %Hks := BigSepL2.bigSepL2_length $$ R2
    by_cases hj : j < b2.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s2.len Hlen.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index (V := Loc) s2 (sint.Z (W64 (j : Int))) b2 DFrac.discard (b2[j]'hj) h0) $$ [] as -
      · iframe B2; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
      have hkj : j < k2.length := by omega
      ihave #Rj := BigSepL2.bigSepL2_lookup (Φ := fun _ q c => RequestOp.redactWith (TxnRequest.redactN n) q c)
        (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hkj) $$ R2
      have hkc : k2[j] + 1 ≤ (k2.map (· + 1)).sum := le_sum_of_getElem k2 j hkj
      try wp_auto
      wp_apply wp_newLoggableRequestOp $$ [$Hpkg] as %l #Hl
      try wp_auto
      wp_apply (wp_opString (TxnRequest.redactN n) (fun _ _ => inferInstance) IH l _ _) $$ [$Hpkg $Hl $Rj] as %s %Hs
      · ipureintro; omega
      try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hs1, -⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hs1] as %sl2 ⟨Hsl, Hcap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, _, _
      rw [hw]
      iframe
      ipureintro; exact ⟨hj, lensLe_snoc Hxs (List.getElem?_eq_getElem hkj) Hs⟩
    have hc := rangeIdx_end j s2.len Hlen.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hx2 := lensLe_join Hxs (by omega) go!" " rfl
    clear Hxs Hlen hj hc Hj Hks
    irename out => O2
    irename Hsl => S2
    iclear Hcap
    try wp_auto
    -- `failure`
    ihave HI : (∃ (j : Nat) (nv : Loc) (sl : GoSlice) (xs : List GoString), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ f_ptr ↦ nv ∗
        "out" ∷ failure_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* xs ∗ "Hcap" ∷ ownSliceCap GoString sl (DFrac.own 1) ∗
        "%Hj" ∷ ⌜j ≤ b3.length⌝ ∗ "%Hxs" ∷ ⌜lensLe xs (k3.take j)⌝ : IProp GF) $$ [i f  failure]
    · iexists 0, _, slice.nil, []
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      ipureintro; exact ⟨by omega, by simpa using lensLe_nil⟩
    wp_for HI
    ihave %Hlen := ownSlice_len _ _ _ $$ B3
    ihave %Hks := BigSepL2.bigSepL2_length $$ R3
    by_cases hj : j < b3.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hlen.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) b3 DFrac.discard (b3[j]'hj) h0) $$ [] as -
      · iframe B3; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
      have hkj : j < k3.length := by omega
      ihave #Rj := BigSepL2.bigSepL2_lookup (Φ := fun _ q c => RequestOp.redactWith (TxnRequest.redactN n) q c)
        (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hkj) $$ R3
      have hkc : k3[j] + 1 ≤ (k3.map (· + 1)).sum := le_sum_of_getElem k3 j hkj
      try wp_auto
      wp_apply wp_newLoggableRequestOp $$ [$Hpkg] as %l #Hl
      try wp_auto
      wp_apply (wp_opString (TxnRequest.redactN n) (fun _ _ => inferInstance) IH l _ _) $$ [$Hpkg $Hl $Rj] as %s %Hs
      · ipureintro; omega
      try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hs1, -⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hs1] as %sl2 ⟨Hsl, Hcap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, _, _
      rw [hw]
      iframe
      ipureintro; exact ⟨hj, lensLe_snoc Hxs (List.getElem?_eq_getElem hkj) Hs⟩
    have hc := rangeIdx_end j s3.len Hlen.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hx3 := lensLe_join Hxs (by omega) go!" " rfl
    clear Hxs Hlen hj hc Hj Hks
    irename out => O3
    irename Hsl => S3
    iclear Hcap
    try wp_auto
    wp_apply wp_Join $$ [$S1] as S1
    · ipureintro; omega
    try wp_auto
    wp_apply wp_Join $$ [$S2] as S2
    · ipureintro; omega
    try wp_auto
    wp_apply wp_Join $$ [$S3] as S3
    · ipureintro; omega
    try wp_auto
    wp_apply (wp_slice_literal (l := [_, _, _]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply (Sprintf_str3 wp_Sprintf go!"compare:<%s> success:<%s> failure:<%s>" go!"compare:<" go!"> success:<"
      go!"> failure:<" go!">" (by rfl) (by decide) (by decide) (by decide) (by decide)) $$ [$Hsl] as %res %Hres
    try wp_auto
    iapply HΦ
    ipureintro
    simp only [List.length_cons, List.length_nil] at Hres
    omega

end proof

end EtcdGrove
end Perennial
