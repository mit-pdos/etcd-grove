/-
The proof of `Spec/google_golang_org/grpc/metadata/FromOutgoingContext.lean` over grpc's translated
body (`metadata.go`; until 2026-12-02 a trust-boundary axiom, grpc's `metadata` names-only): the
context's `Value(mdOutgoingKey{})` is the value `outgoingCtxOk` names, a `rawMD` grpc made
(`metadata.rawMDAt`: read-only map and rows, every row of even length) or no `rawMD`; the result
map is fresh, each of its values `copyOf` a map value or appended to from the rows.
-/
module

public import Spec.google_golang_org.grpc.metadata.FromOutgoingContext
public import Spec.strings.ToLower

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode google_golang_org.grpc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

set_option maxHeartbeats 2000000 in
theorem metadata.FromOutgoingContext.wp_proof
    (wp_ToLower : strings.ToLower.spec (GF := GF) (hG := hG)) :
    metadata.FromOutgoingContext.spec (GF := GF) (hG := hG) := by
  intro ctx cd
  wp_start as ⟨#Hctx, #Hog⟩
  iunfold metadata.outgoingCtxOk at Hog
  icases Hog with ⟨%v, %md, #Hv, #Hheld⟩
  iunfold context.valueAt at Hv
  wp_auto
  wp_apply Hv as %w %hw
  subst hw
  iunfold metadata.outgoingHeld at Hheld
  icases Hheld with (⟨%hmd, %hnot⟩ | ⟨%f, %hmd, #Hb⟩)
  · cases w with
    | nil =>
      wp_auto
      iapply HΦ
      ileft; ipureintro; rfl
    | ok wi =>
      have hty := hnot wi rfl
      wp_auto
      simp only [hty, ↓reduceIte]
      wp_auto
      iapply HΦ
      ileft; ipureintro; rfl
  iunfold metadata.builtRawMDRaw at Hb
  icases Hb with ⟨%M, %rows, #Hraw, %hf⟩
  iunfold metadata.rawMDAt at Hraw
  icases Hraw with ⟨%r, %ms, %rsl, %hvr, #Hmd, %Hdom, #Hms, #Had, %Hrlen, #Hrs, %Hok, -⟩
  subst hvr
  simp only [interface.mkOk, ↓reduceIte, decide_true]
  wp_auto
  ihave #Hlen : iprop(□ ∀ Ψ : val → IProp GF, ▷ (∀ n : w64, Ψ #n) -∗
      WP (App (Val #(functions go.len [metadata.MD.ty])) (Val #r.md')) {{ Ψ }}) $$ []
  · iintro !> %Ψ HΨ
    icases Hmd with (%Hnull | #Hm)
    · obtain ⟨hn, -⟩ := Hnull
      rw [hn, show (null : Loc) = map.nil from rfl]
      wp_pures
      iapply HΨ
    · wp_apply wp_map_len $$ [$Hm]
      iintro -
      iapply HΨ
  wp_apply Hlen as %n0
  -- `mdSize += len(raw.added[i]) / 2`
  rename_i gip
  irename : (gip ↦ zero_val w64 : IProp GF) => gi
  ihave %Hrsl := ownSlice_len _ _ _ $$ Had
  ihave IH : iprop(∃ (c gv sz : w64), "i" ∷ i_ptr ↦ c ∗ "gi" ∷ gip ↦ gv ∗
      "mdSize" ∷ mdSize_ptr ↦ sz ∗ "%Hc" ∷ ⌜0 ≤ sint.Z c⌝) $$ [i gi mdSize]
  · iexists W64 0, _, _
    simp only [named]
    iframe
    ipureintro; decide
  wp_for IH
  by_cases hlt : sint.Z c < sint.Z r.added'.len
  · rw [ite_eq_left (by simp [hlt])]
    have Hlt : sint.nat c < rsl.length := by obtain ⟨hl, _⟩ := Hrsl; word
    obtain ⟨rs, Hr⟩ : ∃ rs, rsl[sint.nat c]? = some rs := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z c ∧ sint.Z c < sint.Z r.added'.len := ⟨Hc, hlt⟩
    wp_auto
    (try rw [ite_eq_left Hbnd])
    wp_apply wp_load_slice_index r.added' (sint.Z c) _ DFrac.discard rs Hc $$ [$Had] as -
    · ipureintro; exact Hr
    (try rw [ite_eq_left Hbnd])
    wp_apply wp_load_slice_index r.added' (sint.Z c) _ DFrac.discard rs Hc $$ [$Had] as -
    · ipureintro; exact Hr
    wp_for_post
    iframe
    iexists c + W64 1, _, _
    simp only [named]
    iframe
    ipureintro; word
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  iclear gi
  wp_apply (wp_map_make2 (K := GoString) (V := GoSlice) sz go.string (go.GoType.SliceType go.string))
    as %outl Hout
  -- `out[strings.ToLower(k)] = copyOf(v)` for the map's entries
  wp_join iprop(∃ m : GMap GoString GoSlice, "out" ∷ out_ptr ↦ outl ∗ "Hout" ∷ outl ↦$ m ∗
      "Hvals" ∷ ([∗map] _k ↦ sl ∈ m,
        ∃ vs : List GoString, sl ↦* vs ∗ ownSliceCap GoString sl (DFrac.own 1))) at next
    with [Hout k v out] as ⟨%m1, out, Hout, Hvals⟩
  · icases Hmd with (%Hnull | #Hmd)
    · obtain ⟨hn, rfl⟩ := Hnull
      rw [hn, show (null : Loc) = map.nil from rfl]
      wp_call
      isplitr
      · itrivial
      iclear k v
      iexists ∅
      iframe
      iapply BigSepM.bigSepM_empty.2
      iempintro
    · wp_apply (wp_map_for_range (K := GoString) (V := GoSlice) (fun _keys (_j : Int) => iprop(
          ∃ (m : GMap GoString GoSlice) (kv : GoString) (vvv : GoSlice),
          "Hout" ∷ outl ↦$ m ∗
          "Hvals" ∷ ([∗map] _k ↦ sl ∈ m,
            ∃ vs : List GoString, sl ↦* vs ∗ ownSliceCap GoString sl (DFrac.own 1)) ∗
          "k" ∷ k_ptr ↦ kv ∗ "v" ∷ v_ptr ↦ vvv ∗ "out" ∷ out_ptr ↦ outl))) $$ Hmd
      iintro %keys -
      isplitl [Hout k v out]
      · iexists ∅, _, _
        simp only [named]
        iframe
        iapply BigSepM.bigSepM_empty.2
        iempintro
      isplitr
      · imodintro
        iintro %j %key %slv ⟨-, %Hlook⟩ ⟨%m, %kv, %vvv, Hout, Hvals, k, v, out⟩
        ihave #Hsl := (BigSepM.bigSepM_lookup (Φ := fun k sl => iprop(sl ↦*□ ((M !! k).getD [])))
          Hlook) $$ Hms
        ihave %Hslen := ownSlice_len _ _ _ $$ Hsl
        wp_auto
        wp_apply (wp_ToLower key) as %k' -
        wp_func_call
        wp_call
        wp_auto
        wp_apply (wp_slice_make2 (V := GoString) (t := go.string) slv.len) as %vs ⟨Hvs, Hvcap⟩
        · ipureintro; exact Hslen.2
        wp_apply (wp_slice_copy (V := GoString) (t := go.string) vs _ slv _ DFrac.discard)
          $$ [$Hvs $Hsl] as %n ⟨-, Hvs, -⟩
        wp_apply (wp_mapInsert go.string outl m k' vs) $$ [$Hout] as Hout
        ihave Hvals := BigSepM.bigSepM_insert_elim
          (Φ := fun (_ : GoString) (sl : GoSlice) => iprop(∃ vs : List GoString, sl ↦* vs ∗
            ownSliceCap GoString sl (DFrac.own 1))) (m := m) (i := k') (x := vs) $$ [Hvs Hvcap] Hvals
        · iexists _
          iframe
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · itrivial
        iexists _, key, slv
        simp only [named]
        iframe
      · iintro ⟨%m, %kv, %vvv, Hout, Hvals, k, v, out⟩ -
        isplitr
        · itrivial
        iexists m
        iframe
  iNamed out
  -- the added rows: `out[k] = append(out[k], v)` for each pair
  have srem2 : ∀ n : w64, 0 ≤ sint.Z n → sint.nat n % 2 = 0 → BitVec.srem n (W64 2) = W64 0 := by
    intro n h h2
    have hmsb : n.msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      have := BitVec.toInt_eq_toNat_of_lt (x := n)
      simp only [sint.Z] at h
      rw [BitVec.toInt_eq_toNat_cond] at h
      split at h <;> omega
    rw [BitVec.srem_eq]
    simp only [hmsb, show (W64 2).msb = false by decide]
    simp only [sint.nat] at h2
    rw [BitVec.toInt_eq_toNat_of_msb hmsb] at h2
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  ihave IH : iprop(∃ (c : w64) (av : GoSlice) (m : GMap GoString GoSlice),
      "i" ∷ i_ptr ↦ c ∗ "added" ∷ added_ptr ↦ av ∗ "Hout" ∷ outl ↦$ m ∗
      "Hvals" ∷ ([∗map] _k ↦ sl ∈ m,
        ∃ vs : List GoString, sl ↦* vs ∗ ownSliceCap GoString sl (DFrac.own 1)) ∗
      "%Hc" ∷ ⌜0 ≤ sint.Z c⌝) $$ [i added Hout Hvals]
  · iexists W64 0, _, _
    simp only [named]
    iframe
    ipureintro; decide
  wp_for IH
  by_cases hlt2 : sint.Z c < sint.Z r.added'.len
  · rw [ite_eq_left (by simp [hlt2])]
    have Hlt : sint.nat c < rsl.length := by obtain ⟨hl, _⟩ := Hrsl; word
    obtain ⟨rs, Hr⟩ : ∃ rs, rsl[sint.nat c]? = some rs := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z c ∧ sint.Z c < sint.Z r.added'.len := ⟨Hc, hlt2⟩
    wp_auto
    (try rw [ite_eq_left Hbnd])
    wp_apply wp_load_slice_index r.added' (sint.Z c) _ DFrac.discard rs Hc $$ [$Had] as -
    · ipureintro; exact Hr
    ihave #Hrow := (BigSepL.bigSepL_lookup
      (Φ := fun i sl => iprop(sl ↦*□ (rows.getD i []))) Hr) $$ Hrs
    ihave %Hrowlen := ownSlice_len _ _ _ $$ Hrow
    have HcR : sint.nat c < rows.length := by omega
    have hgd : rows.getD (sint.nat c) [] = rows[sint.nat c] := by
      simp [List.getD_eq_getElem?_getD, HcR]
    have Hrowok := Hok.2 _ (hgd ▸ List.getElem_mem HcR)
    generalize rows.getD (sint.nat c) [] = row at Hrowok Hrowlen ⊢
    have h0 : BitVec.srem rs.len (W64 2) = W64 0 :=
      srem2 rs.len Hrowlen.2 (by rw [← Hrowlen.1]; exact Hrowok.1)
    rw [decide_eq_false (by rw [h0]; decide)]
    wp_auto
    rename_i ip0
    irename : (ip0 ↦ c : IProp GF) => ic
    ihave IH2 : iprop(∃ (n : w64) (m : GMap GoString GoSlice),
        "i" ∷ i_ptr ↦ n ∗ "Hout" ∷ outl ↦$ m ∗
        "Hvals" ∷ ([∗map] _k ↦ sl ∈ m,
          ∃ vs : List GoString, sl ↦* vs ∗ ownSliceCap GoString sl (DFrac.own 1)) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n % 2 = 0 ∧ sint.nat n ≤ row.length⌝)
      $$ [i Hout Hvals]
    · iexists W64 0, _
      simp only [named]
      iframe
      ipureintro
      refine ⟨by decide, by decide, by simp⟩
    wp_for IH2
    by_cases hlt3 : sint.Z n < sint.Z rs.len
    · rw [ite_eq_left (by simp [hlt3])]
      have hnL : sint.nat n < row.length := by obtain ⟨hl, _⟩ := Hrowlen; word
      have hn2 : sint.nat n + 2 ≤ row.length := by have := Hrowok.1; omega
      have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by obtain ⟨hl, _⟩ := Hrowlen; word
      obtain ⟨x, Hx⟩ : ∃ x, row[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem hnL⟩
      obtain ⟨y, Hy⟩ : ∃ y, row[sint.nat (n + W64 1)]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by rw [hn1]; omega)⟩
      have Hbnd2 : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z rs.len := ⟨Hn.1, hlt3⟩
      have Hbnd3 : 0 ≤ sint.Z (n + W64 1) ∧ sint.Z (n + W64 1) < sint.Z rs.len := by
        obtain ⟨hl, _⟩ := Hrowlen; constructor <;> word
      wp_auto
      (try rw [ite_eq_left Hbnd2])
      wp_apply wp_load_slice_index rs (sint.Z n) _ DFrac.discard x Hn.1 $$ [$Hrow] as -
      · ipureintro; exact Hx
      wp_apply (wp_ToLower x) as %k' -
      ihave Hacc : iprop(∃ vs0 : List GoString,
          ((m !! k').getD (zero_val GoSlice)) ↦* vs0 ∗
          ownSliceCap GoString ((m !! k').getD (zero_val GoSlice)) (DFrac.own 1) ∗
          (∀ sl' : GoSlice, (∃ vs : List GoString, sl' ↦* vs ∗
              ownSliceCap GoString sl' (DFrac.own 1)) -∗
            [∗map] _k ↦ sl ∈ (<[k' := sl']> m),
              ∃ vs : List GoString, sl ↦* vs ∗ ownSliceCap GoString sl (DFrac.own 1))) $$ [Hvals]
      · cases hk : m !! k' with
        | none =>
          simp only [Option.getD_none]
          rw [show zero_val GoSlice = slice.nil from rfl]
          iexists []
          isplitr
          · iapply ownSlice_nil
          isplitr
          · iapply ownSliceCap_nil
          iintro %sl' Hn'
          iapply (BigSepM.bigSepM_insert_elim
            (Φ := fun (_ : GoString) (sl : GoSlice) => iprop(∃ vs : List GoString, sl ↦* vs ∗
              ownSliceCap GoString sl (DFrac.own 1))) (m := m) (i := k') (x := sl')) $$ Hn' Hvals
        | some sl0 =>
          simp only [Option.getD_some]
          icases (BigSepM.bigSepM_insert_acc
            (Φ := fun (_ : GoString) (sl : GoSlice) => iprop(∃ vs : List GoString, sl ↦* vs ∗
              ownSliceCap GoString sl (DFrac.own 1))) hk) $$ Hvals with ⟨⟨%vs0, Hs0, Hc0⟩, Hback⟩
          iexists vs0
          iframe
      icases Hacc with ⟨%vs0, Hs0, Hc0, Hback⟩
      wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) outl m k' (DFrac.own 1))
        $$ [$Hout] as Hout
      (try rw [ite_eq_left Hbnd3])
      wp_apply wp_load_slice_index rs (sint.Z (n + W64 1)) _ DFrac.discard y Hbnd3.1 $$ [$Hrow] as -
      · ipureintro; exact Hy
      wp_bind (App (Val (GoInstruction (CompositeLiteral
        (go.GoType.SliceType go.string)))) (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := GoString) (t := go.string) [_]
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      wp_apply (wp_slice_append (V := GoString) (t := go.string)) $$ [Hs0 Hc0 Hlsl]
        as %s' ⟨Hs', Hc', -⟩
      · iframe
      wp_auto
      wp_apply (wp_mapInsert go.string outl m k' s') $$ [$Hout] as Hout
      ihave Hvals := Hback $$ %s' [Hs' Hc']
      · iexists _
        iframe
      wp_for_post
      iframe
      iexists n + W64 2, _
      simp only [named]
      iframe
      ipureintro
      have hn2' : sint.nat (n + W64 2) = sint.nat n + 2 := by obtain ⟨hl, _⟩ := Hrowlen; word
      refine ⟨by obtain ⟨hl, _⟩ := Hrowlen; word, by rw [hn2']; omega, by rw [hn2']; omega⟩
    simp only [hlt3, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_for_post
    iframe
    iexists c + W64 1, _, _
    simp only [named]
    iframe
    ipureintro; word
  simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  iapply HΦ
  iright
  iexists m
  iframe
  iapply (BigSepM.bigSepM_mono (fun _ => ?_)) $$ Hvals
  iintro ⟨%vs, Hs, -⟩
  iexists vs
  iexact Hs

end proof

end EtcdGrove
end Perennial
