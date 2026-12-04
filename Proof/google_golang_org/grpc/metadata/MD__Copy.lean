/-
Proof of `Spec/google_golang_org/grpc/metadata/MD__Copy.lean` over the real body (#81 stage A11,
2026-12-04): `out := make(MD, len(md)); for k, v := range md { out[k] = copyOf(v) }`, `copyOf`'s
body inline (`make` and `copy`). As `FromIncomingContext`'s proof, without the key's lowering.
Lean-first.
-/
module

public import Spec.google_golang_org.grpc.metadata.MD__Copy

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode google_golang_org.grpc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.metadata.Assumptions]

/-- A range over a `nil` map runs no iteration (Perennial's `wp_map_nil_for_range`, as a triple
`wp_apply` can match against a function literal). -/
private theorem md_wp_map_nil_for_range (body : GoFunc) (key_type elem_type : go.GoType) :
    {{ (True : IProp GF) }}
      (App (App (Val (map.forRange key_type elem_type)) (Val #map.nil)) (Val #body))
    {{ RET executeVal; True }} := by
  wp_start
  iapply HΦ
  itrivial

theorem metadata.MD.Copy.wp_proof : metadata.MD.Copy.spec (GF := GF) (hG := hG) := by
  intro l dl md m dq V dv
  wp_start as ⟨Hl, Hm, Hvs⟩
  haveI : go.NotInterface (go.GoType.MapType go.string (go.GoType.SliceType go.string)) :=
    ⟨trivial⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  icases Hm with (⟨%Hnil, %Hm0⟩ | Hm)
  · subst Hnil Hm0
    wp_apply (wp_map_make2 (K := GoString) (V := GoSlice) _ go.string (go.GoType.SliceType go.string))
      as %outl Hout
    (try wp_auto)
    wp_apply md_wp_map_nil_for_range
    (try wp_auto)
    iapply HΦ
    iframe
    isplitl []
    · ileft; ipureintro; exact ⟨rfl, rfl⟩
    isplitl []
    · ipureintro; intro k; rfl
    iapply BigSepM.bigSepM_empty.2
    iempintro
  wp_apply wp_map_len $$ [$Hm] as Hm
  wp_apply (wp_map_make2 (K := GoString) (V := GoSlice) _ go.string (go.GoType.SliceType go.string))
    as %outl Hout
  (try wp_auto)
  wp_apply (wp_map_for_range (K := GoString) (V := GoSlice) (fun keys (j : Int) => iprop(
      ∃ (m' : GMap GoString GoSlice) (kv : GoString) (vvv : GoSlice),
      "Hout" ∷ outl ↦$ m' ∗
      "Hvals" ∷ ([∗map] k ↦ sl ∈ m', sl ↦* V k) ∗
      "Hvs" ∷ ([∗map] k ↦ sl ∈ m, sl ↦*{dv} V k) ∗
      "%Hdomm" ∷ ⌜∀ k, (m' !! k).isSome ↔ k ∈ keys.take j.toNat⌝ ∗ "%Hj0" ∷ ⌜0 ≤ j⌝ ∗
      "k" ∷ k_ptr ↦ kv ∗ "v" ∷ v_ptr ↦ vvv ∗ "out" ∷ out_ptr ↦ outl))) $$ Hm
  iintro %keys %Hkeys
  obtain ⟨Hmem, Hsize, Hnd⟩ := Hkeys
  isplitl [Hout Hvs k v out]
  · iexists ∅, _, _
    simp only [named]
    iframe
    isplitl []
    · iapply BigSepM.bigSepM_empty.2
      iempintro
    ipureintro
    exact ⟨fun k => by simp, Int.le_refl _⟩
  isplitr
  · imodintro
    iintro %j %key %slv ⟨%Hkj, %Hlook⟩ ⟨%m', %kv, %vvv, Hout, Hvals, Hvs, %Hdomm, %Hj0, k, v, out⟩
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun k sl => iprop(sl ↦*{dv} V k)) Hlook).1 $$ Hvs
      with ⟨Hsl, Hback⟩
    ihave %Hslen := ownSlice_len _ _ _ $$ Hsl
    wp_auto
    wp_func_call
    wp_call
    wp_auto
    wp_apply (wp_slice_make2 (V := GoString) (t := go.string) slv.len) as %vs ⟨Hnew, -⟩
    · ipureintro; exact Hslen.2
    wp_apply (wp_slice_copy (V := GoString) (t := go.string) vs _ slv _ dv)
      $$ [$Hnew $Hsl] as %n ⟨-, Hnew, Hsl⟩
    ihave Hvs := Hback $$ Hsl
    wp_apply (wp_mapInsert go.string outl m' key vs) $$ [$Hout] as Hout
    have hj : (j + 1).toNat = j.toNat + 1 := by omega
    have hkey_new : m' !! key = none := by
      cases hmk : m' !! key with
      | none => rfl
      | some _ =>
        exfalso
        have h1 := (Hdomm key).1 (by simp [hmk])
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 Hkj
        rw [List.mem_iff_getElem] at h1
        obtain ⟨i, hi, hgi⟩ := h1
        rw [List.getElem_take] at hgi
        simp only [List.length_take] at hi
        have := Hnd.eq_of_getElem_eq (by omega) hlt (hgi.trans hget.symm)
        omega
    ihave Hvals := BigSepM.bigSepM_insert
      (Φ := fun (k : GoString) (sl : GoSlice) => iprop(sl ↦* V k)) (m := m') (i := key) (x := vs)
      hkey_new $$ [Hnew Hvals]
    · iframe Hvals
      have e : (List.replicate (sint.nat slv.len) (zero_val GoString)).length = (V key).length := by
        simp only [List.length_replicate]; omega
      rw [e, List.take_length, List.drop_eq_nil_of_le
        (show (List.replicate (sint.nat slv.len) (zero_val GoString)).length ≤
          (V key).length by simp only [List.length_replicate]; omega), List.append_nil]
      iexact Hnew
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · itrivial
    iexists _, key, slv
    simp only [named]
    iframe
    ipureintro
    refine ⟨fun k => ?_, by omega⟩
    rw [hj, List.take_add_one, List.mem_append, ← Hdomm k]
    simp only [Hkj, Option.toList_some, List.mem_singleton]
    change (Option.isSome (if key = k then some vs else m' !! k) = true) ↔ _
    by_cases hk : key = k
    · subst hk; simp
    · simp only [hk, ite_false]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.symm hk)⟩
  · iintro ⟨%m', %kv, %vvv, Hout, Hvals, Hvs, %Hdomm, %Hj0, k, v, out⟩ Hm
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    intro k
    have h1 := Hdomm k
    rw [← Hsize, Int.toNat_natCast, List.take_length, Hmem] at h1
    exact Bool.eq_iff_iff.2 h1

end proof

end EtcdGrove
end Perennial
