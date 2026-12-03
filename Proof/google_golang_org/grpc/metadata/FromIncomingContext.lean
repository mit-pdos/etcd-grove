/-
The proof of `Spec/google_golang_org/grpc/metadata/FromIncomingContext.lean` over grpc's translated
body (`metadata.go`; until 2026-12-02 a trust-boundary axiom, grpc's `metadata` names-only): the
context's `Value(mdIncomingKey{})` is the value `ctxInMD` names, an `MD` grpc's server transport made
(`metadata.transportMDRaw`: a read-only map, every key lower case with at least one value) or no `MD`;
the result map is fresh, each of its values `copyOf` a map value, at the same key (`strings.ToLower`
of a lower-case key is the key).
-/
module

public import Spec.google_golang_org.grpc.metadata.FromIncomingContext
public import Spec.strings.ToLower
public import Proof.context.LibKeysChain

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode google_golang_org.grpc

private theorem fic_lowersTo_self : ∀ w : GoString, strings.lowersTo w w = true
  | [] => rfl
  | b :: w => by
    simp only [strings.lowersTo, strings.lowerAlts, List.any_cons, List.isPrefixOf,
      beq_self_eq_true, Bool.true_and, List.length_singleton, List.drop_succ_cons, List.drop_zero,
      fic_lowersTo_self w, Bool.true_or]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

set_option maxHeartbeats 2000000 in
theorem metadata.FromIncomingContext.wp_proof
    (wp_ToLower : strings.ToLower.spec (GF := GF) (hG := hG)) :
    metadata.FromIncomingContext.spec (GF := GF) (hG := hG) := by
  intro ctx md
  wp_start as #Hin
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  icases metadata.ctxInMD_valueAt ctx md $$ [$Hctxp $Hin] with ⟨%v, #Hv, #Hheld⟩
  iunfold context.valueAt at Hv
  wp_auto
  wp_apply Hv as %w %hw
  subst hw
  iunfold metadata.incomingHeld at Hheld
  icases Hheld with (⟨%hmd, %hnot⟩ | ⟨%f, ⟨%hmd, %hne⟩, #Hb⟩)
  · cases w with
    | nil =>
      wp_auto
      iapply HΦ
      ileft; ipureintro; exact ⟨rfl, hmd⟩
    | ok wi =>
      have hty := hnot wi rfl
      wp_auto
      simp only [hty, ↓reduceIte]
      wp_auto
      iapply HΦ
      ileft; ipureintro; exact ⟨rfl, hmd⟩
  iunfold metadata.transportMDRaw at Hb
  icases Hb with ⟨%mp, %ms, %hvm, #Hmd, %Hdom, #Hms, %Hok⟩
  subst hvm
  simp only [interface.mkOk, ↓reduceIte, decide_true]
  wp_auto
  wp_apply wp_map_len $$ [$Hmd]
  iintro -
  wp_apply (wp_map_make2 (K := GoString) (V := GoSlice) _ go.string (go.GoType.SliceType go.string))
    as %outl Hout
  -- `out[strings.ToLower(k)] = copyOf(v)` for the map's entries
  wp_apply (wp_map_for_range (K := GoString) (V := GoSlice) (fun keys (j : Int) => iprop(
      ∃ (m : GMap GoString GoSlice) (kv : GoString) (vvv : GoSlice),
      "Hout" ∷ outl ↦$ m ∗
      "Hvals" ∷ ([∗map] k ↦ sl ∈ m,
        ∃ vs : List GoString, sl ↦* vs ∗ ⌜vs ≠ []⌝ ∗ ⌜f k = some vs⌝) ∗
      "%Hdomm" ∷ ⌜∀ k, (m !! k).isSome ↔ k ∈ keys.take j.toNat⌝ ∗ "%Hj0" ∷ ⌜0 ≤ j⌝ ∗
      "k" ∷ k_ptr ↦ kv ∗ "v" ∷ v_ptr ↦ vvv ∗ "out" ∷ out_ptr ↦ outl))) $$ Hmd
  iintro %keys %Hkeys
  obtain ⟨Hmem, Hsize, Hnd⟩ := Hkeys
  isplitl [Hout k v out]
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
    iintro %j %key %slv ⟨%Hkj, %Hlook⟩ ⟨%m, %kv, %vvv, Hout, Hvals, %Hdomm, %Hj0, k, v, out⟩
    ihave #Hsl := (BigSepM.bigSepM_lookup (Φ := fun k sl => iprop(sl ↦*□ ((f k).getD [])))
      Hlook) $$ Hms
    ihave %Hslen := ownSlice_len _ _ _ $$ Hsl
    have hfk : (f key).isSome := by rw [← Hdom key, Hlook]; rfl
    obtain ⟨vs0, hvs0⟩ := Option.isSome_iff_exists.1 hfk
    obtain ⟨hlow, hvne⟩ := Hok key vs0 hvs0
    wp_auto
    wp_apply (wp_ToLower key) as %k' %Hk'
    obtain rfl : key = k' := ((Hk' key hlow).2 (fic_lowersTo_self key)).symm
    wp_func_call
    wp_call
    wp_auto
    wp_apply (wp_slice_make2 (V := GoString) (t := go.string) slv.len) as %vs ⟨Hvs, -⟩
    · ipureintro; exact Hslen.2
    wp_apply (wp_slice_copy (V := GoString) (t := go.string) vs _ slv _ DFrac.discard)
      $$ [$Hvs $Hsl] as %n ⟨-, Hvs, -⟩
    wp_apply (wp_mapInsert go.string outl m key vs) $$ [$Hout] as Hout
    have hj : (j + 1).toNat = j.toNat + 1 := by omega
    have hkey_new : m !! key = none := by
      cases hmk : m !! key with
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
      (Φ := fun (k : GoString) (sl : GoSlice) => iprop(∃ vs : List GoString, sl ↦* vs ∗
        ⌜vs ≠ []⌝ ∗ ⌜f k = some vs⌝)) (m := m) (i := key) (x := vs) hkey_new $$ [Hvs Hvals]
    · iframe Hvals
      iexists _
      iframe Hvs
      ipureintro
      have e : (List.replicate (sint.nat slv.len) (zero_val GoString)).length = ((f key).getD []).length := by
        simp only [List.length_replicate]; omega
      rw [e, List.take_length, List.drop_eq_nil_of_le
        (show (List.replicate (sint.nat slv.len) (zero_val GoString)).length ≤
          ((f key).getD []).length by simp only [List.length_replicate]; omega), List.append_nil, hvs0]
      exact ⟨hvne, rfl⟩
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · itrivial
    iexists _, key, slv
    simp only [named]
    iframe
    ipureintro
    refine ⟨fun k => ?_, by omega⟩
    rw [hj, List.take_succ, List.mem_append, ← Hdomm k]
    simp only [Hkj, Option.toList_some, List.mem_singleton]
    change (Option.isSome (if key = k then some vs else m !! k) = true) ↔ _
    by_cases hk : key = k
    · subst hk; simp
    · simp only [hk, ite_false]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.symm hk)⟩
  · iintro ⟨%m, %kv, %vvv, Hout, Hvals, %Hdomm, %Hj0, k, v, out⟩ -
    wp_auto
    iapply HΦ
    iright
    iexists f, m
    iframe
    ipureintro
    refine ⟨rfl, hmd, fun k => ?_⟩
    have h1 := Hdomm k
    rw [← Hsize, Int.toNat_natCast, List.take_length, Hmem, Hdom] at h1
    cases hm : m !! k <;> cases hf : f k <;> simp_all
