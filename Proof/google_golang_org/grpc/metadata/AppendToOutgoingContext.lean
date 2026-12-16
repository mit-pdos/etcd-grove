/-
The proof of `Spec/google_golang_org/grpc/metadata/AppendToOutgoingContext.lean` over grpc's translated
body (`metadata.go:250`; until 2026-12-03 a trust-boundary axiom, grpc's `metadata` names-only): the
context's value at `mdOutgoingKey{}` is a `rawMD` grpc made or none (`metadata.outMD`); the new
`rawMD` shares its map and appends one fresh row `[k, v]` (the key unchanged by `strings.ToLower`,
`metadata.lowerKey`), all frozen read-only; `context.WithValue` stores it, and the new `*valueCtx` is a
context with `ctx`'s descriptor and innermost `*cancelCtx` (Perennial `isContext_valueCtx_notIntPtr_of`,
and `isContext_innerCancelCtx`).
-/
module

public import Spec.google_golang_org.grpc.metadata.AppendToOutgoingContext
public import Spec.strings.ToLower
public import Perennial.Spec.context.WithValue
public import Perennial.Spec.sync.atomic.Value__Load

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode google_golang_org.grpc

private theorem atoc_lowersTo_self : ∀ w : GoString, strings.lowersTo w w = true
  | [] => rfl
  | b :: w => by
    simp only [strings.lowersTo, strings.lowerAlts, List.any_cons, List.isPrefixOf,
      beq_self_eq_true, Bool.true_and, List.length_singleton, List.drop_succ_cons, List.drop_zero,
      atoc_lowersTo_self w, Bool.true_or]

namespace metadata

/-- A key no row has has no row values. -/
theorem rowsVals_nil_of (rows : List (List GoString)) (k : GoString)
    (h : k ∉ (rows.flatMap rowPairs).map Prod.fst) : rowsVals rows k = [] := by
  unfold rowsVals
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  by_cases hpk : p.1 = k
  · exact absurd (List.mem_map.2 ⟨p, hp, hpk⟩) h
  · simp [hpk]

/-- **Appending the row `[k, v]` to a `rawMD` whose view is `md`'s adds `v` to `k`'s values.** -/
theorem mdAdd_rawView (md : Option (GoString → Option (List GoString)))
    (M : GMap GoString (List GoString)) (rows : List (List GoString)) (k v : GoString)
    (h : ∀ k', md.bind (fun m => m k') = rawView M rows k') :
    mdAdd md k v = some (rawView M (rows ++ [[k, v]])) := by
  unfold mdAdd
  congr 1
  funext k'
  simp only [h]
  unfold rawView
  by_cases hk : k' = k
  · subst hk
    have hrv : rowsVals (rows ++ [[k', v]]) k' = rowsVals rows k' ++ [v] := by
      simp [rowsVals, rowPairs]
    rw [hrv]
    have c' : (M !! k').isSome ∨ k' ∈ ((rows ++ [[k', v]]).flatMap rowPairs).map Prod.fst := by
      right; simp [rowPairs]
    simp only [c', ↓reduceIte]
    by_cases c : (M !! k').isSome ∨ k' ∈ (rows.flatMap rowPairs).map Prod.fst
    · simp only [c, ↓reduceIte]; simp
    · have hn : M !! k' = none := by
        cases hm : M !! k' with
        | none => rfl
        | some _ => exact absurd (Or.inl (by simp [hm])) c
      have hr : rowsVals rows k' = [] := rowsVals_nil_of rows k' (fun hh => c (Or.inr hh))
      simp only [c, ↓reduceIte]; simp [hn, hr]
  · have hrv : rowsVals (rows ++ [[k, v]]) k' = rowsVals rows k' := by
      simp [rowsVals, rowPairs, Ne.symm hk]
    simp only [hk, ↓reduceIte]
    rw [hrv]
    have hc : k' ∈ List.map Prod.fst (List.flatMap rowPairs (rows ++ [[k, v]])) ↔
        k' ∈ List.map Prod.fst (List.flatMap rowPairs rows) := by
      simp only [List.flatMap_append, List.map_append, List.mem_append]
      constructor
      · rintro (h1 | h1)
        · exact h1
        · simp [rowPairs] at h1; exact absurd h1 hk
      · exact Or.inl
    by_cases c : (M !! k').isSome = true ∨ k' ∈ List.map Prod.fst (List.flatMap rowPairs rows)
    · have c2 := c.imp id hc.2
      simp only [c, c2, ↓reduceIte]
    · have c2 : ¬((M !! k').isSome = true ∨
          k' ∈ List.map Prod.fst (List.flatMap rowPairs (rows ++ [[k, v]]))) :=
        fun h2 => c (h2.imp id hc.1)
      simp only [c, c2, ↓reduceIte]

end metadata

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

/-- grpc's key `mdOutgoingKey{}` (an empty struct) is comparable. -/
theorem metadata.mdOutgoingKey_comparableN :
    reflect.comparableN 2 google_golang_org.grpc.metadata.mdOutgoingKey.ty = some true := by
  have hu : underlying google_golang_org.grpc.metadata.mdOutgoingKey.ty =
      go.GoType.StructType google_golang_org.grpc.metadata.mdOutgoingKey.fields := go.is_underlying
  have hf : google_golang_org.grpc.metadata.mdOutgoingKey.fields = [] := by
    unfold google_golang_org.grpc.metadata.mdOutgoingKey.fields; rfl
  have hm : go.layoutModelled google_golang_org.grpc.metadata.mdOutgoingKey.ty = false := by
    unfold google_golang_org.grpc.metadata.mdOutgoingKey.ty
    simp [go.layoutModelled, go.layoutModelledNames]
  simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]

set_option maxHeartbeats 2000000 in
theorem metadata.AppendToOutgoingContext.wp_proof
    (wp_ToLower : strings.ToLower.spec (GF := GF) (hG := hG))
    (wp_WithValue : _root_.Perennial.context.WithValue.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG)) :
    metadata.AppendToOutgoingContext.spec (GF := GF) (hG := hG) := by
  intro ctx cd sl dq k v md hk
  wp_start as ⟨#Hctx, #Hinner, #Hog, #Hom, Hsl⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  have hlen : sl.len = W64 2 := by obtain ⟨h1, h2⟩ := Hsll; simp at h1; word
  iunfold metadata.outMD at Hom
  icases Hom with ⟨%w, #Hcv, #Hheld⟩
  wp_auto
  rw [hlen]
  wp_auto
  -- the value at `mdOutgoingKey{}` as a `rawMD` (the zero one when it is none)
  ihave Hta : iprop(∀ Ψ : val → IProp GF,
      (∀ (r : google_golang_org.grpc.metadata.rawMD) (b : Bool) (M : GMap GoString (List GoString))
          (rows : List (List GoString)) (ms : GMap GoString GoSlice) (rsl : List GoSlice),
        (□ ((⌜r.md' = null ∧ ms = ∅⌝ ∨ ownMap r.md' DFrac.discard ms) ∗
          ⌜∀ k, (M !! k).isSome = (ms !! k).isSome⌝ ∗
          ([∗map] k ↦ sl ∈ ms, sl ↦*□ ((M !! k).getD [])) ∗
          r.added' ↦*□ rsl ∗ ⌜rsl.length = rows.length⌝ ∗
          ([∗list] i ↦ sl ∈ rsl, sl ↦*□ (rows.getD i [])) ∗
          ⌜metadata.rawOk M rows⌝ ∗ ⌜(rows.length : Int) < maxAddr⌝ ∗
          ⌜∀ k', md.bind (fun m => m k') = metadata.rawView M rows k'⌝)) -∗
        Ψ (PairV #r #b)) -∗
      WP (App (Val (GoInstruction (TypeAssert2 google_golang_org.grpc.metadata.rawMD.ty))) (Val #w))
        {{ Ψ }}) $$ []
  · iintro %Ψ HΨ
    iunfold metadata.outgoingHeld at Hheld
    icases Hheld with (⟨%hmd, %hnot⟩ | ⟨%f, %hmd, #Hb⟩)
    · subst hmd
      ihave #Hnil : (slice.nil : GoSlice) ↦*□ ([] : List GoSlice) $$ []
      · iapply ownSlice_nil
      rcases w with wi | _
      have hty := hnot wi rfl
      wp_auto
      (try simp only [hty, ↓reduceIte, decide_false])
      (try wp_auto)
      rotate_left
      wp_auto
      all_goals
        iapply HΨ $$ %(zero_val google_golang_org.grpc.metadata.rawMD) %false
          %(∅ : GMap GoString (List GoString)) %([] : List (List GoString))
          %(∅ : GMap GoString GoSlice) %([] : List GoSlice)
        imodintro
        isplitl []; · ileft; ipureintro; exact ⟨rfl, rfl⟩
        isplitl []; · ipureintro; intro k; rfl
        isplitl []; · iapply BigSepM.bigSepM_empty.2; iempintro
        isplitl []; · iexact Hnil
        isplitl []; · ipureintro; rfl
        isplitl []; · iapply BigSepL.bigSepL_nil.2; iempintro
        isplitl []; · ipureintro; unfold metadata.rawOk; simp
        isplitl []; · ipureintro; simp [maxAddr]
        ipureintro; intro k'; simp [metadata.rawView]
    · iunfold metadata.builtRawMDRaw at Hb
      icases Hb with ⟨%M, %rows, #Hraw, %hf⟩
      iunfold metadata.rawMDAt at Hraw
      icases Hraw with ⟨%r, %ms, %rsl, %hvr, #Hmd, %Hdom, #Hms, #Had, %Hrlen, #Hrs, %Hok, %Hbnd⟩
      subst hvr
      wp_auto
      (try simp only [interface.mkOk])
      (try wp_auto)
      iapply HΨ $$ %r %true %M %rows %ms %rsl
      imodintro
      isplitl []; · iexact Hmd
      isplitl []; · ipureintro; exact Hdom
      isplitl []; · iexact Hms
      isplitl []; · iexact Had
      isplitl []; · ipureintro; exact Hrlen
      isplitl []; · iexact Hrs
      isplitl []; · ipureintro; exact Hok
      isplitl []; · ipureintro; exact Hbnd
      ipureintro; intro k'; simp [hmd, hf]
  wp_apply +noauto (_root_.Perennial.context.ctxValue_Value ctx _ _) $$ [$Pctx $Hcv] as %w' %hw'
  subst hw'
  wp_apply Hta as %r %b %M %rows %ms %rsl #Hfacts
  icases Hfacts with ⟨#Hmd, %Hdom, #Hms, #Had, %Hrlen, #Hrs, %Hok, %Hbnd, %Hview⟩
  ihave %Hadl := ownSlice_len _ _ _ $$ Had
  wp_apply (wp_slice_make2 (V := GoSlice) (r.added'.len + W64 1)) $$ [] as %asl ⟨Has, Hascap⟩
  · ipureintro
    have : (rows.length : Int) < 2 ^ 47 := by simpa [maxAddr] using Hbnd
    word
  try wp_auto
  wp_apply (wp_slice_copy asl _ r.added' rsl DFrac.discard) $$ [$Has $Had] as %n ⟨%Hn, Has, -⟩
  try wp_auto
  wp_apply (wp_slice_make3 (V := GoString) (W64 0) sl.len ⟨by word, by rw [hlen]; word⟩)
    as %kc ⟨Hkc, Hkcap, -⟩
  try wp_auto
  -- the loop: one pass, `kvCopy = [ToLower(k), v]`
  ihave IH : (∃ (iv : w64) (kcv : GoSlice) (kvs : List GoString),
      "i" ∷ i_ptr ↦ iv ∗ "kvCopy" ∷ kvCopy_ptr ↦ kcv ∗ "Hkc" ∷ kcv ↦* kvs ∗
      "Hkcap" ∷ ownSliceCap GoString kcv (DFrac.own 1) ∗ "Hsl" ∷ sl ↦*{dq} [k, v] ∗
      "%Hi" ∷ ⌜(iv = W64 0 ∧ kvs = []) ∨ (iv = W64 2 ∧ kvs = [k, v])⌝ : IProp GF)
      $$ [i kvCopy Hkc Hkcap Hsl]
  · iexists W64 0, kc, []
    iframe
    ipureintro; left; exact ⟨rfl, rfl⟩
  wp_for IH
  wp_if_destruct
  · rcases Hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by rw [hlen]; decide
      (try rw [ite_eq_left hb0])
      wp_apply (wp_load_slice_index sl (sint.Z (W64 0)) [k, v] dq k (by decide)) $$ [$Hsl] as Hsl
      · ipureintro; rfl
      wp_apply (wp_ToLower k) as %k' %hk'
      have hkk : k' = k := (hk' k hk).2 (atoc_lowersTo_self k)
      subst hkk
      try wp_auto
      have hb1 : 0 ≤ sint.Z (W64 0 + W64 1) ∧ sint.Z (W64 0 + W64 1) < sint.Z sl.len := by
        rw [hlen]; decide
      (try rw [ite_eq_left hb1])
      wp_apply (wp_load_slice_index sl (sint.Z (W64 0 + W64 1)) [k', v] dq v (by decide)) $$ [$Hsl]
        as Hsl
      · ipureintro; rfl
      try wp_auto
      wp_apply wp_slice_literal (V := GoString) [k', v]
      isplitr
      · ipureintro; rfl
      iintro %ksl ⟨Hksl, -⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$Hkc $Hkcap $Hksl] as %s1 ⟨Hkc, Hkcap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists W64 0 + W64 2, s1, ([] ++ [k', v])
      iframe
      ipureintro; right; exact ⟨rfl, rfl⟩
    · exfalso; rw [hlen] at Hif; exact absurd Hif (by decide)
  · rcases Hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; rw [hlen] at Hif; exact Hif (by decide)
    have hR : (rows.length : Int) < 2 ^ 47 := by simpa [maxAddr] using Hbnd
    have hN : sint.nat (r.added'.len + W64 1) = rsl.length + 1 := by word
    have hl : List.take (List.replicate (sint.nat (r.added'.len + W64 1)) (zero_val GoSlice)).length rsl ++
        List.drop rsl.length (List.replicate (sint.nat (r.added'.len + W64 1)) (zero_val GoSlice)) =
        rsl ++ [zero_val GoSlice] := by
      rw [hN]; simp [List.drop_replicate]; exact List.take_of_length_le (by omega)
    rw [hl]
    ihave %Hasl := ownSlice_len _ _ _ $$ Has
    have hidx : 0 ≤ sint.Z (asl.len - W64 1) ∧ sint.Z (asl.len - W64 1) < sint.Z asl.len := by
      simp only [List.length_append, List.length_singleton] at Hasl; word
    (try rw [ite_eq_left hidx])
    wp_apply (wp_store_slice_index asl (sint.Z (asl.len - W64 1)) (rsl ++ [zero_val GoSlice]) kcv)
      $$ [$Has] as Has
    · ipureintro
      simp only [List.length_append, List.length_singleton] at Hasl ⊢; word
    have hset : (rsl ++ [zero_val GoSlice]).set (sint.Z (asl.len - W64 1)).toNat kcv = rsl ++ [kcv] := by
      have : (sint.Z (asl.len - W64 1)).toNat = rsl.length := by
        simp only [List.length_append, List.length_singleton] at Hasl; word
      rw [this]; simp
    rw [hset]
    ihave %Hab := ownSlice_length_lt_maxAddr_of_cells (fun l v => typedPointsto_split l v _) asl
      (rsl ++ [kcv]) $$ Has
    imod (ownSlice_persist asl _ _) $$ Has with #Has
    imod (ownSlice_persist kcv _ _) $$ Hkc with #Hkc
    try wp_auto
    wp_apply (wp_WithValue ctx ⟨google_golang_org.grpc.metadata.mdOutgoingKey.ty,
        #(zero_val google_golang_org.grpc.metadata.mdOutgoingKey)⟩ _ 2
        metadata.mdOutgoingKey_comparableN) $$ [$Pctx] as %q ⟨#Hf, #Hk, #Hv⟩
    ihave #Hq := _root_.Perennial.context.isContext_valueCtx_notIntPtr_of wp_VLoad q ctx _ _ cd
      metadata.mdOutgoingKey_notIntPtr $$ [$Pctx $Hctx $Hf $Hk $Hv]
    ihave #Hqi := _root_.Perennial.context.isContext_innerCancelCtx _ _ $$ Hq
    icases Hq with #Hqc
    try wp_auto
    -- the new value: `ctx`'s map, the rows and `[k, v]`
    have hrs : ([∗list] i ↦ sl ∈ rsl, sl ↦*□ ((rows ++ [[k, v]]).getD i [])) =
        ([∗list] i ↦ sl ∈ rsl, (sl ↦*□ (rows.getD i []) : IProp GF)) :=
      BigSepL.bigSepL_eq (fun {i x} h => by
        have hi : i < rows.length := by
          rw [← Hrlen]; exact (List.getElem?_eq_some_iff.1 h).1
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi])
    ihave #Hb : metadata.builtRawMDRaw (GF := GF)
        (interface.mkOk google_golang_org.grpc.metadata.rawMD.ty
          #({ md' := r.md', added' := asl } : google_golang_org.grpc.metadata.rawMD))
        (metadata.rawView M (rows ++ [[k, v]])) $$ []
    · unfold metadata.builtRawMDRaw
      iexists M, (rows ++ [[k, v]])
      isplitl []
      · iunfold metadata.rawMDAt
        imodintro
        iexists ({ md' := r.md', added' := asl } : google_golang_org.grpc.metadata.rawMD), ms,
          (rsl ++ [kcv])
        isplitl []; · ipureintro; rfl
        isplitl []; · iexact Hmd
        isplitl []; · ipureintro; exact Hdom
        isplitl []; · iexact Hms
        isplitl []; · iexact Has
        isplitl []; · ipureintro; simp [Hrlen]
        isplitl []
        · iapply BigSepL.bigSepL_snoc.2
          rw [hrs]
          isplitl []; · iexact Hrs
          rw [Hrlen, List.getD_eq_getElem?_getD,
            show (rows ++ [[k, v]])[rows.length]? = some [k, v] by simp]
          simp only [Option.getD_some]
          iexact Hkc
        isplitl []
        · ipureintro
          refine ⟨Hok.1, ?_⟩
          intro row hrow
          rcases List.mem_append.1 hrow with hrow | hrow
          · exact Hok.2 row hrow
          · simp only [List.mem_singleton] at hrow; subst hrow
            refine ⟨by simp, ?_⟩
            intro i hi h0
            have : i = 0 := by simp at hi; omega
            subst this; exact hk
        · ipureintro
          simp only [List.length_append, List.length_singleton] at Hab ⊢; omega
      · ipureintro; rfl
    ihave #Hom' := metadata.outMD_ownKey q ctx _ _ $$ [$Hf $Hk $Hv $Hb]
    rw [metadata.mdAdd_rawView md M rows k v Hview]
    iapply HΦ
    iexists _, cd.Values
    isplitl []; · ipureintro; rfl
    isplitl []; · iexact Hqc
    isplitl []; · iexact Hqi
    isplitl []; · iapply metadata.outgoingCtxOk_of_outMD; iframe Pctx Hom'
    isplitl []; · iapply metadata.outgoingCtxOkC_of_outMD; iexact Hom'
    isplitl []; · iexact Hom'
    iexact Hsl

end proof

end EtcdGrove
end Perennial
