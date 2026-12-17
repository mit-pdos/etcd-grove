/- Proof for the singleton token metadata map. -/
module

public import Spec.google_golang_org.grpc.metadata.New
public import Spec.strings.ToLower

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode google_golang_org.grpc

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

theorem metadata.New.wp_proof
    (wp_ToLower : strings.ToLower.spec (GF := GF) (hG := hG)) :
    metadata.New.spec (GF := GF) (hG := hG) := by
  intro mp t
  wp_start as Hm
  haveI : go.NotInterface (go.GoType.MapType go.string (go.GoType.SliceType go.string)) :=
    ⟨trivial⟩
  wp_auto
  wp_apply wp_map_len $$ [$Hm] as Hm
  wp_apply (wp_map_make2 (K := GoString) (V := GoSlice) _ go.string (go.GoType.SliceType go.string))
    as %out Hout
  (try wp_auto)
  let f := fun k : GoString => if k = go!"token" then some [t] else none
  -- One iteration inserts the lower-case key with its singleton value slice.
  wp_apply (wp_map_for_range (K := GoString) (V := GoString) (fun _ (j : Int) => iprop(
      ∃ (kv v : GoString),
      k_ptr ↦ kv ∗ val_ptr ↦ v ∗ md_ptr ↦ out ∗
      ((⌜j = 0⌝ ∗ out ↦$ (∅ : GMap GoString GoSlice)) ∨
       (⌜j = 1⌝ ∗ ∃ (sl : GoSlice), out ↦$ ({[go!"token" := sl]} : GMap GoString GoSlice) ∗ sl ↦* [t]))))) $$ Hm
  iintro %keys %Hkeys
  obtain ⟨-, Hsize, -⟩ := Hkeys
  rw [GMap.map_size_singleton] at Hsize
  isplitl [Hout k val md]
  · iexists _, _
    iframe k val md
    ileft; iframe Hout; ipureintro; rfl
  isplitr
  · imodintro
    iintro %j %key %v ⟨%Hkj, %Hlook⟩ ⟨%kv, %vv, k, val, md, Hstate⟩
    rw [GMap.lookup_singleton_Some] at Hlook
    obtain ⟨rfl, rfl⟩ := Hlook
    icases Hstate with (⟨%hj, Hout⟩ | ⟨%hj, -⟩)
    rotate_left
    · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp Hkj
      omega
    subst j
    wp_auto
    wp_apply (wp_ToLower go!"token") as %r %hr
    have hr' := (hr go!"token" (by decide)).2 (by decide)
    subst r
    wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) out
      (∅ : GMap GoString GoSlice) go!"token" (DFrac.own 1)) $$ Hout as Hout
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoString) [t]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    ihave Hnil := ownSlice_nil (GF := GF) (V := GoString) (DFrac.own 1)
    ihave Hcap := ownSliceCap_nil (GF := GF) (V := GoString)
    wp_apply (wp_slice_append slice.nil ([] : List GoString) _ [t] (DFrac.own 1))
      $$ [Hnil Hcap Hlit] as %sl ⟨Hsl, -, -⟩
    · iframe Hlit; isplitr
      · iexact Hnil
      iexact Hcap
    (try wp_auto)
    wp_apply (wp_mapInsert go.string out ∅ go!"token" sl) $$ Hout as Hout
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · itrivial
    iexists go!"token", t
    iframe k val md
    iright
    isplitr
    · ipureintro; rfl
    iexists sl
    isplitl [Hout]
    · iExactEq Hout; rfl
    iExactEq Hsl; rfl
  · iintro ⟨%kv, %vv, k, val, md, Hstate⟩ -
    icases Hstate with (⟨%h, -⟩ | ⟨-, %sl, Hout, Hsl⟩)
    · rw [GMap.map_size_singleton] at h; omega
    ipersist Hout
    ipersist Hsl
    wp_auto
    iapply HΦ
    unfold metadata.transportMDRaw
    imodintro
    iexists out, ({[go!"token" := sl]} : GMap GoString GoSlice)
    isplitr
    · ipureintro; rfl
    iframe Hout
    isplitr
    · ipureintro
      intro key
      by_cases hk : key = go!"token"
      · subst key; rw [GMap.lookup_singleton]; simp
      rw [GMap.lookup_singleton_ne sl (Ne.symm hk)]
      simp [hk]
    isplitr
    · ihave Honly := (BigSepM.bigSepM_singleton (M := GMap GoString) (i := go!"token") (x := sl)
        (Φ := fun k s => iprop(s ↦*□ ((f k).getD [])))).2 $$ [Hsl]
      · simp only [f, ↓reduceIte, Option.getD_some]
        iexact Hsl
      iExactEq Honly; rfl
    ipureintro
    intro key vs h
    dsimp only at h
    split at h
    · subst key
      cases h
      exact ⟨show strings.lowerWord go!"token" by decide, by simp⟩
    contradiction

end Perennial.EtcdGrove
