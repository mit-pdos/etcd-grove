/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/PutRequest__PbModelMergeFrom.lean`: each non-zero
field of the frozen `src` stored (a `bytes` field as `append([]byte{}, …)`), then `src`'s unknown fields
appended; `putReqMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem PutRequest.PbModelMergeFrom.wp_proof :
    PutRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold putReqDecSt at Hst
  icases Hst with ⟨%v, Hl, Hk, Hv, %Hs, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold putReqDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold putReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold putReqCells at Hc
  icases Hc with ⟨%ks, %vs, #Hf, #Hks, #Hvs⟩
  iunfold putReqFields at Hf
  icases Hf with ⟨#HK, #HV, #HL, #HP, #HI, #HJ⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hks
  ihave %Hvl := ownSlice_len _ _ _ $$ Hvs
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  have hkz : cs.key = [] ↔ ¬ sint.Z (W64 0) < sint.Z ks.len := by
    constructor
    · intro h; rw [h] at Hkl; simp at Hkl; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  have hvz : cs.value = [] ↔ ¬ sint.Z (W64 0) < sint.Z vs.len := by
    constructor
    · intro h; rw [h] at Hvl; simp at Hvl; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  rcases cs with ⟨k, vv, x, b1, b2, b3, u⟩
  simp only at hkz hvz Hkl Hvl Hul Huf ⊢
  -- `Key`, `Value`: a copy, iff non-empty
  wp_if_destruct
  all_goals (try (wp_apply (wp_slice_literal_nonnull (V := w8) [])
                  isplitr
                  · ipureintro; rfl
                  iintro %p %Hp ⟨Hsl, Hslc⟩
                  wp_auto
                  wp_apply wp_slice_append $$ [$Hsl $Hslc $Hks] as %d' ⟨Hk', -, -⟩
                  iclear Hk
                  try wp_auto))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_slice_literal_nonnull (V := w8) [])
                  isplitr
                  · ipureintro; rfl
                  iintro %p2 %Hp2 ⟨Hsl2, Hslc2⟩
                  wp_auto
                  wp_apply wp_slice_append $$ [$Hsl2 $Hslc2 $Hvs] as %d2 ⟨Hv', -, -⟩
                  iclear Hv
                  try wp_auto))
  -- the scalars, iff non-zero
  all_goals wp_if_destruct
  all_goals wp_if_destruct
  all_goals wp_if_destruct
  all_goals wp_if_destruct
  -- the unknown fields
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged message
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold putReqDecSt putReqMergeC
    iexists _
    iframe Hl
    simp only [List.append_nil, List.nil_append]
    first
      | (have hkne : ¬ k = [] := fun h => hkz.mp h (by assumption)
         simp only [hkne, ite_false])
      | (have hke : k = [] := hkz.mpr (by assumption)
         simp only [hke, ite_true])
    first
      | (have hvne : ¬ vv = [] := fun h => hvz.mp h (by assumption)
         simp only [hvne, ite_false])
      | (have hve : vv = [] := hvz.mpr (by assumption)
         simp only [hve, ite_true])
    first
      | (have hx : ¬ x = 0 := by assumption
         rw [if_neg hx])
      | (simp only [show (W64 0 : w64) = 0 from rfl, ite_true])
    iframe
    ipureintro
    simp_all

end proof

end EtcdGrove
end Perennial
