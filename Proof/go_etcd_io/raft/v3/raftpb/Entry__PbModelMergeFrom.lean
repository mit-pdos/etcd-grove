/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Entry__PbModelMergeFrom.lean`: field by field (`Type`,
`Term`, `Index`: a fresh cell holding the source's value; `Data`: `append([]byte{}, ...)`, not nil even
when empty; the source's unknown fields, frozen, appended when there are any), the entry after each
step holding the corresponding prefix of `entMergeC c cs`. As `walpb.Record`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

theorem raftpb.Entry.PbModelMergeFrom.wp_proof :
    raftpb.Entry.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold entDecSt at Hst
  icases Hst with ⟨%v, Hl, Ht, Hi, Hy, Hd, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold entDecSt
    iexists v
    iframe
  iunfold entRoC at Hro
  icases Hro with ⟨%pt, %pi, %pty, %ds, %Hsnn, #HT, #HTc, #HI, #HIc, #HY, #HYc, #HD, #HDc, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨term, index, type, data, u⟩
  simp only at Huf ⊢
  -- `Type`
  cases type
  all_goals (iunfold optCell at HYc; simp only)
  all_goals first
    | (icases HYc with %Hpy; subst Hpy; wp_auto)
    | (ihave %Hpy := typedPointsto_not_null pty _ _ $$ HYc
       simp only [decide_eq_false Hpy, Bool.not_false]
       wp_auto)
  -- `Term`
  all_goals cases term
  all_goals (iunfold optCell at HTc; simp only)
  all_goals first
    | (icases HTc with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto)
  -- `Index`
  all_goals cases index
  all_goals (iunfold optCell at HIc; simp only)
  all_goals first
    | (icases HIc with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto)
  -- `Data`
  all_goals cases data
  all_goals (iunfold bytesC at HDc; simp only)
  all_goals first
    | (icases HDc with %Hds; subst Hds; wp_auto)
    | (icases HDc with ⟨%Hds, #Hdsb⟩
       simp only [decide_eq_false Hds, Bool.not_false]
       wp_auto
       wp_apply (wp_slice_literal_nonnull (V := w8) [])
       isplitr
       · ipureintro; rfl
       iintro %p %Hp ⟨Hsl, Hslc⟩
       wp_auto
       rename_i bs
       ihave %Hdl := ownSlice_len _ _ _ $$ Hdsb
       rcases Classical.em (bs = []) with hb | hb
       all_goals first
         | (subst hb
            have hdl0 : ds.len = W64 0 := by simp at Hdl; word
            have hsz : (W64 (go.arrayLiteralSize ([] : List keyed_element)) : w64) = W64 0 := rfl
            rw [hsz] at *
            wp_bind
            iapply (wp_slice_append_fits (V := w8) (slice.mk p (W64 0) (W64 0)) ds _
              ⟨show 0 ≤ sint.Z (W64 0) by decide, by rw [hdl0]; decide⟩
              (by rw [hdl0]; show sint.Z (W64 0) + sint.Z (W64 0) ≤ sint.Z (W64 0); decide))
            wp_apply (wp_slice_copy_of_len_zero (V := w8) _ ds hdl0)
            isplitr
            · ipureintro; exact isPanic_intoVal _
            imodintro
            wp_auto
            rw [hdl0]
            have hptr : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).ptr = p := by
              simp only [slice.slice, sliceIndexRef]
              rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
            have hSl : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).len = W64 0 := by
              simp only [slice.slice]; decide
            have hSc : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).cap = W64 0 := by
              simp only [slice.slice]; decide
            have hdnn : slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0) ≠ slice.nil := by
              intro e; apply Hp; rw [← hptr, e]; rfl
            ihave Hd' : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0) ↦* ([] : List w8))
              $$ []
            · iapply ownSlice_empty (V := w8) (DFrac.own 1) _ (by rw [hSl]; rfl) (by rw [hSc]; decide)
              rw [hptr]
              iapply array_empty _ _ Hp
            ihave Hdcap : ownSliceCap w8 (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0))
              (DFrac.own 1) $$ []
            · iapply ownSliceCap_empty (V := w8) _ (by rw [hSl, hSc]) (by rw [hSl]; decide))
         | (wp_apply wp_slice_append $$ [$Hsl $Hslc $Hdsb] as %d' ⟨Hd', Hdcap, -⟩
            ihave %Hdl' := ownSlice_len _ _ _ $$ Hd'
            have hdnn : d' ≠ slice.nil := by
              intro e; apply hb
              apply List.eq_nil_of_length_eq_zero
              have h1 := Hdl'.1
              rw [e, List.nil_append] at h1
              rw [h1]; rfl))
  -- the unknown fields
  all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged entry
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold entDecSt
    iexists _
    iframe Hl
    simp only [entMergeC, Option.some_or, Option.none_or, PbDec.cellOwn, PbDec.bytesOwn,
      List.append_nil]
  all_goals (try iframe)
  all_goals (try (ipureintro; assumption))

end proof

end EtcdGrove
end Perennial
