/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Record__PbModelMergeFrom.lean`: field
by field (`Type`, `Crc`: a fresh cell holding the source's value; `Data`: `append([]byte{}, ...)`, not
nil even when empty; the unknown fields appended when there are any), the record after each step
holding the corresponding prefix of `WalEnc.recMergeC c cs`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelMergeFrom.wp_proof :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold recDecSt at Hst
  icases Hst with ⟨%v, Hl, Ht, Hc, Hd, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold recDecSt
    iexists v
    iframe
  iunfold recRoC at Hro
  iunfold recPtsCC at Hro
  icases Hro with ⟨%pt, %pc, %ds, %Hsnn, #HT, #HTc, #HC, #HCc, #HD, #HDc, #Hhid⟩
  iunfold recHidden at Hhid
  icases Hhid with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨typ, crc, data, u⟩
  simp only at Huf ⊢
  -- `Type`
  cases typ
  all_goals (iunfold recCell at HTc; simp only)
  all_goals first
    | (icases HTc with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto)
  -- `Crc`
  all_goals cases crc
  all_goals (iunfold recCell at HCc; simp only)
  all_goals first
    | (icases HCc with %Hpc; subst Hpc; wp_auto)
    | (ihave %Hpc := typedPointsto_not_null pc _ _ $$ HCc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto)
  -- `Data`
  all_goals cases data
  all_goals (iunfold recBytes at HDc; simp only)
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
  -- the merged record
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold recDecSt
    iexists _
    iframe Hl
    simp only [recMergeC, Option.some_or, Option.none_or, recCellOwn, recBytesOwn, List.append_nil]
  all_goals (try iframe)
  all_goals (try (ipureintro; assumption))

end proof

end EtcdGrove
end Perennial
