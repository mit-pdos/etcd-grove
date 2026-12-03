/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelMergeFrom.lean`: a nil source returns at once;
otherwise each non-nil list of the source is appended to the destination's (`append`, the destination's
list owned with its capacity; a nil list is empty), `AutoLeave` copied into a fresh cell if set, and a
non-empty source's unknown fields appended: `csMergeC`. As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelMergeFrom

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

/-- A nil slice holds the empty list. -/
theorem nil_ownSlice_empty {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (dq : DFrac)
    (xs : List V) : (slice.nil ↦*{dq} xs : IProp GF) ⊢ ⌜xs = []⌝ := by
  iintro H
  ihave %Hl := ownSlice_len _ _ _ $$ H
  ipureintro
  apply List.eq_nil_of_length_eq_zero
  rw [Hl.1]; rfl

set_option maxHeartbeats 1000000 in
theorem raftpb.ConfState.PbModelMergeFrom.wp_proof :
    raftpb.ConfState.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src dq cs al
  wp_start as ⟨Hst, Hsrc⟩
  iunfold csDecSt at Hst
  icases Hst with ⟨%v, Hl, Hdv, Hdvc, Hdl, Hdlc, Hdo, Hdoc, Hdn, Hdnc, Hda, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | Hm)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    isplitl
    · unfold csDecSt
      iexists v
      iframe
    · ileft; ipureintro; trivial
  iunfold csPtsCC at Hm
  icases Hm with ⟨%sv, %sl, %so, %sn, %pa, %Hsnn, HV, Hsv, HL, Hsl, HO, Hso, HN, Hsn, HA, #HAc,
    %Hal, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨voters, learners, votersOutgoing, learnersNext, autoLeave, u⟩
  simp only at Huf Hal ⊢
  -- `Voters`
  by_cases hsv : sv = slice.nil
  all_goals first
    | (subst hsv
       ihave %h := nil_ownSlice_empty _ _ $$ Hsv
       subst h
       wp_auto)
    | (simp only [decide_eq_false hsv]
       wp_auto
       wp_apply wp_slice_append $$ [$Hdv $Hdvc $Hsv] as %v1 ⟨Hdv, Hdvc, Hsv⟩)
  -- `Learners`
  all_goals by_cases hsl : sl = slice.nil
  all_goals first
    | (subst hsl
       ihave %h := nil_ownSlice_empty _ _ $$ Hsl
       subst h
       wp_auto)
    | (simp only [decide_eq_false hsl]
       wp_auto
       wp_apply wp_slice_append $$ [$Hdl $Hdlc $Hsl] as %v2 ⟨Hdl, Hdlc, Hsl⟩)
  -- `VotersOutgoing`
  all_goals by_cases hso : so = slice.nil
  all_goals first
    | (subst hso
       ihave %h := nil_ownSlice_empty _ _ $$ Hso
       subst h
       wp_auto)
    | (simp only [decide_eq_false hso]
       wp_auto
       wp_apply wp_slice_append $$ [$Hdo $Hdoc $Hso] as %v3 ⟨Hdo, Hdoc, Hso⟩)
  -- `LearnersNext`
  all_goals by_cases hsn : sn = slice.nil
  all_goals first
    | (subst hsn
       ihave %h := nil_ownSlice_empty _ _ $$ Hsn
       subst h
       wp_auto)
    | (simp only [decide_eq_false hsn]
       wp_auto
       wp_apply wp_slice_append $$ [$Hdn $Hdnc $Hsn] as %v4 ⟨Hdn, Hdnc, Hsn⟩)
  -- `AutoLeave`
  all_goals cases autoLeave
  all_goals ihave #HAc' := HAc
  all_goals (iunfold optCell at HAc'; try simp only)
  all_goals first
    | (icases HAc' with %Hpa; subst Hpa; wp_auto)
    | (ihave %Hpa := typedPointsto_not_null pa _ _ $$ HAc'
       simp only [decide_eq_false Hpa, Bool.not_false]
       wp_auto)
  -- the unknown fields
  all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged conf state, the source given back
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    isplitr [HV Hsv HL Hsl HO Hso HN Hsn HA]
    · unfold csDecSt
      iexists _
      iframe Hl
      simp only [csMergeC, Option.some_or, Option.none_or, PbDec.cellOwn, List.append_nil]
      all_goals (try iframe)
      all_goals (try (ipureintro; assumption))
    · iright
      iapply (csPtsCC_fold src dq ⟨_, _, _, _, _, _⟩ al _ _ _ _ _ Hsnn Hal) $$ HV Hsv HL Hsl HO Hso HN
        Hsn HA HAc Hpb

end proof

end EtcdGrove
end Perennial
