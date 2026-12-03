/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChangeSingle__PbModelMergeFrom.lean`: a nil source returns at
once; otherwise each field set in the source is copied into a fresh cell, and a non-empty source's unknown
fields (frozen beside its invariant) are appended to the destination's: `ccsMergeC`. As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelMergeFrom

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

theorem raftpb.ConfChangeSingle.PbModelMergeFrom.wp_proof :
    raftpb.ConfChangeSingle.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src dq cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold ccsDecSt at Hst
  icases Hst with ⟨%v, Hl, Ht, Hn, Hu, Hucap⟩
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
    · unfold ccsDecSt
      iexists v
      iframe
    · ileft; ipureintro; trivial
  iunfold ccsPtsC at Hm
  icases Hm with ⟨%pt, %pn, %Hsnn, HT, #HTc, HN, #HNc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨type, nodeId, u⟩
  simp only at Huf ⊢
  -- `Type`
  cases type
  all_goals ihave #HTc' := HTc
  all_goals (iunfold optCell at HTc'; try simp only)
  all_goals first
    | (icases HTc' with %Hpy; subst Hpy; wp_auto)
    | (ihave %Hpy := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpy, Bool.not_false]
       wp_auto)
  -- `NodeId`
  all_goals cases nodeId
  all_goals ihave #HNc' := HNc
  all_goals (iunfold optCell at HNc'; try simp only)
  all_goals first
    | (icases HNc' with %Hpn; subst Hpn; wp_auto)
    | (ihave %Hpn := typedPointsto_not_null pn _ _ $$ HNc'
       simp only [decide_eq_false Hpn, Bool.not_false]
       wp_auto)
  -- the unknown fields
  all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged change, the source given back
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    isplitr [HT HN]
    · unfold ccsDecSt
      iexists _
      iframe Hl
      simp only [ccsMergeC, Option.some_or, Option.none_or, PbDec.cellOwn, List.append_nil]
      all_goals (try iframe)
      all_goals (try (ipureintro; assumption))
    · iright
      iapply (ccsPtsC_fold src dq ⟨_, _, _⟩ _ _ Hsnn) $$ HT HTc HN HNc Hpb

end proof

end EtcdGrove
end Perennial
