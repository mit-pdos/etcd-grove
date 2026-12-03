/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChangeSingle__PbModelAppend.lean`: each set field's tag and
value appended (`pbcodec.AppendTag`, `AppendVarint`), in number order, then the unknown fields (frozen
beside the change's invariant, `append`): `ccsEncC`, field by field (`ccsEncC_unfold`). Each append keeps
`b` (`sliceKeep`, chained). As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint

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
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem raftpb.ConfChangeSingle.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChangeSingle.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq c b bs cached
  wp_start as ⟨Hm, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold ccsPtsC at Hm
  icases Hm with ⟨%pt, %pn, %Hl, HT, #HTc, HN, #HNc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  rcases c with ⟨type, nodeId, u⟩
  simp only at Huf ⊢
  -- `Type`
  cases type
  all_goals ihave #HTc' := HTc
  all_goals (iunfold optCell at HTc'; try simp only)
  all_goals first
    | (icases HTc' with %Hpy; subst Hpy; wp_auto)
    | (ihave %Hpy := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpy, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1])
  -- `NodeId`
  all_goals cases nodeId
  all_goals ihave #HNc' := HNc
  all_goals (iunfold optCell at HNc'; try simp only)
  all_goals first
    | (icases HNc' with %Hpn; subst Hpn; wp_auto)
    | (ihave %Hpn := typedPointsto_not_null pn _ _ $$ HNc'
       simp only [decide_eq_false Hpn, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk1])
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, -, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    rw [ccsEncC_unfold]
    simp only [Wire.tag, Wire.FVal.payload, List.append_assoc, List.nil_append]
    iframe
    iapply (ccsPtsC_fold l dq ⟨_, _, _⟩ _ _ Hl) $$ HT HTc HN HNc Hpb

end proof

end EtcdGrove
end Perennial
