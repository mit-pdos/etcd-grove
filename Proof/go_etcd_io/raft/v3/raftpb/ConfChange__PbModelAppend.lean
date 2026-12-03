/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChange__PbModelAppend.lean`: each set field's tag and
value appended (`pbcodec.AppendTag`, `AppendVarint`, `AppendBytes`), in number order, then the unknown fields (frozen
beside the conf change's invariant, `append`): `cc1EncC`, field by field (`cc1EncC_unfold`). Each append keeps
`b` (`sliceKeep`, chained). As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes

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

theorem raftpb.ConfChange.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChange.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq c b bs cached
  wp_start as ⟨Hm, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold cc1PtsC at Hm
  icases Hm with ⟨%pi, %pt, %pn, %cs, %Hl, HI, #HIc, HT, #HTc, HN, #HNc, HC, #HCc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  rcases c with ⟨id, type, nodeId, context, u⟩
  simp only at Huf ⊢
  -- `Id`
  all_goals cases id
  all_goals ihave #HIc' := HIc
  all_goals (iunfold optCell at HIc'; try simp only)
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1])
  -- `Type`
  all_goals cases type
  all_goals ihave #HTc' := HTc
  all_goals (iunfold optCell at HTc'; try simp only)
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk1])
  -- `NodeId`
  all_goals cases nodeId
  all_goals ihave #HNc' := HNc
  all_goals (iunfold optCell at HNc'; try simp only)
  all_goals first
    | (icases HNc' with %Hpn; subst Hpn; wp_auto)
    | (ihave %Hpn := typedPointsto_not_null pn _ _ $$ HNc'
       simp only [decide_eq_false Hpn, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b6 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b6 Hwf.1 $$ [$Hk $Hk1])
  -- `Context`
  all_goals cases context
  all_goals ihave #HCc' := HCc
  all_goals (iunfold bytesC at HCc'; try simp only)
  all_goals first
    | (icases HCc' with %Hcs; subst Hcs; wp_auto)
    | (icases HCc' with ⟨%Hcs, #Hd⟩
       simp only [decide_eq_false Hcs, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b7 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendBytes $$ [$Hb $Hcap $Hd] as %b8 ⟨Hb, Hcap, -, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b8 Hwf.1 $$ [$Hk $Hk1])
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, -, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    rw [cc1EncC_unfold]
    simp only [Wire.tag, Wire.FVal.payload, List.append_assoc, List.nil_append]
    iframe
    iapply (cc1PtsC_fold l dq ⟨_, _, _, _, _⟩ _ _ _ _ Hl) $$ HI HIc HT HTc HN HNc HC HCc Hpb

end proof

end EtcdGrove
end Perennial
