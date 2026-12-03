/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Entry__PbModelAppend.lean`: each set field's tag
(`pbcodec.AppendTag`) and value (`pbcodec.AppendVarint`; `Data`'s length and bytes,
`pbcodec.AppendBytes`), in number order, then the unknown fields (frozen, a non-atomic load and
`append`): `entryEncC` (`entryEncC_unfold`). As `walpb.Record`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelAppend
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

theorem raftpb.Entry.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG)) :
    raftpb.Entry.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l c b bs cached
  wp_start as ⟨#Hro, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold entRoC at Hro
  icases Hro with ⟨%pt, %pi, %pty, %ds, %Hl, #HT, #HTc, #HI, #HIc, #HY, #HYc, #HD, #HDc, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  rcases c with ⟨term, index, type, data, u⟩
  simp only at Huf ⊢
  -- `Type`
  cases type
  all_goals (iunfold optCell at HYc; simp only)
  all_goals first
    | (icases HYc with %Hpy; subst Hpy; wp_auto)
    | (ihave %Hpy := typedPointsto_not_null pty _ _ $$ HYc
       simp only [decide_eq_false Hpy, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1])
  -- `Term`
  all_goals cases term
  all_goals (iunfold optCell at HTc; simp only)
  all_goals first
    | (icases HTc with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk1])
  -- `Index`
  all_goals cases index
  all_goals (iunfold optCell at HIc; simp only)
  all_goals first
    | (icases HIc with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b6 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b6 Hwf.1 $$ [$Hk $Hk1])
  -- `Data`
  all_goals cases data
  all_goals (iunfold bytesC at HDc; simp only)
  all_goals first
    | (icases HDc with %Hds; subst Hds; wp_auto)
    | (icases HDc with ⟨%Hds, #Hd⟩
       simp only [decide_eq_false Hds, Bool.not_false]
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
    rw [entryEncC_unfold]
    simp only [Wire.tag, Wire.FVal.payload, List.append_assoc, List.nil_append]
    iframe

end proof

end EtcdGrove
end Perennial
