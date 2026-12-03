/-
The proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasepb/Lease__PbModelAppend.lean`: each non-zero
field's tag (`pbcodec.AppendTag`) and value (`pbcodec.AppendVarint`), in number order, then the unknown
fields (nil: nothing): `lease.leaseEnc`. As `raftpb.HardState`'s, the message owned.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.Lease__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

theorem leasepb.Lease.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG)) :
    leasepb.Lease.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l q v b bs cached Huf
  wp_start as ⟨Hl, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hnn⟩
  iStructNamed Hl
  wp_auto
  simp only [decide_eq_false Hnn]
  wp_auto
  -- `ID`, `TTL`, `RemainingTTL`
  all_goals
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
         ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
         ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
         try wp_auto)
      | skip
  all_goals
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
         ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
         ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
         try wp_auto)
      | skip
  all_goals
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
         ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
         ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
         try wp_auto)
      | skip
  -- the unknown fields (nil), then the result
  all_goals
    rw [Huf]
    ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $Hnil] as %b9 ⟨Hb, Hcap, -, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    simp only [lease.leaseEnc, lease.p3Int64Field_zero, lease.p3Int64Field_ne, *, not_false_eq_true,
      List.append_assoc, List.append_nil, List.nil_append]
    iframe
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    try simp only [*]
    iframe

end proof

end EtcdGrove
end Perennial
