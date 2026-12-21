/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeResponse__PbModelMerge.lean`: the type assertion
succeeds, then `PbModelMergeFrom` of the (non-nil) source.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelMerge
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelMergeFrom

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

theorem RangeResponse.PbModelMerge.wp_proof
    (wp_MergeFrom : RangeResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    RangeResponse.PbModelMerge.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hd, #Hro⟩
  ihave %Hn : ⌜src ≠ null⌝ $$ [Hro]
  · iunfold rangeRespRoC at Hro
    icases Hro with ⟨%H, -⟩
    ipureintro; exact H
  wp_auto
  wp_apply +noauto (wp_MergeFrom l c src cs) $$ [Hd] as Hd
  · iframe; iright; iexact Hro
  simp only [Hn, ↓reduceIte]
  wp_auto
  iapply HΦ
  iexact Hd

end proof

end EtcdGrove
end Perennial
