/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeRequest__String.lean` over the method's real body,
`protoimpl.X.MessageStringOf(x)`: the text method of the message's type (`PbModelText`), which the protobuf
model's `Format` calls. (An axiom of an `opaque` body until 2026-12-28: `models/README.md`, "The text format".)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelText
public import Spec.google_golang_org.protobuf.internal.impl.Export__MessageStringOf
public import Net.Proof.models_lab.pbtext.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- What the text reads, from a frozen range request. -/
theorem RangeRequest.textRo_of_roC (l : Loc) (c : EtcdPb.RangeReqC) :
    EtcdPb.rangeReqRoC (GF := GF) l c ⊢ RangeRequest.textRo l := by
  unfold EtcdPb.rangeReqRoC EtcdPb.rangeReqCells EtcdPb.rangeReqFields pbMsg RangeRequest.textRo EtcdPb.pbUfRo
  iintro ⟨%Hl, ⟨%s1, %s2, ⟨#F1, #F2, #F3, #F4, #F5, #F6, #F7, #F8, #F9, #F10, #F11, #F12, #F13⟩, #B1, #B2⟩, ⟨-, #HU, -⟩, %Huf⟩
  isplitl []
  · ipureintro; exact Hl
  isplitl []
  · iexists _, _; iframe F1 B1
  isplitl []
  · iexists _, _; iframe F2 B2
  isplitl []
  · iexists _; iframe F3
  isplitl []
  · iexists _; iframe F4
  isplitl []
  · iexists _; iframe F5
  isplitl []
  · iexists _; iframe F6
  isplitl []
  · iexists _; iframe F7
  isplitl []
  · iexists _; iframe F8
  isplitl []
  · iexists _; iframe F9
  isplitl []
  · iexists _; iframe F10
  isplitl []
  · iexists _; iframe F11
  isplitl []
  · iexists _; iframe F12
  isplitl []
  · iexists _; iframe F13
  iexists _
  iframe HU
  ipureintro
  exact TextWire.wfields_of_ufWire Huf

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem RangeRequest.String.wp_proof
    (wp_MessageStringOf : impl.Export.MessageStringOf.spec (GF := GF) (hG := hG))
    (wp_PbModelText : RangeRequest.PbModelText.spec (GF := GF) (hG := hG)) :
    RangeRequest.String.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType etcdserverpb.RangeRequest.ty)
      google_golang_org.protobuf.encoding.prototext.pbModelText.ty = true := by go_type_set
  intro p o
  wp_start as ⟨-, %rc, #Hm⟩
  ihave #Hro := RangeRequest.textRo_of_roC p _ $$ Hm
  ihave #HX := google_golang_org.protobuf.protoimpl_X_load $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_MessageStringOf _ _ _ _ _ hT (wp_PbModelText p)) $$ [$Hpkg $Hro] as %s -
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
