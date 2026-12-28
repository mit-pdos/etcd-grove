/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AlarmMember__String.lean` over the method's real body,
`protoimpl.X.MessageStringOf(x)`: the text method of the message's type (`PbModelText`), which the protobuf
model's `Format` calls. (An axiom of an `opaque` body until 2026-12-28: `models/README.md`, "The text format".)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelText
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

/-- What the text reads, from a frozen alarm member. -/
theorem AlarmMember.textRo_of_roC (l : Loc) (c : EtcdPb.AlarmMemC) :
    EtcdPb.alarmMemRoC (GF := GF) l c ⊢ AlarmMember.textRo l := by
  unfold EtcdPb.alarmMemRoC EtcdPb.alarmMemCells EtcdPb.alarmMemFields pbMsg AlarmMember.textRo EtcdPb.pbUfRo
  iintro ⟨%Hl, ⟨#F1, #F2⟩, ⟨-, #HU, -⟩, %Huf⟩
  isplitl []
  · ipureintro; exact Hl
  isplitl []
  · iexists _; iframe F1
  isplitl []
  · iexists _; iframe F2
  iexists _
  iframe HU
  ipureintro
  exact TextWire.wfields_of_ufWire Huf

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem AlarmMember.String.wp_proof
    (wp_MessageStringOf : impl.Export.MessageStringOf.spec (GF := GF) (hG := hG))
    (wp_PbModelText : AlarmMember.PbModelText.spec (GF := GF) (hG := hG)) :
    AlarmMember.String.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType etcdserverpb.AlarmMember.ty)
      google_golang_org.protobuf.encoding.prototext.pbModelText.ty = true := by go_type_set
  intro p o
  wp_start as #Hm
  ihave #Hro := AlarmMember.textRo_of_roC p _ $$ Hm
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
