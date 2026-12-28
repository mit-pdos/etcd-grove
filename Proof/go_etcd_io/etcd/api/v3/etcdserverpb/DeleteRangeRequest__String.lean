/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DeleteRangeRequest__String.lean` over the method's real body, as
`RangeRequest__String.lean`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelText
public import Spec.google_golang_org.protobuf.internal.impl.Export__MessageStringOf
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.RedactOfRoC

@[expose] public section

set_option linter.unusedSectionVars false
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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem DeleteRangeRequest.String.wp_proof
    (wp_MessageStringOf : impl.Export.MessageStringOf.spec (GF := GF) (hG := hG))
    (wp_PbModelText : DeleteRangeRequest.PbModelText.spec (GF := GF) (hG := hG)) :
    DeleteRangeRequest.String.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty)
      google_golang_org.protobuf.encoding.prototext.pbModelText.ty = true := by go_type_set
  intro p
  wp_start as ⟨%rc, #Hm⟩
  ihave #Hro : DeleteRangeRequest.textRo (GF := GF) p $$ []
  · unfold DeleteRangeRequest.textRo
    iexists _
    iapply delRangeReqRoC_text p rc $$ Hm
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
