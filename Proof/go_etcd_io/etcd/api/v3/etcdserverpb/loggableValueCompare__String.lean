/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/loggableValueCompare__String.lean`: the model of `CompactTextString` calls the type's compact text method.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggableValueCompare__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggableValueCompare__PbModelCompactText
public import Spec.github_com.golang.protobuf.proto.CompactTextString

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem loggableValueCompare.String.wp_proof
    (wp_CompactTextString : proto.CompactTextString.spec (GF := GF) (hG := hG))
    (wp_PbModelCompactText : loggableValueCompare.PbModelCompactText.spec (GF := GF) (hG := hG)) :
    loggableValueCompare.String.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType etcdserverpb.loggableValueCompare.ty)
      github_com.golang.protobuf.proto.pbModelCompactText.ty = true := by go_type_set
  intro l k
  wp_start as #Hro
  wp_auto
  wp_apply (wp_CompactTextString _ _ _ _ hT (wp_PbModelCompactText l k)) $$ [$Hpkg $Hro] as %s %Hs
  try wp_auto
  iapply HΦ
  ipureintro; exact Hs

end proof

end EtcdGrove
end Perennial
