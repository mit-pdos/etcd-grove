/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__String.lean` over the method's real body,
`protoimpl.X.MessageStringOf(x)`: the text method of the conf state's type (`PbModelText`), which the protobuf
model's `Format` calls. (An axiom of an `opaque` body until 2026-12-28: `models/README.md`, "The text format".)
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__String
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelText
public import Spec.google_golang_org.protobuf.internal.impl.Export__MessageStringOf

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

set_option goose.wp.extras true

theorem raftpb.ConfState.String.wp_proof
    (wp_MessageStringOf : impl.Export.MessageStringOf.spec (GF := GF) (hG := hG))
    (wp_PbModelText : raftpb.ConfState.PbModelText.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.String.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.ConfState.ty)
      google_golang_org.protobuf.encoding.prototext.pbModelText.ty = true := by go_type_set
  intro p dq o
  wp_start as Hcs
  ihave #HX := google_golang_org.protobuf.protoimpl_X_load $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_MessageStringOf _ _ _ _ _ hT (wp_PbModelText p dq o)) $$ [$Hpkg $Hcs] as %s Hcs
  try wp_auto
  iapply HΦ $$ Hcs

end proof

end EtcdGrove
end Perennial
