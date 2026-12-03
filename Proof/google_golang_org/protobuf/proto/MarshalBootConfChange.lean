/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalBootConfChange.lean`, over the protobuf model's
code (#37 stage S3d; until 2026-12-03 the trust boundary, an axiom): the bootstrap conf change is one at
its content `bootCC m` (`Type` and `NodeId` set, `Id` unset, `Context` absent when empty, no unknown
fields: `bootConfChange_cc1PtsC`), whose `Marshal` gives its encoding (`proto.wp_MarshalCC1`), which is
`ccBootWire` at `Type = AddNode` (`bootCC_enc`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalBootConfChange
public import Proof.google_golang_org.protobuf.proto.MarshalConfChangeLemma

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem proto.MarshalBootConfChange.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_growcap : proto.growcap.spec (GF := GF) (hG := hG))
    (wp_Size : raftpb.ConfChange.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.ConfChange.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.ConfChange.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.ConfChange.PbModelIsNil.spec (GF := GF) (hG := hG)) :
    proto.MarshalBootConfChange.spec (GF := GF) (hG := hG) := by
  intro p dq m hty
  iintro %Φ ⟨#Hpkg, Hb⟩ HΦ
  ihave Hc := bootConfChange_cc1PtsC p dq m $$ Hb
  iapply (proto.wp_MarshalCC1 wp_modelOf wp_growcap wp_Size wp_Append wp_IsInit wp_IsNil p dq _)
    $$ [Hc]
  · iframe; iexact Hpkg
  inext
  iintro %d ⟨Hc, Hd⟩
  iapply HΦ
  ihave Hb := cc1PtsC_bootConfChange p dq m $$ Hc
  rw [bootCC_enc m hty] at *
  iframe

end proof

end EtcdGrove
end Perennial
