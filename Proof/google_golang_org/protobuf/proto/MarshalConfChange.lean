/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalConfChange.lean`, over the protobuf model's code
(#37 stage S3d; until 2026-12-03 the trust boundary, an axiom): the conf change at its content
(`ccPtsCC`) is one at some presence (`ccPtsCC_cc1PtsC`), whose `Marshal` gives its encoding
(`proto.wp_MarshalCC1`, `MarshalConfChangeLemma.lean`); that decodes back to the content
(`ccDecodeV1_enc`, its unknown fields as the decoder leaves them and its `Context` a slice's:
`cc1PtsC_wf`), and its length is at most `ccLenMax` (`cc1EncC_le`, every field counted present).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalConfChange
public import Proof.google_golang_org.protobuf.proto.MarshalConfChangeLemma

@[expose] public section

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

theorem proto.MarshalConfChange.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_growcap : proto.growcap.spec (GF := GF) (hG := hG))
    (wp_Size : raftpb.ConfChange.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.ConfChange.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.ConfChange.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.ConfChange.PbModelIsNil.spec (GF := GF) (hG := hG)) :
    proto.MarshalConfChange.spec (GF := GF) (hG := hG) := by
  intro p dq m uf
  iintro %Φ ⟨#Hpkg, Hcc⟩ HΦ
  ihave ⟨%c, Hc, %hc⟩ := ccPtsCC_cc1PtsC p dq m uf $$ Hcc
  obtain ⟨rfl, rfl⟩ := hc
  ihave %hw := cc1PtsC_wf p dq c $$ Hc
  iapply (proto.wp_MarshalCC1 wp_modelOf wp_growcap wp_Size wp_Append wp_IsInit wp_IsNil p dq c)
    $$ [Hc]
  · iframe; iexact Hpkg
  inext
  iintro %d ⟨Hc, Hd⟩
  iapply HΦ
  ihave Hcc := cc1PtsC_ccPtsCC p dq c $$ Hc
  iframe
  ipureintro
  refine ⟨?_, fun _ => cc1EncC_le c⟩
  unfold cc1EncC
  rw [ccDecodeV1_enc _ _ _ _ _ hw.1 hw.2]
  rfl

end proof

end EtcdGrove
end Perennial
