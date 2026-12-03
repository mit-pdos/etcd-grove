/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalConfChangeV2.lean`, over the protobuf model's code
(#37 S5, 2026-12-03, helper pb37-h-cc2; until then the trust boundary, an axiom, false without its size
premise): the conf change at its content (`ccPtsCC`) is one at some presence (`ccPtsCC_cc2PtsC`), below
`2^63` under the premise (`cc2Size_lt`), whose `Marshal` gives its encoding (`proto.wp_MarshalCC2`,
`MarshalConfChangeV2Lemma.lean`); that decodes back to the content (`ccDecodeV2_encC`, its unknown fields and
each change's as the decoder leaves them and its `Context` a slice's: `cc2PtsC_wf`), and its length is at most
`ccLenMax` (`cc2EncC_le`, every field counted present).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalConfChangeV2
public import Proof.google_golang_org.protobuf.proto.MarshalConfChangeV2Lemma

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

theorem proto.MarshalConfChangeV2.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_growcap : proto.growcap.spec (GF := GF) (hG := hG))
    (wp_Size : raftpb.ConfChangeV2.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.ConfChangeV2.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.ConfChangeV2.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.ConfChangeV2.PbModelIsNil.spec (GF := GF) (hG := hG)) :
    proto.MarshalConfChangeV2.spec (GF := GF) (hG := hG) := by
  intro p dq t chs ctx uf hsz
  iintro %Φ ⟨#Hpkg, Hcc⟩ HΦ
  ihave ⟨%c, Hc, %hc⟩ := ccPtsCC_cc2PtsC p dq t chs ctx uf $$ Hcc
  obtain ⟨ht, hch, hctx, hu⟩ := hc
  subst ht hch hctx hu
  ihave %hw := cc2PtsC_wf p dq c $$ Hc
  have hs : cc2Size c < 2 ^ 63 := cc2Size_lt c hsz
  have hk : ∀ ch ∈ c.changes, (ccsEncC ch).length < 2 ^ 64 := fun ch h => by
    rw [ccsEncC_length]; have := ccsSize_le_cc2Size c ch h; omega
  iapply (proto.wp_MarshalCC2 wp_modelOf wp_growcap wp_Size wp_Append wp_IsInit wp_IsNil p dq c hs)
    $$ [Hc]
  · iframe; iexact Hpkg
  inext
  iintro %d ⟨Hc, Hd⟩
  iapply HΦ
  ihave Hcc := cc2PtsC_ccPtsCC p dq c $$ Hc
  iframe
  ipureintro
  refine ⟨?_, fun _ => cc2EncC_le c⟩
  rw [ccDecodeV2_encC c hw.1 hw.2.1 hw.2.2 hk]
  simp [cc2Model, List.map_map, Function.comp_def]

end proof

end EtcdGrove
end Perennial
