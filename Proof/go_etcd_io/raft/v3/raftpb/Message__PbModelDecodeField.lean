/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Message__PbModelDecodeField.lean`: `msgDecodeField_core`
(`PbMsgDecCore.lean`, each field's branch), over `PbModelDecode`'s triple, which its spec gives
(`msgDecodeT_of_spec`): the two methods are mutually recursive through `Responses`.
-/
module

public import Proof.go_etcd_io.raft.v3.PbMsgDecCore

@[expose] public section

set_option linter.iris.style.nameCheck false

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

set_option goose.wp.extras true

theorem raftpb.Message.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytes : models_lab.pbcodec.CopyBytes.spec (GF := GF) (hG := hG))
    (wp_entDecode : raftpb.Entry.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_snapDecode : raftpb.Snapshot.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_msgDecode : raftpb.Message.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    raftpb.Message.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hlen
  iintro %Φ ⟨Hst, Hb⟩ HΦ
  ihave #IH := msgDecodeT_of_spec wp_msgDecode
  iapply (msgDecodeField_core wp_ConsumeVarint wp_ConsumeBytes wp_CopyBytes wp_entDecode wp_snapDecode wp_SkipField wp_AppendTag l c b dq bs num typ depth hnum htyp hlen) $$ %Φ [Hst Hb] HΦ
  iframe Hst Hb
  iexact IH

end proof

end EtcdGrove
end Perennial
