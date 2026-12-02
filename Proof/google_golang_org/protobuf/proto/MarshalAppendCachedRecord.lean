/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalAppendCachedRecord.lean`, over the protobuf
model's code (#37 stage S3c2; until 2026-12-02 an axiom at the trust boundary): the registration
`pbRecordC_reg` makes the registered pair `pbRecordC`; `MarshalAppend` of a non-nil message is
`o.modelMarshal(b, modelOf(m))` (`proto.modelOfRecord`, `proto.modelMarshalCachedRecord`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedRecord
public import Spec.google_golang_org.protobuf.proto.modelOfRecord
public import Spec.google_golang_org.protobuf.proto.modelMarshalCachedRecord
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

theorem proto.MarshalAppendCachedRecord.wp_proof
    (wp_modelOf : proto.modelOfRecord.spec (GF := GF) (hG := hG))
    (wp_modelMarshal : proto.modelMarshalCachedRecord.spec (GF := GF) (hG := hG)) :
    proto.MarshalAppendCachedRecord.spec (GF := GF) (hG := hG) := by
  intro I hI hty o dq l c b xs _ hs
  rw [hty, pbRecordC_reg] at hI
  cases hI
  simp only [pbRecordC_ty, pbRecordC_roC, pbRecordC_size] at hs ⊢
  wp_start as ⟨Ho, Hro, Hb, Hcap⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_modelOf
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelMarshal l c b xs hs) $$ [$Hro $Hb $Hcap] as %b' ⟨Hb', Hcap', Hk⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
