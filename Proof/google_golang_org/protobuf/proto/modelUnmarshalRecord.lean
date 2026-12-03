/-
The proof of `Spec/google_golang_org/protobuf/proto/modelUnmarshalRecord.lean`: the default options
skip the stuck branch; `modelOf` returns the record (`proto.modelOfRecord`), whose `PbModelUnmarshal`
gives the post.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelUnmarshalRecord
public import GeneratedProof.google_golang_org.protobuf.proto
public import Spec.google_golang_org.protobuf.proto.modelOfRecord
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelUnmarshal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

theorem proto.modelUnmarshalRecord.wp_proof
    (wp_modelOf : proto.modelOfRecord.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelUnmarshal.spec
      (GF := GF) (hG := hG)) :
    proto.modelUnmarshalRecord.spec (GF := GF) (hG := hG) := by
  intro o l v b dq bs hM hA hD hR hN hL
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  iStructNamed o
  simp only [hM]
  wp_auto
  simp only [hA, hD, hR, hN]
  wp_auto
  rcases hL with h | h <;> simp only [h, decide_true, Bool.not_true] <;> wp_auto
  all_goals
    wp_apply wp_modelOf
    wp_apply wp_Unmarshal $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
