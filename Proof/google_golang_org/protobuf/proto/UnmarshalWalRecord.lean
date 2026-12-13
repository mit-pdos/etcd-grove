/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalWalRecord.lean`, over the protobuf model's
code (#37 stage S3c2; until 2026-12-02 from the trust-boundary `proto.UnmarshalPb.spec` at the
registered `walpb.Record`): `Unmarshal` calls `modelUnmarshal` with the default options
(`proto.modelUnmarshalRecord`, through `modelOf` to `PbModelUnmarshal`). A success decodes the bytes
to the record (`recDecodeC`, whose model is `recDecode`'s: `recDecodeRaw_eq`), the decoded object owned
whole (`recOwnC`) is an `ownRec`; a failure means the bytes are no record's encoding: the encoder's
records (`recOf`) have no unknown fields, so they decode back (`recEncC_ok`, their size below `2^63`
as the input's length is).
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalWalRecord
public import Spec.google_golang_org.protobuf.proto.modelUnmarshalRecord
public import Proof.google_golang_org.protobuf.proto.UnmarshalWalRecordLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

theorem proto.UnmarshalWalRecord.wp_proof
    (wp_mu : proto.modelUnmarshalRecord.spec (GF := GF) (hG := hG)) :
    proto.UnmarshalWalRecord.spec (GF := GF) (hG := hG) := by
  intro b bs dq l
  simp only [pbRecordC_blank]
  wp_start as ⟨Hb, Hl⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_apply (wp_mu _ l _ b dq bs rfl rfl rfl rfl rfl (Or.inr rfl)) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
  iapply HΦ
  iframe Hb
  cases hc : recDecodeC bs with
  | none =>
    icases Hr with ⟨%e, %Herr, -⟩
    iright
    ipureintro
    refine ⟨by rw [Herr]; simp [interface.mkOk], recDecodeC_none_uFail bs ?_ hc, ?_⟩
    · have := Hlen.1; word
    · show recDecode bs = none
      unfold recDecode; rw [recDecodeRaw_eq, hc]; rfl
  | some c =>
    icases Hr with ⟨%Herr, Hm⟩
    ileft
    iexists c.model
    isplitr
    · ipureintro
      refine ⟨Herr, ?_⟩
      show recDecode bs = some c.model
      unfold recDecode; rw [recDecodeRaw_eq, hc]; rfl
    iapply recOwnC_ownRec l c
    iexact Hm

end proof

end EtcdGrove
end Perennial
