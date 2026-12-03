/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalLease.lean`, over the protobuf model's code:
`Marshal` (a non-nil message) calls `modelOf` (`proto.modelOfLease`), then
`MarshalOptions{}.modelMarshal(nil, x)` (`proto.modelMarshalLease`: the encoding), and, for an empty
encoding, `modelEmptyBytes` (`proto.modelEmptyBytesLease`: an empty slice).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalLease
public import Spec.google_golang_org.protobuf.proto.modelOfLease
public import Spec.google_golang_org.protobuf.proto.modelMarshalLease
public import Spec.google_golang_org.protobuf.proto.modelEmptyBytesLease

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

theorem proto.MarshalLease.wp_proof
    (wp_modelOf : proto.modelOfLease.spec (GF := GF) (hG := hG))
    (wp_modelMarshal : proto.modelMarshalLease.spec (GF := GF) (hG := hG))
    (wp_modelEmptyBytes : proto.modelEmptyBytesLease.spec (GF := GF) (hG := hG)) :
    proto.MarshalLease.spec (GF := GF) (hG := hG) := by
  intro l v hUf
  wp_start as Hl
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hnn⟩
  wp_auto
  wp_apply wp_modelOf
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hncap := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply (wp_modelMarshal _ l v slice.nil [] rfl rfl hUf (by simp)) $$ [$Hl $Hnil $Hncap]
    as %b' ⟨Hl, Hb', -⟩
  simp only [List.nil_append]
  try wp_auto
  wp_if_destruct
  · ihave %Hbl := ownSlice_len _ _ _ $$ Hb'
    have he : lease.leaseEnc v.ID' v.TTL' v.RemainingTTL' = [] :=
      List.eq_nil_of_length_eq_zero (by have := Hbl.1; word)
    wp_apply (wp_modelEmptyBytes l Hnn) as %s Hs
    try wp_auto
    iapply HΦ
    rw [he]
    iframe
  · iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
