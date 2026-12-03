/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalLease.lean`, over the protobuf model's
code: `Unmarshal` calls `modelUnmarshal` with the default options (`proto.modelUnmarshalLease`, through
`modelOf` to `PbModelUnmarshal`); a lease's record decodes back to its three fields
(`lease.hsDecodeC_leaseEnc`, `Wire.decode_encode`), an absent one reading `0` (`lease.leaseOpt_getD`).
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalLease
public import Spec.google_golang_org.protobuf.proto.modelUnmarshalLease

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

theorem proto.UnmarshalLease.wp_proof
    (wp_mu : proto.modelUnmarshalLease.spec (GF := GF) (hG := hG)) :
    proto.UnmarshalLease.spec (GF := GF) (hG := hG) := by
  intro b dq id ttl rem l v
  wp_start as ⟨Hb, Hl⟩
  wp_auto
  wp_apply (wp_mu _ l _ b dq (lease.leaseEnc id ttl rem) rfl rfl rfl rfl rfl (Or.inr rfl))
    $$ [$Hl $Hb]
  rw [lease.hsDecodeC_leaseEnc]
  simp only
  iintro %err ⟨Hb, %Herr, Hst⟩
  subst Herr
  iunfold leaseDecSt at Hst
  icases Hst with ⟨%v', Hl, %Hv, -, -⟩
  wp_auto
  iapply HΦ
  iframe Hb
  iexists v'
  iframe Hl
  ipureintro
  simp only [lease.leaseOpt_getD] at Hv
  exact Hv

end proof

end EtcdGrove
end Perennial
