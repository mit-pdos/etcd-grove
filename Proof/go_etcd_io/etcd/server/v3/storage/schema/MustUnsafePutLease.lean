/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/MustUnsafePutLease.lean` (ax-codec,
2026-12-03; until then a trust-boundary axiom, the function names-only): the key is
`leaseIDToBytes(lpb.ID)`, the value `proto.Marshal(lpb)` over the protobuf model's code
(`proto.MarshalLease`: `lease.leaseEnc` of the three fields, no error, so no panic), both persisted
and handed to the put's triple.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.MustUnsafePutLease
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.leaseIDToBytes
public import Spec.google_golang_org.protobuf.proto.MarshalLease

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

set_option goose.wp.extras true

theorem schema.MustUnsafePutLease.wp_proof
    (hB : schema.leaseIDToBytes.spec (GF := GF) (hG := hG))
    (hM : proto.MarshalLease.spec (GF := GF) (hG := hG)) :
    schema.MustUnsafePutLease.spec (GF := GF) (hG := hG) := by
  intro tx lpb v bk R Q
  wp_start as ⟨#Hbk, Hl, HR, %Huf, #HPut⟩
  ihave #Hpi : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  wp_auto
  wp_apply hB as %key Hkey
  ipersist Hkey
  try wp_auto
  wp_apply (hM lpb v Huf) $$ [$Hl] as %d ⟨Hl, Hd⟩
  ipersist Hd
  try wp_auto
  wp_bind (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #bk)) (Val #key))
    (Val #d))
  iapply HPut $$ [HR]
  · iframe
    isplit
    · iexact Hkey
    · iexact Hd
  inext
  iintro HQ
  wp_auto
  icases Hl with ⟨%sc, Hl⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
