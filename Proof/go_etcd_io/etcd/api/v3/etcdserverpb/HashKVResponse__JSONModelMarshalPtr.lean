/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/HashKVResponse__JSONModelMarshalPtr.lean` (jsongen's
generated code): the type assertion holds, the pointer is not nil, `jencA_HashKVResponse(make([]byte,
0), x, 0)`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__JSONModelMarshalPtr
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jencA_HashKVResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem etcdserverpb.HashKVResponse.JSONModelMarshalPtr.wp_proof
    (wp_enc : etcdserverpb.jencA_HashKVResponse.spec (GF := GF) (hG := hG)) :
    etcdserverpb.HashKVResponse.JSONModelMarshalPtr.spec (GF := GF) (hG := hG) := by
  intro jr l q v qh h
  wp_start as ⟨Hl, Hh⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; simp_all
  wp_apply wp_slice_make2 (V := w8) (W64 0) as %sl ⟨Hsl, Hcap⟩
  · ipureintro; word
  try wp_auto
  wp_apply (wp_enc _ _ l q v qh h (W64 0) (by word)) $$ [$Hsl $Hcap $Hl $Hh]
    as %b' ⟨%s, Hb, Hcap, Hl, Hh⟩
  try wp_auto
  iapply HΦ
  iexists _
  iframe

end proof

end EtcdGrove
end Perennial
