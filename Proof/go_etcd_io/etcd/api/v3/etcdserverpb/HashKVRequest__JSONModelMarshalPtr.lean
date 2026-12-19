/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/HashKVRequest__JSONModelMarshalPtr.lean` (#99, 2026-12-19,
after `HashKVResponse__JSONModelMarshalPtr.lean`): a fresh empty slice, `jencA_HashKVRequest` at depth 0.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__JSONModelMarshalPtr
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jencA_HashKVRequest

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

theorem etcdserverpb.HashKVRequest.JSONModelMarshalPtr.wp_proof
    (wp_enc : etcdserverpb.jencA_HashKVRequest.spec (GF := GF) (hG := hG)) :
    etcdserverpb.HashKVRequest.JSONModelMarshalPtr.spec (GF := GF) (hG := hG) := by
  intro jr l q v
  wp_start as Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; simp_all
  wp_apply wp_slice_make2 (V := w8) (W64 0) as %sl ⟨Hsl, Hcap⟩
  · ipureintro; word
  try wp_auto
  wp_apply (wp_enc _ _ l q v (W64 0) (by word)) $$ [$Hsl $Hcap $Hl]
    as %b' ⟨Hb, Hcap, Hl⟩
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
