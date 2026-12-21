/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/HashKVResponse__JSONModelUnmarshal.lean` (jsongen's
generated code): `jsoncodec.Valid` (an error if not valid), then `jdec_HashKVResponse` on the struct's
decoded fields (`etcdserverpb.hrOwn`) with the error slot `err` (`etcdserverpb.errOwn`), the struct
reassembled after (as `HashKVRequest__JSONModelUnmarshal.lean`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__JSONModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdec_HashKVResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.api.v3 in
theorem etcdserverpb.HashKVResponse.JSONModelUnmarshal.wp_proof
    (wp_Valid : models_lab.jsoncodec.Valid.spec (GF := GF) (hG := hG))
    (wp_jdec : etcdserverpb.jdec_HashKVResponse.spec (GF := GF) (hG := hG)) :
    etcdserverpb.HashKVResponse.JSONModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro jr data dq bs p v hdr0 st' k hd
  wp_start as ⟨Hd, Hp, Hh⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  wp_auto
  wp_apply (wp_Valid data dq bs) $$ Hd as Hd
  by_cases hv : validL bs
  case neg =>
    erw [decide_eq_false hv]
    try wp_auto
    wp_alloc x as Hx
    try wp_auto
    iapply HΦ
    iframe Hd
    ileft
    iframe Hp
    iframe Hh
    ipureintro; exact ⟨hv, by simp [interface.mkOk]⟩
  erw [decide_eq_true hv]
  try wp_auto
  iStructNamed Hp
  wp_if_destruct
  · first | exact absurd rfl Hnn | exact absurd Hif Hnn
  try wp_auto
  wp_apply (wp_jdec data dq bs (W64 0) p err_ptr
      ⟨hdr0, v.Hash', v.CompactRevision', v.HashRevision', false⟩ st' k (by simpa using hd))
    $$ [$Hd Header Hash CompactRevision HashRevision Hh err] as ⟨Hd, Hown, He⟩
  · simp only []
    iframe
    isplitr [err]
    · iunfold etcdserverpb.hrOwn
      iexists v.Header'
      iframe
    iunfold etcdserverpb.errOwn
    iexists _
    iframe
    ipureintro; simp
  iunfold etcdserverpb.errOwn at He
  icases He with ⟨%ev, He, %Hev⟩
  iunfold etcdserverpb.hrOwn at Hown
  icases Hown with ⟨%hp, Hhdr, Hhd, Hhash, Hcr, Hhr⟩
  try wp_auto
  iapply HΦ
  iframe Hd
  iright
  isplitr
  · ipureintro; exact ⟨hv, Hev⟩
  iexists hp
  isplitr [Hhd]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iexact Hhd

end proof

end EtcdGrove
end Perennial
