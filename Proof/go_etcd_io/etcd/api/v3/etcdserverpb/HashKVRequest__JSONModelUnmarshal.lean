/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/HashKVRequest__JSONModelUnmarshal.lean` (jsongen's
generated code): `jsoncodec.Valid` (an error if not valid), then `jdec_HashKVRequest` on the struct's
`Revision` field with the error slot `err` (`etcdserverpb.errOwn`), the struct reassembled after (as
membership's `Member__JSONModelUnmarshal.lean`); the decoder is total on valid bytes
(`etcdserverpb.hkvRun_some`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__JSONModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jdec_HashKVRequest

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
theorem etcdserverpb.HashKVRequest.JSONModelUnmarshal.wp_proof
    (wp_Valid : models_lab.jsoncodec.Valid.spec (GF := GF) (hG := hG))
    (wp_jdec : etcdserverpb.jdec_HashKVRequest.spec (GF := GF) (hG := hG)) :
    etcdserverpb.HashKVRequest.JSONModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro jr data dq bs p v
  wp_start as ⟨Hd, Hp⟩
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
    ipureintro; exact ⟨hv, by simp [interface.mkOk]⟩
  erw [decide_eq_true hv]
  try wp_auto
  iStructNamed Hp
  wp_if_destruct
  · first | exact absurd rfl Hnn | exact absurd Hif Hnn
  try wp_auto
  have hrun := etcdserverpb.hkvRun_some v.Revision' bs hv
  obtain ⟨k, hdm⟩ : ∃ k, etcdserverpb.hkvDec bs 0 ⟨v.Revision', false⟩ =
      some (etcdserverpb.hkvDecode v.Revision' bs, k) := by
    unfold etcdserverpb.hkvRun at hrun
    cases hd : etcdserverpb.hkvDec bs 0 ⟨v.Revision', false⟩ with
    | none => rw [hd] at hrun; cases hrun
    | some r =>
      rw [hd] at hrun
      simp only [Option.map_some, Option.some.injEq] at hrun
      exact ⟨r.2, by rw [← hrun]⟩
  wp_apply (wp_jdec data dq bs (W64 0) p err_ptr ⟨v.Revision', false⟩
      (etcdserverpb.hkvDecode v.Revision' bs) k (by simpa using hdm))
    $$ [$Hd Revision err] as ⟨Hd, Hrev, He⟩
  · simp only []
    iframe
    iunfold etcdserverpb.errOwn
    iexists _
    iframe
    ipureintro; simp
  iunfold etcdserverpb.errOwn at He
  icases He with ⟨%ev, He, %Hev⟩
  try wp_auto
  iapply HΦ
  iframe Hd
  iright
  isplitr
  · ipureintro; exact ⟨hv, Hev⟩
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end proof

end EtcdGrove
end Perennial
