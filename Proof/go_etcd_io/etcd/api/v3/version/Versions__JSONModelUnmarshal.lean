/-
Proof of `Spec/go_etcd_io/etcd/api/v3/version/Versions__JSONModelUnmarshal.lean` (jsongen's generated code):
`jsoncodec.Valid` (an error if not valid), then `jdec_Versions` with the error slot `err`
(`etcdserverpb.errOwn`); the decoder is total on valid bytes (`version.verRun_some`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.version.Versions__JSONModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.version.jdec_Versions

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
variable [package_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.api.v3 in
theorem version.Versions.JSONModelUnmarshal.wp_proof
    (wp_Valid : models_lab.jsoncodec.Valid.spec (GF := GF) (hG := hG))
    (wp_jdec : version.jdec_Versions.spec (GF := GF) (hG := hG)) :
    version.Versions.JSONModelUnmarshal.spec (GF := GF) (hG := hG) := by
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
  wp_if_destruct
  · first | exact absurd rfl Hnn | exact absurd Hif Hnn
  try wp_auto
  obtain ⟨k, hdm⟩ := version.verRun_some v bs hv
  wp_apply (wp_jdec data dq bs (W64 0) p err_ptr ⟨v, false⟩ (version.verDecode v bs) k
      (by simpa using hdm)) $$ [$Hd Hp err] as ⟨Hd, Hp, He⟩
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
  iframe Hp
  ipureintro; exact ⟨hv, Hev⟩

end proof

end EtcdGrove
end Perennial
