/-
Proof of `Spec/k8s_io/apiserver/pkg/storage/jenc_continueToken.lean` (jsongen's generated code), over
`models.lab/jsoncodec`'s proved helpers.
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.jenc_continueToken
public import Net.Spec.models_lab.jsoncodec.AppendRaw
public import Net.Spec.models_lab.jsoncodec.AppendString
public import Net.Spec.models_lab.jsoncodec.AppendInt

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
variable [package_sem : k8s_io.apiserver.pkg.storage.Assumptions]

set_option goose.wp.extras true

open k8s_io.apiserver.pkg in
theorem storage.jenc_continueToken.wp_proof
    (wp_AppendString : models_lab.jsoncodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG))
    (wp_AppendInt : models_lab.jsoncodec.AppendInt.spec (GF := GF) (hG := hG)) :
    storage.jenc_continueToken.spec (GF := GF) (hG := hG) := by
  intro b bs v d hd
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_if_destruct
  · exfalso
    have : uint.Z (W64 10000) = 10000 := rfl
    omega
  all_goals repeat' (first
    | wp_auto
    | wp_apply wp_AppendRaw $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply wp_AppendInt $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | wp_apply wp_AppendString $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    | (wp_apply wp_slice_literal (V := w8)
       isplitr
       · ipureintro; rfl
       iintro %lsl ⟨Hlsl, -⟩
       wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %b' ⟨Hb, Hcap, -⟩))
  iapply HΦ
  iframe
  iapply (models_lab.jsoncodec.slice_pts_eq _ _ _ ?_) $$ Hb
  unfold storage.tokenJson
  simp

end proof

end EtcdGrove
end Perennial
