/-
The proof of `Encoder.Encode` on an HTTP response writer (`Spec/encoding/json/Codec/Encoder__Encode_resp.lean`)
at the model's encoder representation (`encRepModel`, `EncoderModel.lean`): the sticky error is nil,
`marshalAny` encodes (`marshalVia`), no indentation is set, the encoding and a newline are written by one
`Write` on the response writer (`http.respWrite_spec`, its protocol the caller's), and a write error is kept
as the sticky error.
-/
module

public import Spec.encoding.json.Codec.Encoder__Encode_resp
public import Spec.encoding.json.Codec.marshalAny
public import Proof.encoding.json.EncoderModel
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove

namespace encoding.json

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : encoding.json.Assumptions]

attribute [local instance] encRepModel

theorem Encoder.Encode_resp.wp_proofReady (wp_marshalAny : marshalAny.spec (GF := GF) (hG := hG))
    (wp_Write : ∀ H : http.HttpNet GF, http.respWrite_spec H) :
    Encoder.Encode_resp.specReady (GF := GF) (hG := hG) := by
  intro J F enc v H wi a R γk st W Ψ Ready hready
  wp_start as ⟨Hvia, Henc, Hrw, Hrdy, Hj, Hfact⟩
  rw [encRepModel_encOk]
  unfold encOkModel
  icases Henc with ⟨%e, He, %Hw, %Herr, %Hip, %Hiv, %Hesc⟩
  wp_auto
  rw [Herr]
  wp_auto
  wp_apply wp_marshalAny $$ [$Hpkg $Hvia $Hj] as %b %merr Hret
  unfold marshalRet
  icases Hret with (⟨%Hnil, %bs, Hb, Hcap, HΨ⟩ | ⟨%Hne, HΨ⟩)
  rotate_left
  · cases merr with
    | nil => exact absurd rfl Hne
    | ok i =>
      wp_auto
      iapply HΦ
      ileft
      iframe
      ipureintro; exact Hne
  subst Hnil
  wp_auto
  rw [Hip]
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %h1
  rw [Hiv]
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %h2
  try wp_auto
  try rw [Hesc]
  try wp_auto
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w8) (t := go.byte) [W8 10]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlit] as %b1 ⟨Hb1, Hcap1, -⟩
  rw [Hw]
  wp_auto
  icases Hfact $$ HΨ with ⟨#Hp0, HΨ⟩
  ihave Hrdy' := hready $$ Hrdy
  wp_apply wp_Write H _ wi a R γk st W b1 _ _ rfl $$ [$Hrw $Hb1 $Hrdy'] as %nw %werr
    ⟨%k, Hb1, Hrw, %Hk, #HE⟩
  · iexact Hp0
  obtain ⟨-, hkl, hkn⟩ := Hk
  cases werr with
  | ok ei =>
    wp_auto
    iapply HΦ
    iright
    iexists bs, k
    iframe Hrw HΨ HE
    ipureintro
    constructor
    · simp at hkl; omega
    · intro h; cases h
  | nil =>
    have hk := hkn rfl
    wp_auto
    iapply HΦ
    iright
    iexists bs, k
    iframe Hrw HΨ HE
    ipureintro
    constructor
    · simp at hkl; omega
    · intro _; simp at hk; omega

theorem Encoder.Encode_resp.wp_proof (wp_marshalAny : marshalAny.spec (GF := GF) (hG := hG))
    (wp_Write : ∀ H : http.HttpNet GF, http.respWrite_spec H) :
    Encoder.Encode_resp.spec (GF := GF) (hG := hG) := by
  intro J F enc v H wi a R γk st W Ψ
  exact Encoder.Encode_resp.wp_proofReady wp_marshalAny wp_Write J F enc v H wi a R γk st W Ψ _
    (by iintro H; iexact H)

end proof

end encoding.json
end Perennial
