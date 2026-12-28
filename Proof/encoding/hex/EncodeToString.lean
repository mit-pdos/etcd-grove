module

public import Spec.encoding.hex.EncodeToString
public import Spec.encoding.hex.EncodedLen

@[expose] public section

noncomputable section

namespace Perennial.encoding.hex

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.hex.Assumptions]

theorem EncodeToString.wp_proof (wp_len : EncodedLen.spec (GF := GF))
    (wp_enc : Encode.spec (GF := GF)) : EncodeToString.spec (GF := GF) := by
  intro src d dq h
  wp_start as Hsrc
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsrc
  try wp_auto
  wp_apply (wp_len src.len)
  wp_apply wp_slice_make2 (V := w8) _ $$ [] as %buf ⟨Hbuf, _⟩
  · ipureintro; word
  have hn : (List.replicate (sint.nat (src.len * W64 2)) (zero_val w8)).length =
      2 * d.length := by rw [List.length_replicate]; word
  try wp_auto
  wp_apply (wp_enc buf src _ d dq hn) $$ [Hbuf Hsrc] as ⟨Hbuf, Hsrc⟩
  · iframe
  try wp_auto
  wp_apply wp_bytes_to_string _ _ _ $$ Hbuf as Hbuf
  try wp_auto
  iapply HΦ
  iframe

end Perennial.encoding.hex
