/- The proof of `Spec/net/netip/parseIPv4.lean`. -/
module
public import Spec.net.netip.parseIPv4
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Spec.net.netip.parseIPv4Fields
public import Spec.net.netip.AddrFrom4

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem parseIPv4.wp_proof
    (wp_parseIPv4Fields : parseIPv4Fields.spec (GF := GF) (hG := hG))
    (wp_AddrFrom4 : AddrFrom4.spec (GF := GF) (hG := hG)) : parseIPv4.spec (GF := GF) (hG := hG) := by
  intro s hs
  wp_start as -
  wp_auto
  wp_apply wp_string_len as %hl
  try wp_auto
  have hz : zero_val (GoArray w8 4) = array.mk 4 (List.replicate 4 (0 : w8)) := rfl
  rw [hz, show W64 4 - W64 0 = W64 4 by decide, show sint.Z (W64 0) = 0 by decide, go.arrayIndexRef_0]
  ihave Hs := slice_array (GF := GF) fields_ptr 4 _ (by decide) $$ fields
  wp_apply wp_parseIPv4Fields s hs hl _ _ (by decide) $$ [$Hs] as %b ⟨Hs, %hb⟩
  try wp_auto
  ihave fields := array_of_slice _ _ _ _ (by decide) $$ Hs
  rw [show sint.Z (W64 4) = 4 by decide]
  try wp_auto
  wp_apply wp_AddrFrom4 b as %a #Ha
  try wp_auto
  iapply HΦ
  iframe Ha
  ipureintro; exact hb

end net.netip
end Perennial
