/- The proof of `Net/Spec/net/IP__appendTo.lean`. -/
module

public import Net.Spec.net.IP__appendTo
public import Net.Spec.net.IP__To4
public import Spec.net.netip.AddrFromSlice
public import Spec.net.netip.Addr__AppendTo

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem IP.appendTo.wp_proof
    (wp_To4 : IP.To4.spec (GF := GF) (hG := hG))
    (wp_AddrFromSlice : net.netip.AddrFromSlice.spec (GF := GF) (hG := hG))
    (wp_AppendTo : net.netip.Addr.AppendTo.spec (GF := GF) (hG := hG)) : IP.appendTo.spec (GF := GF) (hG := hG) := by
  intro ip dq b sl bs
  wp_start as ⟨Hs, Hb, Hcap⟩
  ihave %hl := ownSlice_len _ _ _ $$ Hs
  ihave %hw := ownSlice_wf _ _ _ $$ Hs
  rw [net.netip.V4.in6_length] at hl
  have hlen : ip.len = W64 16 := by word
  wp_auto
  wp_apply wp_To4 ip dq b $$ [$Hs] as Hs
  try wp_auto
  ihave ⟨-, H2⟩ := (ownSlice_split_all (W64 12) ip dq b.in6 (by rw [hlen]; decide)).1 $$ Hs
  rw [hlen, show sint.nat (W64 12) = 12 by decide, show b.in6.drop 12 = b.bytes from rfl]
  wp_apply wp_AddrFromSlice b _ dq $$ [$H2] as %a ⟨#Ha, -⟩
  try wp_auto
  wp_apply wp_AppendTo b a sl bs $$ [$Ha $Hb $Hcap] as %sl' ⟨Hb, Hcap⟩
  try wp_auto
  iapply HΦ
  iframe

end proof

end net
end Perennial
