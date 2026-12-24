/-
`net.SplitHostPort`, linked to `internal/bytealg`'s proofs (2026-12-23, #102 item 12).
-/
module

public import Net.Proof.net.SplitHostPort
public import Perennial.Proof.internal.bytealg.Link

@[expose] public section

noncomputable section

namespace Perennial

open Iris

namespace net

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem SplitHostPort.wp_linked : SplitHostPort.spec (GF := GF) (hG := hG) :=
  SplitHostPort.wp_proof internal.bytealg.wp_LastIndexByteString internal.bytealg.wp_IndexByteString

end link

end net
end Perennial
