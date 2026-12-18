/-
The proof of `Spec/os/runtime_rand.lean`, over the trusted model `os.runtime_rand.impl`
(`TrustedCode/os.lean`: `ArbitraryInt`), as Perennial's `Proof/math/rand/runtime_rand.lean`. Lean-first.
-/
module

public import Spec.os.runtime_rand

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.runtime_rand.wp_proof : os.runtime_rand.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_apply wp_ArbitraryInt as %y -
  wp_end

end proof

end EtcdGrove
end Perennial
