/-
The proof of `Spec/math/rand/Int63n.lean`: Perennial's `math.rand.wp_Int63n`.
-/
module

public import Spec.math.rand.Int63n
public import Perennial.Proof.math.rand.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem rand.Int63n.wp_proof [_root_.Perennial.math.rand.Assumptions] : rand.Int63n.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.math.rand.wp_Int63n

end proof

end EtcdGrove
end Perennial
