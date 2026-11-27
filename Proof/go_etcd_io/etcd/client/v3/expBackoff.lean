/-
Proof of `Spec/go_etcd_io/etcd/client/v3/expBackoff.lean`: `time.Duration(math.Min(math.Pow(exponent,
float64(generation))*float64(minDelay), float64(maxDelay)))`, IEEE 754 steps (`wp_float64_mul`),
`math.Pow` (Perennial's proof of the real Go), `math.Min` (the trust boundary) and a float converted
to an integer (any value). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.expBackoff
public import Spec.math.Pow
public import Spec.math.Min

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem expBackoff.wp_proof (wp_Pow : math.Pow.spec (GF := GF) (hG := hG))
    (wp_Min : math.Min.spec (GF := GF) (hG := hG)) :
    expBackoff.spec (GF := GF) (hG := hG) := by
  intro g e lo hi
  wp_start
  wp_auto
  wp_apply wp_Pow as %p -
  (try wp_auto)
  wp_apply wp_float64_mul as %_ -
  (try wp_auto)
  wp_apply wp_Min as %_ -
  (try wp_auto)
  wp_apply wp_ArbitraryInt as %r -
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
