/-
The trust boundary of `crypto/fips140.Enabled` (see its spec; etcd-io/etcd#21804, 2026-11-28).
-/
module

public import Spec.crypto.fips140.Enabled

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
variable [package_sem : _root_.Perennial.crypto.fips140.Assumptions]

/-- The trust boundary (see the spec's file header). -/
axiom crypto.fips140.Enabled.wp_proof : crypto.fips140.Enabled.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
