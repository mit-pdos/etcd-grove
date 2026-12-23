/-
`binary.bigEndian.PutUint64`: Perennial's
`encoding.binary.wp_bigEndian_PutUint64` (the big-endian encoding is the little-endian one
reversed, as `u64Be`/`beToU64`).
-/
module

public import Spec.encoding.binary.bigEndian__PutUint64
public import Perennial.Proof.encoding.binary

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
variable [package_sem : encoding.binary.Assumptions]

theorem binary.bigEndian.PutUint64.wp_proof : binary.bigEndian.PutUint64.spec (GF := GF) (hG := hG) :=
  fun be b space rem v hl => encoding.binary.wp_bigEndian_PutUint64 be b space rem v hl

end proof

end EtcdGrove
end Perennial
