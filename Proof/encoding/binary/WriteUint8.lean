/-
The trust boundary: `encoding/binary`'s `Write` of a value of a named type with underlying type
`uint8`, which takes `Write`'s reflection path (see the spec). It takes `math`'s `Assumptions` too:
`Write`'s fast path calls `encodeFast`, which calls `math.Float32bits`/`Float64bits` (etcd-grove#94,
the translate-closure rule; `notes/axiom-review/pinC-pstd.md`).
-/
module

public import Spec.encoding.binary.WriteUint8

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

axiom binary.WriteUint8.wp_proof [_root_.Perennial.encoding.binary.Assumptions]
    [_root_.Perennial.math.Assumptions] : binary.WriteUint8.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
