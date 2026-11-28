/-
Trust boundary: `hex.EncodeToString` (an axiom; see `Spec/encoding/hex/EncodeToString.lean`).
pr-nocrash/etcd-22953, 2026-11-28.
-/
module

public import Spec.encoding.hex.EncodeToString

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary**: `hex.EncodeToString(src)` (go1.27.3 `encoding/hex/hex.go`: `dst := make([]byte,
EncodedLen(len(src))); Encode(dst, src); return string(dst)`) reads `src` and returns a string; it
neither writes `src` nor panics (`EncodedLen` is `n * 2`, below `2^48` for a slice in memory, and
`Encode` indexes `dst` within its length). What would discharge it: `encoding/hex` translated with its
bodies. -/
axiom hex.EncodeToString.wp_proof : hex.EncodeToString.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
