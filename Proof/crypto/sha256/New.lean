/-
Trust boundary: `sha256.New` (an axiom; see `Spec/crypto/sha256/New.lean`). pr-nocrash/etcd-22953,
2026-11-28.
-/
module

public import Spec.crypto.sha256.New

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

/-- **Trust boundary**: `sha256.New()` (go1.27.3 `crypto/sha256/sha256.go`: a fresh `*sha256.Digest`
of `crypto/internal/fips140/sha256`, or BoringCrypto's, as a `hash.Hash`) returns a non-nil hash
whose state no one else holds; its `Write(p)` reads `p` and returns `len(p), nil` ("It never returns
an error", `hash.Hash`'s contract), without writing `p` or panicking; `Sum(nil)` appends the digest to
`nil`, a fresh 32-byte slice, leaving the state as it was (`d0 := *d` copies it). Neither keeps `p`.
What would discharge it: `crypto/sha256` and its `fips140` core translated with their bodies. -/
axiom sha256.New.wp_proof : sha256.New.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
