/-
The trust boundary: `bytes.NewReader` (names-only in Perennial, `Perennial/Code/bytes.lean`). Why it is
true of the Go code: its spec's docstring; review `notes/axiom-review/bytes-newreader.md`. Retired when
Perennial translates `bytes.Reader`'s functions (`notes/perennial-changes.md`).
-/
module

public import Spec.bytes.NewReader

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

axiom bytes.NewReader.wp_proof : bytes.NewReader.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
