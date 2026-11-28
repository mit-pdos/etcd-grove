/-
**Trust boundary**: `slices.Equal` of string slices (an axiom; see `Spec/slices/Equal.lean`). Lean-first.
-/
module

public import Spec.slices.Equal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace slices

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary** (pr-nocrash/etcd-22328): Go's `slices.Equal` (go1.27.3 `src/slices/slices.go`:
`if len(s1) != len(s2) { return false }; for i := range s1 { if s1[i] != s2[i] { return false } };
return true`) only reads its arguments, does not panic (the indices are below both lengths) and, for
`string` elements (compared by content, as `GoString` lists are), returns whether the lists are equal.
Not translated: Perennial translates `slices.Equal` names only (its `.toml`'s `translate` list). -/
axiom Equal.wp_proof : Equal.spec (GF := GF) (hG := hG)

end proof

end slices
end EtcdGrove
end Perennial
