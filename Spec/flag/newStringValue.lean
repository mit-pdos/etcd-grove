/-
`newStringValue(val, p)` stores the default at `p` and returns `p` as a `*stringValue`.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.flag.Values

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev flag.newStringValue.spec : Prop :=
  ∀ (v v0 : GoString) (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v0 }}
    (App (App (Val (@! _root_.Perennial.flag.newStringValue)) (Val #v)) (Val #p))
  {{ RET #p; p ↦ v }}

end spec

end EtcdGrove
end Perennial
