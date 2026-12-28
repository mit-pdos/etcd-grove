/-
`strings.ReplaceAll(s, old, new)` for two strings of one byte: each byte `old` becomes `new`. (The bound is
`strings.Builder.Grow`'s in Perennial.) A case of Perennial's `strings.ReplaceAll.spec`,
proved there (`strings.wp_ReplaceAll`); a proof that needs it takes this spec as a hypothesis; linked as `strings.ReplaceAll.specByte_holds` (`Proof/strings/StdLinked.lean`).
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev strings.ReplaceAll.specByte : Prop :=
  ∀ (s : GoString) (a b : w8), s.length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (App (App (Val (@! _root_.Perennial.strings.ReplaceAll)) (Val #s)) (Val #([a] : GoString))) (Val #([b] : GoString)))
  {{ RET #(s.map fun c => if c = a then b else c); True }}

end spec

end EtcdGrove
end Perennial
