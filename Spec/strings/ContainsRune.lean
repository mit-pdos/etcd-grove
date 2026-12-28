/-
`strings.ContainsRune(s, r)` (Perennial translates it and has no spec of it; 2026-12-22, semver's
`containsOnly`). Lean-first.
-/
module

public import Perennial.Spec.strings.IndexRune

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
variable [package_sem : _root_.Perennial.strings.Assumptions]

/-- `strings.ContainsRune(s, r)`: whether the code point `r` is in `s`, i.e. `strings.IndexRune(s, r)`
(Perennial's `strings.indexRune`) is not `-1`. The premise is a length every Go string has (`len` is an `int`);
the semantics bounds a string only where its length is read, which this code does not do. -/
abbrev strings.ContainsRune.spec : Prop :=
  ∀ (s : GoString) (r : w32), s.length < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (App (Val (@! _root_.Perennial.strings.ContainsRune)) (Val #s)) (Val #r))
  {{ RET #(decide (0 ≤ _root_.Perennial.strings.indexRune s r)); True }}

end spec

end EtcdGrove
end Perennial
