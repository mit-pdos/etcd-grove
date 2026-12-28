/-
`strings.ToLower(s)`: a string, and when that string is a given ASCII word with no upper-case letter: exactly
when `s` lower-cases to it rune by rune (`strings.lowersTo`, `Proof/strings/Lower.lean`, whose header gives
Go's rule). What the callers here need of Perennial's spec, which gives the result by Go's case table
(`strings.mapRunes unicode.toLower s`). Stated for any `hlc`, so that bbolt's specs can call it. Lean-first (no
Rocq counterpart).
-/
module

public import Perennial.Proof.strings.Base
public import Proof.strings.Lower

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
abbrev strings.ToLower.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (Val (@! strings.ToLower)) (Val #s))
  {{ (r : GoString), RET #r;
      ⌜∀ w : GoString, strings.lowerWord w → (r = w ↔ strings.lowersTo s w = true)⌝ }}

end spec

end EtcdGrove
end Perennial
