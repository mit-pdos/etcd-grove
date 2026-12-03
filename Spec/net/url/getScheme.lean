/-
`url.getScheme(rawURL)` (Go 1.27.3, `url.go`): the scheme and the rest, with a `nil` error, or a
non-`nil` error (`"missing protocol scheme"`) when `rawURL` starts with `:` (`getSchemeF`). Proved in `Proof/net/url/getScheme.lean`.
-/
module

public import Proof.net.url.ParseDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net.url

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

/-- See the file header. -/
abbrev getScheme.spec : Prop :=
  ∀ (raw : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! net.url.getScheme)) (Val #raw))
  {{ (sch path : GoString) (err : GoInterface), RET (PairV (PairV #sch #path) #err);
      ⌜match getSchemeF raw with
        | some sp => sch = sp.1 ∧ path = sp.2 ∧ err = interface.nil
        | none => err ≠ interface.nil⌝ }}

end spec

end net.url

end Perennial
