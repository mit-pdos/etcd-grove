/-
`(*URL).setFragment(p)` (Go 1.27.3, `url.go`): unescapes `p` in mode `encodeFragment` and sets `Fragment` to it and
`RawFragment` to `p`, or to `""` when `p` is the default escaping (`setRawF`), or returns an error and
leaves the URL as it was. Proved in `Proof/net/url/URL__setFragment.lean`.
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
abbrev URL.setFragment.spec : Prop :=
  ∀ (u : Loc) (v : net.url.URL) (p : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ u ↦ v }}
    (App (Val (u @!! go.GoType.PointerType net.url.URL.ty @!! go!"setFragment")) (Val #p))
  {{ (err : GoInterface), RET #err;
      match setRawF p mFragment with
      | some (d, rp) => ⌜err = interface.nil⌝ ∗ u ↦ { v with Fragment' := d, RawFragment' := rp }
      | none => ⌜err ≠ interface.nil⌝ ∗ u ↦ v }}

end spec

end net.url

end Perennial
