/-
`(*URL).setPath(p)` (Go 1.27.3, `url.go`): unescapes `p` in mode `encodePath` and sets `Path` to it and
`RawPath` to `p`, or to `""` when `p` is the default escaping (`setRawF`), or returns an error and
leaves the URL as it was. Proved in `Proof/net/url/URL__setPath.lean`.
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
abbrev URL.setPath.spec : Prop :=
  ∀ (u : Loc) (v : net.url.URL) (p : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ u ↦ v }}
    (App (Val (u @!! go.GoType.PointerType net.url.URL.ty @!! go!"setPath")) (Val #p))
  {{ (err : GoInterface), RET #err;
      match setRawF p mPath with
      | some (d, rp) => ⌜err = interface.nil⌝ ∗ u ↦ { v with Path' := d, RawPath' := rp }
      | none => ⌜err ≠ interface.nil⌝ ∗ u ↦ v }}

end spec

end net.url

end Perennial
