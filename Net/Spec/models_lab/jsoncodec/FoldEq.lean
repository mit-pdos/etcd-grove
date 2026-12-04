/-
`jsoncodec.FoldEq(k, name)`: whether `k` and `name` are equal under Unicode simple case folding
(`strings.equalFold`, Perennial's), as `strings.EqualFold` decides it; `strings` initialized. Proved in
`Net/Proof/models_lab/jsoncodec/FoldEq.lean` over Perennial's `strings.EqualFold.spec` (json-member,
2026-12-04).
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Perennial.Spec.strings.EqualFold

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- See the file header. -/
abbrev FoldEq.spec : Prop :=
  ∀ (k name : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (App (Val (@! models_lab.jsoncodec.FoldEq)) (Val #k)) (Val #name))
  {{ (r : _root_.Bool), RET #r; ⌜r = true ↔ strings.equalFold k name⌝ }}

end spec

end models_lab.jsoncodec
end Perennial
