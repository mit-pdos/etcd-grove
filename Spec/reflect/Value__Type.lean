/-
`v.Type()` of the `Value` of a `T`: the `reflect.Type` of `T`.

Proved over Perennial's model of `reflect` (reflect S0, `Proof/reflect/Value__Type.lean`; until then a trust-boundary axiom), in the vocabulary of `Proof/reflect/Values.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.reflect.Values
public import Perennial.Proof.reflect.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI reflectM

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect.Assumptions]

/-- See the file header. -/
abbrev reflect.Value.Type.spec : Prop :=
  ∀ (v : _root_.Perennial.reflect.Value) (T : go.GoType) (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ ⌜reflElem v T p⌝ }}
    (App (Val #(methods _root_.Perennial.reflect.Value.ty go!"Type" #v))
      (Val #()))
  {{ (rt : _root_.Perennial.reflect.Type'), RET #rt; ⌜reflType rt T⌝ }}

end spec

end EtcdGrove
end Perennial
