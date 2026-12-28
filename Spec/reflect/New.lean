/-
`reflect.New(typ)` of the `reflect.Type` of `T`: the `Value` of a pointer to a fresh zeroed `T`, at
the Lean type `V` that the caller picks to represent `T`.

Proved from Perennial's spec of the translated body (`Proof/reflect/New.lean`; an axiom until
2026-12-28, over a points-to at every such `V`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.reflect.Values
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base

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
abbrev reflect.New.spec : Prop :=
  ∀ (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V] (rt : _root_.Perennial.reflect.Type')
    (T : go.GoType) [IntoValTyped (GF := GF) V T],
  {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ ⌜reflType rt T⌝ }}
    (App (Val (@! _root_.Perennial.reflect.New)) (Val #rt))
  {{ (w : _root_.Perennial.reflect.Value) (p : Loc), RET #w;
      ⌜reflPtr w T p ∧ p ≠ null⌝ ∗ p ↦ zero_val V }}

end spec

end EtcdGrove
end Perennial
