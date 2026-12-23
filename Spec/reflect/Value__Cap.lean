/-
`v.Cap()` of the addressable `Value` of the slice variable at `p`: the slice's capacity.

Faithful: `Cap` of a slice reads its header (`reflect/value.go`).

Proved (`Proof/reflect/Value__Cap.lean`) over Perennial's model of `reflect`; an axiom until 2026-12-23. Lean-first (no Rocq counterpart).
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
abbrev reflect.Value.Cap.spec : Prop :=
  ∀ (dq : DFrac) (v : _root_.Perennial.reflect.Value) (T : go.GoType) (p : Loc) (s : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗
      ⌜reflElem v (go.GoType.SliceType T) p⌝ ∗ p ↦{dq} s }}
    (App (Val #(methods _root_.Perennial.reflect.Value.ty go!"Cap" #v)) (Val #()))
  {{ RET #s.cap; p ↦{dq} s }}

end spec

end EtcdGrove
end Perennial
