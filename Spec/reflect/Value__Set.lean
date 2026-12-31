/-
`v.Set(z)` of the addressable `Value` of the `T` at `p` and a `Value` `z` that holds a `y` of the type
`T` (Perennial's `Value.holds`: what `Zero`, `MakeSlice` and `Append` return) and is not read-only: `p`
then holds `y`, and so does `z` still.

The types (premises added 2026-12-23): `T` is a defined type without type arguments or a pointer to one
(`go.identByName`), or `[]E` of such an `E`, and no model changes its layout. The model's body is stuck
elsewhere: `assignTo` calls `directlyAssignable(T, T)`, which is `gomodel.Stuck()` where equal type tokens
do not decide Go's type identity (`tokIdent`: `[]struct{…}`, a struct, function, map or channel type
literal, a type with type arguments), and then `TypeKind(T)`, stuck on a `go.layoutModelled` type.

Interface types have no spec yet (Perennial's excludes them: `go.isInterfaceType (underlying T) = false`).

Proved from Perennial's spec of the translated body (`Proof/reflect/Value__Set.lean`; an axiom until
2026-12-28, over opaque predicates and without the premise on interface types). Lean-first (no Rocq
counterpart).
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
abbrev reflect.Value.Set.spec : Prop :=
  ∀ (v z : _root_.Perennial.reflect.Value) (T : go.GoType) (p : Loc)
    (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V T] (x y : V)
    (dq : DFrac),
  go.layoutModelled T = false → go.isInterfaceType (_root_.Perennial.underlying T) = false →
  (go.identByName T = true ∨ ∃ E, T = go.GoType.SliceType E ∧ go.identByName E = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗
      ⌜reflElem v T p ∧ z.flag' &&& W64 96 = W64 0⌝ ∗ p ↦ x ∗ z.holds T dq y }}
    (App (Val #(methods _root_.Perennial.reflect.Value.ty go!"Set" #v))
      (Val #z))
  {{ RET #(); p ↦ y ∗ z.holds T dq y }}

end spec

end EtcdGrove
end Perennial
