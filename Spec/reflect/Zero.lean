/-
`reflect.Zero(typ)` of the `reflect.Type` of `T`: the zero `Value` of `T` (`reflZero`).

The types (premises added 2026-12-23): Perennial's `isDirectIface` has an answer for `T`
(`reflect.directIfaceN n T = some b` at some depth `n`), and a Lean type `V` represents `T`. The
model's body is stuck elsewhere: `TypeKind(T)` on a `go.layoutModelled` type (`reflect.Value`) or a type
without a `reflect.Kind`, `isDirectIface(T)` on a struct or array that reaches such a type, and
`reflectcore.Alloc(T)` is only known to run on a type a Lean type represents
(`notes/axiom-review/reflect-stuck.md`).

The trust boundary: an axiom, `Proof/reflect/Zero.lean`: Perennial translates `Zero` with its body and
proves it under these premises over its own predicate (`reflect.valueOfRepr`), but `reflZero`
(`Proof/reflect/Values.lean`) is opaque, so this statement is assumed, not proved. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.reflect.Values
public import Perennial.Proof.internal.reflectcore.Base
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
abbrev reflect.Zero.spec : Prop :=
  ∀ (rt : _root_.Perennial.reflect.Type') (T : go.GoType)
    (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V T],
  (∃ n b, _root_.Perennial.reflect.directIfaceN n T = some b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ ⌜reflType rt T⌝ }}
    (App (Val (@! _root_.Perennial.reflect.Zero)) (Val #rt))
  {{ (z : _root_.Perennial.reflect.Value), RET #z; ⌜reflZero z T⌝ }}

end spec

end EtcdGrove
end Perennial
