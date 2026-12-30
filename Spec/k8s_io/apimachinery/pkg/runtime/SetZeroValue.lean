/-
`runtime.SetZeroValue(objPtr)` (`k8s.io/apimachinery/pkg/runtime/helper.go`; translated with its
body, stage 6c of `notes/k8s-etcd3-plan.md`) of a non-nil `*T` holding `x` (of a Lean type `V`
representing `T`), for a `T` of a `reflect.Kind` whose layout no model changes (`conversion.EnforcePtr`'s
premises, #94 2026-12-15) and for which `reflect.Value.Set` has a spec (a defined type without type
arguments, a pointer to one or a slice of one, not an interface type, `Spec/reflect/Value__Set.lean`) and
`reflect.Zero` one (`isDirectIface` has an answer, `Spec/reflect/Zero.lean`, 2026-12-23): the pointee is `V`'s zero value, no error. Lean-first (no Rocq counterpart).
-/
module

public import Proof.reflect.Values
public import Perennial.Proof.internal.reflectcore.Base
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base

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
variable [package_sem : k8s_io.apimachinery.pkg.runtime.Assumptions]

/-- See the file header. -/
abbrev runtime.SetZeroValue.spec : Prop :=
  ∀ (T : go.GoType) (p : Loc) (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V]
    [IntoValTyped (GF := GF) V T] (x : V), go.layoutModelled T = false →
  (∃ k : Nat, go.kindOf (_root_.Perennial.underlying T) = some k) →
  (∃ n b, _root_.Perennial.reflect.directIfaceN n T = some b) →
  go.isInterfaceType (_root_.Perennial.underlying T) = false →
  (go.identByName T = true ∨ ∃ E, T = go.GoType.SliceType E ∧ go.identByName E = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.runtime ∗ ⌜p ≠ null⌝ ∗ p ↦ x }}
    (App (Val (@! k8s_io.apimachinery.pkg.runtime.SetZeroValue))
      (Val #(interface.mkOk (go.GoType.PointerType T) #p)))
  {{ RET #GoInterface.nil; p ↦ (zero_val V) }}

end spec

end EtcdGrove
end Perennial
