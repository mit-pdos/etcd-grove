/-
The trust boundary of `reflect.DeepEqual` on two `map[Pgid]struct{}` (see its spec).
(etcd-grove#94 pinP, 2026-12-16) Perennial pins the function table entry to an `opaque` body
(`Perennial/TrustedCode/reflect.lean`, goose `trusted`; `reflect.Assumptions.DeepEqual_unfold`): the axiom is
`reflect.DeepEqual.implOk_pgidSet`, of that body, and `reflect.DeepEqual.wp_proof_pgidSet` is a theorem from it. No witness: the post decides map equality, so a witness needs a shared model of `deepValueEqual` on maps (iteration
over both maps' keys); the same opaque body also carries `reflect.DeepEqual.implOk_k8s`, whose witness
would need the same model over `k8sDeep.deepRep`
(#94 option (a), coordinator-E 7742572960; `notes/axiom-review/pinP-e2.md`).
-/
module

public import Spec.reflect.DeepEqual

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `reflect.DeepEqual.spec_pgidSet` (`Spec/reflect/DeepEqual.lean`) of a body `impl` in place of the table entry. -/
abbrev reflect.DeepEqual.implSpec_pgidSet (impl : val) : Prop :=
  ∀ (m1 m2 : Loc) (M1 M2 : GMap w64 Unit) (dq1 dq2 : DFrac),
  {{ (m1 ↦${dq1} M1 : IProp GF) ∗ m2 ↦${dq2} M2 }}
    (App (App (Val impl)
      (Val #(interface.mkOk (go.GoType.MapType go_etcd_io.bbolt.internal.common.Pgid.ty
        (go.GoType.StructType [])) #m1)))
      (Val #(interface.mkOk (go.GoType.MapType go_etcd_io.bbolt.internal.common.Pgid.ty
        (go.GoType.StructType [])) #m2)))
  {{ (b : Bool), RET #b; ⌜b = true ↔ M1 = M2⌝ ∗ m1 ↦${dq1} M1 ∗ m2 ↦${dq2} M2 }}

include sem in
/-- **Trust-boundary assumption** (an axiom, not a proof): Go's `reflect.DeepEqual` on two non-nil
`map[Pgid]struct{}` returns whether they have the same keys; why that is true of Go is in the spec's file header.
(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `reflect.DeepEqual.impl`, to which
`reflect.Assumptions` pin the table entry; until then the axiom `reflect.DeepEqual.wp_proof_pgidSet` over the names-only entry. -/
axiom reflect.DeepEqual.implOk_pgidSet [_root_.Perennial.reflect.Assumptions] :
  reflect.DeepEqual.implSpec_pgidSet (GF := GF) (hG := hG) _root_.Perennial.reflect.DeepEqual.impl

/-- `reflect.DeepEqual.spec_pgidSet` from the axiom on the body `reflect.Assumptions` pin the entry to. -/
theorem reflect.DeepEqual.wp_proof_pgidSet [_root_.Perennial.reflect.Assumptions] :
    reflect.DeepEqual.spec_pgidSet (GF := GF) (hG := hG) := by
  unfold reflect.DeepEqual.spec_pgidSet
  simp only [func_unfold]
  exact reflect.DeepEqual.implOk_pgidSet

end proof

end EtcdGrove
end Perennial
