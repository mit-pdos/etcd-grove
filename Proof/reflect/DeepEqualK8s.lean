/-
The trust boundary of `reflect.DeepEqual` on the k8s checker's values (see its spec, `Spec.reflect.DeepEqualK8s`;
reviewed: `notes/axiom-review/k8s-7g-trust.md`).
(etcd-grove#94 pinP, 2026-12-16) Perennial pins the function table entry to an `opaque` body
(`Perennial/TrustedCode/reflect.lean`, goose `trusted`; `reflect.Assumptions.DeepEqual_unfold`): the axiom is
`reflect.DeepEqual.implOk_k8s`, of that body, and `reflect.DeepEqual.wp_proof_k8s` is a theorem from it. No witness: the post decides equality of the deep values `k8sDeep.deepRep` represents (pointers, structs,
interfaces, slices and maps compared recursively), so a witness needs a shared model of
`deepValueEqual` over the memory `deepRep` describes
(#94 option (a), coordinator-E 7742572960; `notes/axiom-review/pinP-e2.md`).
-/
module

public import Spec.reflect.DeepEqualK8s

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map k8sDeep

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `reflect.DeepEqual.spec_k8s` (`Spec/reflect/DeepEqualK8s.lean`) of a body `impl` in place of the table entry. -/
abbrev reflect.DeepEqual.implSpec_k8s (impl : val) : Prop :=
  (∀ (x1 x2 : GoInterface) (d1 d2 : DeepV) (dq1 dq2 : DFrac),
    {{ deepRep (GF := GF) dq1 x1 d1 ∗ deepRep dq2 x2 d2 }}
      (App (App (Val impl) (Val #x1)) (Val #x2))
    {{ (b : Bool), RET #b; ⌜b = true ↔ d1 = d2⌝ ∗ deepRep dq1 x1 d1 ∗ deepRep dq2 x2 d2 }}) ∧
  (∀ (o1 e1 o2 e2 : GoInterface) (do1 de1 do2 de2 : DeepV) (dq1 dq2 : DFrac),
    {{ deepRep (GF := GF) dq1 o1 do1 ∗ deepRep dq1 e1 de1 ∗
        deepRep dq2 o2 do2 ∗ deepRep dq2 e2 de2 }}
      (App (App (Val impl)
        (Val #(interface.mkOk
          github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.Response.ty
          #(github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.Response.mk o1 e1))))
        (Val #(interface.mkOk
          github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.Response.ty
          #(github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.Response.mk o2 e2))))
    {{ (b : Bool), RET #b; ⌜b = true ↔ do1 = do2 ∧ de1 = de2⌝ ∗
        deepRep dq1 o1 do1 ∗ deepRep dq1 e1 de1 ∗ deepRep dq2 o2 do2 ∗ deepRep dq2 e2 de2 }}) ∧
  (∀ (m1 m2 : Loc) (M1 M2 : GMap GoString GoInterface) (D1 D2 : GMap GoString DeepV)
      (dq1 dq2 : DFrac),
    {{ (m1 ↦${dq1} M1 : IProp GF) ∗ mapRep dq1 M1 D1 ∗ m2 ↦${dq2} M2 ∗ mapRep dq2 M2 D2 }}
      (App (App (Val impl)
        (Val #(interface.mkOk (go.GoType.MapType go.string
          k8s_io.apimachinery.pkg.runtime.Object.ty) #m1)))
        (Val #(interface.mkOk (go.GoType.MapType go.string
          k8s_io.apimachinery.pkg.runtime.Object.ty) #m2)))
    {{ (b : Bool), RET #b; ⌜b = true ↔ D1 = D2⌝ ∗
        m1 ↦${dq1} M1 ∗ mapRep dq1 M1 D1 ∗ m2 ↦${dq2} M2 ∗ mapRep dq2 M2 D2 }}) ∧
  (∀ (o1 e1 o2 : GoInterface) (l : Loc) (do1 de1 do2 : DeepV) (dq1 dq2 : DFrac),
    {{ deepRep (GF := GF) dq1 o1 do1 ∗ deepRep dq1 e1 de1 ∗ deepRep dq2 o2 do2 }}
      (App (App (Val impl)
        (Val #(interface.mkOk
          github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.Response.ty
          #(github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.Response.mk o1 e1))))
        (Val #(interface.mkOk
          github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.Response.ty
          #(github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.Response.mk o2
            (interface.mkOk (go.GoType.PointerType
              k8s_io.apimachinery.pkg.api.errors.StatusError.ty) #l)))))
    {{ (b : Bool), RET #b; ⌜b = false⌝ ∗
        deepRep dq1 o1 do1 ∗ deepRep dq1 e1 de1 ∗ deepRep dq2 o2 do2 }})

include sem in
/-- **Trust-boundary assumption** (an axiom, not a proof): Go's `reflect.DeepEqual` on the checker's values (interface values, `correctness.Response`, `map[string]runtime.Object`) of `k8sDeep.DeepV` deep values returns whether the deep values are equal, and `false` on a `Response` with a
`*StatusError` error against one with deep values (clause 4); why that is true of Go is in the
spec's file header, with its Go tests.
(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `reflect.DeepEqual.impl`, to which
`reflect.Assumptions` pin the table entry; until then the axiom `reflect.DeepEqual.wp_proof_k8s` over the names-only entry. -/
axiom reflect.DeepEqual.implOk_k8s [_root_.Perennial.reflect.Assumptions] :
  reflect.DeepEqual.implSpec_k8s (GF := GF) (hG := hG) _root_.Perennial.reflect.DeepEqual.impl

/-- `reflect.DeepEqual.spec_k8s` from the axiom on the body `reflect.Assumptions` pin the entry to. -/
theorem reflect.DeepEqual.wp_proof_k8s [_root_.Perennial.reflect.Assumptions] :
    reflect.DeepEqual.spec_k8s (GF := GF) (hG := hG) := by
  unfold reflect.DeepEqual.spec_k8s
  simp only [func_unfold]
  exact reflect.DeepEqual.implOk_k8s

end proof

end EtcdGrove
end Perennial
