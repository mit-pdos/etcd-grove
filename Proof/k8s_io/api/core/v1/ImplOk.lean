/-
**`k8s.io/api/core/v1`'s names-only functions and methods over `opaque` bodies**
(etcd-grove#94 N9b, 2026-12-15; coordinator-E's batch plan 7742304004). Each function the proofs call but
goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/k8s_io/api/core/v1.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/api/core/v1.lean`), the same
in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`/`MethodUnfold`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it. Witnesses: `ImplOkWitness.lean`
where one exists (`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Spec.k8s_io.api.core.v1.Resource
public import Spec.k8s_io.api.core.v1.Node__DeepCopyObject
public import Spec.k8s_io.api.core.v1.Pod__DeepCopyObject

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace corev1

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.api.core.v1.Assumptions]

/-- `Resource.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev Resource.implSpec (impl : val) : Prop :=
  ∀ (r : GoString),
  {{ (True : IProp GF) }}
    (App (Val impl) (Val #r))
  {{ (gr : k8s_io.apimachinery.pkg.runtime.schema.GroupResource), RET #gr; True }}

/-- `Node.DeepCopyObject.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev Node.DeepCopyObject.implSpec (impl : val) : Prop :=
  ∀ (l : Loc) (v : k8s_io.api.core.v1.Node) (dq : DFrac) (d : kd.core.Node),
  {{ (l ↦{dq} v : IProp GF) ∗ kd.core.Node.own v dq d }}
    (App (App (Val impl) (Val #l)) (Val #()))
  {{ (l' : Loc) (v' : k8s_io.api.core.v1.Node), RET #(interface.mkOk (go.GoType.PointerType k8s_io.api.core.v1.Node.ty) #l');
      l ↦{dq} v ∗ kd.core.Node.own v dq d ∗ l' ↦ v' ∗ kd.core.Node.own v' (DFrac.own 1) d }}

/-- `Pod.DeepCopyObject.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev Pod.DeepCopyObject.implSpec (impl : val) : Prop :=
  ∀ (l : Loc) (v : k8s_io.api.core.v1.Pod) (dq : DFrac) (d : kd.core.Pod),
  {{ (l ↦{dq} v : IProp GF) ∗ kd.core.Pod.own v dq d }}
    (App (App (Val impl) (Val #l)) (Val #()))
  {{ (l' : Loc) (v' : k8s_io.api.core.v1.Pod), RET #(interface.mkOk (go.GoType.PointerType k8s_io.api.core.v1.Pod.ty) #l');
      l ↦{dq} v ∗ kd.core.Pod.own v dq d ∗ l' ↦ v' ∗ kd.core.Pod.own v' (DFrac.own 1) d }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.api.core.v1.Assumptions]

include sem in
/-- The trust boundary of `Resource` (until etcd-grove#94 N9b the axiom `Resource.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/api/core/v1/Resource.lean`) and its proof file. -/
axiom Resource.implOk [_root_.Perennial.k8s_io.api.core.v1.Assumptions] : Resource.implSpec (GF := GF) (hG := hG) k8s_io.api.core.v1.Resource.impl

/-- The trust boundary of `Node.DeepCopyObject` (until etcd-grove#94 N9b the axiom `Node.DeepCopyObject.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/api/core/v1/Node__DeepCopyObject.lean`) and its proof file. No witness (#102, 2026-12-23): the post gives
a fresh object with the same deep value, so one is a deep copy of the whole `Node`, the function itself. (A body that loops forever satisfies the statement, which shows only that it is consistent; it is not counted as a witness.) -/
axiom Node.DeepCopyObject.implOk [_root_.Perennial.k8s_io.api.core.v1.Assumptions] : Node.DeepCopyObject.implSpec (GF := GF) (hG := hG) k8s_io.api.core.v1.Node.DeepCopyObject.impl

/-- The trust boundary of `Pod.DeepCopyObject` (until etcd-grove#94 N9b the axiom `Pod.DeepCopyObject.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/api/core/v1/Pod__DeepCopyObject.lean`) and its proof file. No witness (#102, 2026-12-23): the post gives
a fresh object with the same deep value, so one is a deep copy of the whole `Pod`, the function itself. (A body that loops forever satisfies the statement, which shows only that it is consistent; it is not counted as a witness.) -/
axiom Pod.DeepCopyObject.implOk [_root_.Perennial.k8s_io.api.core.v1.Assumptions] : Pod.DeepCopyObject.implSpec (GF := GF) (hG := hG) k8s_io.api.core.v1.Pod.DeepCopyObject.impl

end axioms

end corev1
end EtcdGrove
end Perennial
