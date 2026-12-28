/-
**`k8s.io/api/apps/v1`'s names-only functions and methods over `opaque` bodies**
(etcd-grove#94 N9b, 2026-12-15; coordinator-E's batch plan 7742304004). Each function the proofs call but
goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/k8s_io/api/apps/v1.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/api/apps/v1.lean`), the same
in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`/`MethodUnfold`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it. Witnesses: `ImplOkWitness.lean`
where one exists (`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Spec.k8s_io.api.apps.v1.Resource
public import Spec.k8s_io.api.apps.v1.DaemonSet__DeepCopyObject

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace appsv1

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.api.apps.v1.Assumptions]

/-- `Resource.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev Resource.implSpec (impl : val) : Prop :=
  ∀ (r : GoString),
  {{ (True : IProp GF) }}
    (App (Val impl) (Val #r))
  {{ (gr : k8s_io.apimachinery.pkg.runtime.schema.GroupResource), RET #gr; True }}

/-- `DaemonSet.DeepCopyObject.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev DaemonSet.DeepCopyObject.implSpec (impl : val) : Prop :=
  ∀ (l : Loc) (v : k8s_io.api.apps.v1.DaemonSet) (dq : DFrac) (d : kd.apps.DaemonSet),
  {{ (l ↦{dq} v : IProp GF) ∗ kd.apps.DaemonSet.own v dq d }}
    (App (App (Val impl) (Val #l)) (Val #()))
  {{ (l' : Loc) (v' : k8s_io.api.apps.v1.DaemonSet), RET #(interface.mkOk (go.GoType.PointerType k8s_io.api.apps.v1.DaemonSet.ty) #l');
      l ↦{dq} v ∗ kd.apps.DaemonSet.own v dq d ∗ l' ↦ v' ∗ kd.apps.DaemonSet.own v' (DFrac.own 1) d }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.api.apps.v1.Assumptions]

include sem in
/-- The trust boundary of `Resource` (until etcd-grove#94 N9b the axiom `Resource.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/api/apps/v1/Resource.lean`) and its proof file. -/
axiom Resource.implOk [_root_.Perennial.k8s_io.api.apps.v1.Assumptions] : Resource.implSpec (GF := GF) (hG := hG) k8s_io.api.apps.v1.Resource.impl

/-- The trust boundary of `DaemonSet.DeepCopyObject` (until etcd-grove#94 N9b the axiom `DaemonSet.DeepCopyObject.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/api/apps/v1/DaemonSet__DeepCopyObject.lean`) and its proof file. No witness (#102, 2026-12-23): the post gives
a fresh object with the same deep value, so one is a deep copy of the whole `DaemonSet`, the function itself. (A body that loops forever satisfies the statement, which shows only that it is consistent; it is not counted as a witness.) -/
axiom DaemonSet.DeepCopyObject.implOk [_root_.Perennial.k8s_io.api.apps.v1.Assumptions] : DaemonSet.DeepCopyObject.implSpec (GF := GF) (hG := hG) k8s_io.api.apps.v1.DaemonSet.DeepCopyObject.impl

end axioms

end appsv1
end EtcdGrove
end Perennial
