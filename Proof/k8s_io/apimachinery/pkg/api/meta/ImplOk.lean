/-
**`k8s.io/apimachinery/pkg/api/meta`'s names-only functions and methods over `opaque` bodies**
(etcd-grove#94 N9b, 2026-12-15; coordinator-E's batch plan 7742304004). Each function the proofs call but
goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/k8s_io/apimachinery/pkg/api/meta.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/apimachinery/pkg/api/meta.lean`), the same
in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`/`MethodUnfold`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it. Witnesses: `ImplOkWitness.lean`
where one exists (`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Spec.k8s_io.apimachinery.pkg.api.meta.GetItemsPtr
public import Spec.k8s_io.apimachinery.pkg.api.meta.SetList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Iris Iris.BI k8sDeep

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apimachinery.pkg.api.«meta».Assumptions]
variable [dpkg : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- `apimeta.GetItemsPtr.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev apimeta.GetItemsPtr.implSpec (impl : val) : Prop :=
  ∀ (pl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.«meta» ∗ ⌜pl ≠ null⌝ }}
    (App (Val impl)
      (Val #(interface.mkOk (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList.ty) #pl)))
  {{ RET (PairV #(interface.mkOk (go.GoType.PointerType
        (go.GoType.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty))
        #(structFieldRef github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList go!"Items" pl) : GoInterface)
      #GoInterface.nil); True }}

omit dpkg in
/-- `meta.SetList.spec_objList` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev meta.SetList.implSpec_objList (impl : val) : Prop :=
  ∀ (p : Loc) (l : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList) (objs : GoSlice)
    (xs : List GoInterface) (os : List github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj)
    (dq dqo : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.«meta» ∗ p ↦ l ∗
      objs ↦*{dq} xs ∗ [∗list] x;o ∈ xs;os, deepRep dqo x (.obj o) }}
    (App (App (Val impl)
      (Val #(interface.mkOk (go.GoType.PointerType
        github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList.ty) #p))) (Val #objs))
  {{ RET #(GoInterface.nil); ∃ sl : GoSlice, ⌜sl ≠ slice.nil⌝ ∗ p ↦ { l with Items' := sl } ∗
      sl ↦* os ∗ objs ↦*{dq} xs ∗ [∗list] x;o ∈ xs;os, deepRep dqo x (.obj o) }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apimachinery.pkg.api.«meta».Assumptions]
variable [dpkg : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

include sem in
/-- The trust boundary of `apimeta.GetItemsPtr` (until etcd-grove#94 N9b the axiom `apimeta.GetItemsPtr.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/apimachinery/pkg/api/meta/GetItemsPtr.lean`) and its proof file. It takes the
layout fact of the `ObjList` its post names (`TypeReprUnderlying`: the address `structFieldRef ObjList "Items"` is
`&list.Items` only where `ObjList` is laid out as goose says), the one fact its witness uses, so that the witness
takes no class of the example package (#94, coordinator-E 7757790827). -/
axiom apimeta.GetItemsPtr.implOk [_root_.Perennial.k8s_io.apimachinery.pkg.api.«meta».Assumptions]
    [go.TypeReprUnderlying github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList.underlying
      github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList] : apimeta.GetItemsPtr.implSpec (GF := GF) (hG := hG) k8s_io.apimachinery.pkg.api.«meta».GetItemsPtr.impl

omit dpkg in
/-- The trust boundary of `meta.SetList` (until etcd-grove#94 N9b the axiom `meta.SetList.wp_proof_objList`, over the table entry);
see its spec (`Spec/k8s_io/apimachinery/pkg/api/meta/SetList.lean`) and its proof file. -/
axiom meta.SetList.implOk_objList [_root_.Perennial.k8s_io.apimachinery.pkg.api.«meta».Assumptions] : meta.SetList.implSpec_objList (GF := GF) (hG := hG) k8s_io.apimachinery.pkg.api.«meta».SetList.impl

end axioms

end EtcdGrove
end Perennial
