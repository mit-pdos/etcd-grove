/-
**Witness of `apimeta.GetItemsPtr.implOk`** (etcd-grove#94 N9b, 2026-12-15): `implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`GetItemsPtr.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
The model asserts the argument to `*ObjList` and returns its `Items` field's address as an
`interface{}`, with a `nil` error: what the real one returns for a `*ObjList` (`help.go:80`, via
`EnforcePtr` and `FieldByName("Items").Addr().Interface()`). `meta.SetList.implOk_objList` has none
(`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Proof.k8s_io.apimachinery.pkg.api.meta.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apimachinery.pkg.api.«meta».Assumptions]
variable [objListRepr : go.TypeReprUnderlying github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList.underlying
    github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList]

include objListRepr in
/-- `GetItemsPtr`'s model on a `*ObjList`: `&list.(*ObjList).Items`, as an `interface{}`, and `nil`. -/
theorem apimeta.GetItemsPtr.implOk_witness :
    apimeta.GetItemsPtr.implSpec (GF := GF) (hG := hG)
      (λ: "list",
        Pair (App (Val (GoInstruction (Convert
                (go.GoType.PointerType (go.GoType.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty))
                (go.GoType.InterfaceType []))))
              (App (Val (GoInstruction (StructFieldRef github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList.underlying go!"Items")))
                (App (Val (GoInstruction (TypeAssert
                  (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjList.ty)))) (Var "list"))))
          (Val #GoInterface.nil) : val) := by
  intro pl
  wp_start as %hpl
  iapply HΦ
  ipureintro; trivial

end witnesses

end EtcdGrove
end Perennial
