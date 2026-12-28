/-
Lean-first (no Rocq counterpart).

# The driver's objects in the heap (stage 6c of `notes/k8s-etcd3-plan.md`)

`driverSpec`: the store's `ObjSpec` of the driver: `driverCodec` and the ownership of an object,
`objAtD x o rv`: the `runtime.Object` `x` is a non-nil `*Obj` holding `o`'s fields (`o.toObj`) and a
resource version whose string form is `rv` (`rvStr`). `reflect.New(Obj)`'s allocation is the
empty object (`newObj`, at `Obj`'s Lean type).
-/
module

public import Perennial.Golang.Theory.TypeSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Codec
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProofMode k8s

section tyOk
variable [GooseExts] [go_gctx : GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- **The method-set fact the store asks of the driver's objects** (`ObjSpec.tyOk`, without the
ghost state): `*Obj` is in `runtime.Object`'s type set (its methods `GetObjectKind` and
`DeepCopyObject`, `k8s_etcd3.go`), not in `runtime.Unstructured`'s (it has no
`UnstructuredContent`), and in `metav1.Object`'s (its 32 metadata accessors, stage 7b).
`methodSet` is uninterpreted in the model, so this is a premise of the results (as
`v3rpc.ServerMethodSets`). -/
def objTyOk : Prop :=
  go.typeSetContains (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)
      k8s_io.apimachinery.pkg.runtime.Object.ty = true ∧
    go.typeSetContains (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)
      k8s_io.apimachinery.pkg.runtime.Unstructured.ty = false ∧
    go.typeSetContains (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty)
      k8s_io.apimachinery.pkg.apis.«meta».v1.Object.ty = true

/-- **The method-set fact the driver's `errOut` asks of `*storage.StorageError`**: it has
`Unwrap() error` (`k8s.io/apiserver/pkg/storage/errors.go`: `func (e *StorageError) Unwrap()
error`), so it is no leaf error (`errors.isLeafError`), and so no error of the client
(`clientErr`) is one: `errOut`'s type assertion `err.(*storage.StorageError)` fails on the client's
errors (`clientErr_other`). `methodSet` is uninterpreted in the model, so this is a premise of the
results (as `objTyOk`). -/
def storageErrTyOk : Prop :=
  methodSet (go.GoType.PointerType k8s_io.apiserver.pkg.storage.StorageError.ty) !! go!"Unwrap" =
    some (go.Signature [] false [go.error])

end tyOk

section tyOkHolds
variable [GooseExts] [go_gctx : GoGlobalContext] [GoLocalContext] [sem : go.Semantics]

/-- `objTyOk` holds, from the method sets goose emits (`Obj`'s, and `runtime`'s interfaces). -/
theorem objTyOk_holds [github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
    [k8s_io.apimachinery.pkg.runtime.Assumptions]
    [k8s_io.apimachinery.pkg.apis.«meta».v1.Assumptions] : objTyOk := by
  unfold objTyOk; refine ⟨?_, ?_, ?_⟩ <;> go_type_set

/-- `storageErrTyOk` holds, from the method set goose emits for `*storage.StorageError`. -/
theorem storageErrTyOk_holds [k8s_io.apiserver.pkg.storage.Assumptions] : storageErrTyOk := by
  have h := go.method_set_is
    (t := go.GoType.PointerType k8s_io.apiserver.pkg.storage.StorageError.ty) go!"Unwrap"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at h
  exact h

end tyOkHolds

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- The driver's `*Obj` type. -/
abbrev objTyD : go.GoType := github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty

/-- **An object of the driver in the heap** (see the file header). -/
def objAtD (x : GoInterface) (o : DObj) (rv : GoString) : IProp GF :=
  iprop(∃ (p : Loc) (n : w64),
    ⌜x = interface.mkOk (go.GoType.PointerType objTyD) #p ∧ p ≠ null ∧ rv = rvStr n⌝ ∗
    p ↦ o.toObj n)

theorem objAtD_ne_nil (x : GoInterface) (o : DObj) (rv : GoString) :
    objAtD (GF := GF) x o rv ⊢ ⌜x ≠ GoInterface.nil⌝ := by
  unfold objAtD
  iintro ⟨%p, %n, %h, -⟩
  ipureintro
  rw [h.1]
  nofun

theorem objAtD_ptr (x : GoInterface) (o : DObj) (rv : GoString) :
    objAtD (GF := GF) x o rv ⊢
      ⌜∃ p : Loc, p ≠ null ∧ x = interface.mkOk (go.GoType.PointerType objTyD) #p⌝ := by
  unfold objAtD
  iintro ⟨%p, %n, %h, -⟩
  ipureintro
  exact ⟨p, h.2.1, h.1⟩

/-- `Obj` is a struct type: its kind is `Struct` (25). -/
theorem objTyD_kind : ∃ k : Nat, go.kindOf (underlying objTyD) = some k :=
  ⟨25, by rw [go.is_underlying]; rfl⟩

/-- `Obj` is not an interface type. -/
theorem objTyD_notInterface : go.isInterfaceType (underlying objTyD) = false := by
  rw [go.is_underlying]; rfl

/-- No model changes `Obj`. -/
theorem objTyD_notLayoutModelled : go.layoutModelled objTyD = false := by
  unfold objTyD github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty; decide

/-- `Obj` is a defined type without type arguments. -/
theorem objTyD_identByName : go.identByName objTyD = true := by
  unfold objTyD github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty; rfl

/-- `isDirectIface(Obj)` has an answer: false, the last field of `Obj` is a `bool`. -/
theorem objTyD_directIface : ∃ n b, _root_.Perennial.reflect.directIfaceN n objTyD = some b := by
  haveI : go.NotLayoutModelled objTyD := ⟨objTyD_notLayoutModelled⟩
  haveI : objTyD ↓u go.StructType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.fields :=
    ⟨go.is_underlying (t := objTyD)⟩
  refine ⟨2, false, _root_.Perennial.reflect.directIfaceN_struct_last (u := go.bool) (k := 1)
    (f := go.FieldDecl go!"Annotated" go.bool) 0 ?_ ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide)⟩
  · unfold github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.fields
    simp only [github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.fieldsUnsealed, List.length_cons, List.length_nil]
    omega
  · unfold github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.fields; rfl
  · show underlying go.bool = go.bool
    exact go.is_underlying
  · show go.layoutModelled go.bool = false
    unfold go.bool; decide
  · simp [go.kindOf, go.bool]

theorem objAtD_new (p : Loc) :
    (p ↦ (zero_val github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj) : IProp GF) ⊢
      |==> objAtD (interface.mkOk (go.GoType.PointerType objTyD) #p) dzero [] := by
  iintro H
  icases (typedPointsto_not_null_dup _ _ _) $$ H with ⟨H, %Hn⟩
  imodintro
  unfold objAtD
  iexists p, (W64 0)
  isplitr
  · ipureintro; exact ⟨rfl, Hn, rfl⟩
  have hz : (zero_val github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj) =
      dzero.toObj (W64 0) := rfl
  rw [← hz]
  iexact H

/-- **The store's `ObjSpec` of the driver.** -/
def driverSpec : ObjSpec GF DObj where
  toObjCodec := driverCodec
  objAt := objAtD
  objAt_ne_nil := objAtD_ne_nil
  objTy := objTyD
  objAt_ptr := objAtD_ptr
  objTy_kind := objTyD_kind
  objTy_notLayoutModelled := objTyD_notLayoutModelled
  newObj := ⟨github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj, inferInstance, inferInstance,
    (inferInstance : IntoValTyped (GF := GF) github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj
      github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty), objAtD_new⟩
  encErr _ := False
  trErr _ := False

theorem driverSpec_tyOk (h : objTyOk) : (driverSpec (GF := GF)).tyOk := h

/-- The store's reading of a stored value through the driver's spec is its codec's (7e-3c's
`refine_list` is stated with `driverCodec.dec`). -/
theorem driverSpec_dec : (driverSpec (GF := GF)).dec = driverCodec.dec := rfl

end defs

end k8s_etcd3
end EtcdGrove
end Perennial
