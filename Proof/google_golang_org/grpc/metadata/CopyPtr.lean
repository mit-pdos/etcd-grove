/-
`metadata.MD.Copy`'s pointer form (c7, 2026-12-04; ledger): `l.Copy()` with `l` a `*MD`, as Goose calls
the value-receiver method on an addressable `MD` (the server stream's `s.header.Copy()`), from the value
form `metadata.MD.Copy.spec` (`Spec/google_golang_org/grpc/metadata/MD__Copy.lean`): Goose's pointer
method loads `*l` and calls the value method (`ptr_Copy_unfold`). The statement is the spec's until
that day. Lean-first.
-/
module

public import Spec.google_golang_org.grpc.metadata.MD__Copy

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode google_golang_org.grpc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.metadata.Assumptions]

/-- `l.Copy()` (`l` a `*MD`, at any fraction, holding `md`): `md.Copy()` (`metadata.MD.Copy.spec`). -/
theorem metadata.MD.Copy.wp_ptr (wp_Copy : metadata.MD.Copy.spec (GF := GF) (hG := hG)) :
    ∀ (l : Loc) (dl : DFrac) (md : GoMap) (m : GMap GoString GoSlice) (dq : DFrac)
      (V : GoString → List GoString) (dv : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗ l ↦{dl} md ∗
        (⌜md = map.nil ∧ m = ∅⌝ ∨ md ↦${dq} m) ∗ [∗map] k ↦ sl ∈ m, sl ↦*{dv} V k }}
      (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.metadata.MD.ty @!! go!"Copy"))
        (Val #()))
    {{ (out : GoMap), RET #out; l ↦{dl} md ∗ (⌜md = map.nil ∧ m = ∅⌝ ∨ md ↦${dq} m) ∗
        ([∗map] k ↦ sl ∈ m, sl ↦*{dv} V k) ∗
        ∃ m' : GMap GoString GoSlice, out ↦$ m' ∗ ⌜∀ k, (m' !! k).isSome = (m !! k).isSome⌝ ∗
          [∗map] k ↦ sl ∈ m', sl ↦* V k }} := by
  intro l dl md m dq V dv
  wp_start as ⟨Hl, Hm, Hvs⟩
  wp_auto
  wp_apply (wp_Copy md m dq V dv) $$ [$Hm $Hvs] as %out ⟨Hm, Hvs, Hout⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
