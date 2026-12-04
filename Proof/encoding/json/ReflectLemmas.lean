/-
Pure lemmas about the reflect model's type queries that the element dispatch's proofs
(`Codec/ptrCodec.lean`, `Codec/unmarshalElems.lean`) share: a defs module, since a proof imports no
proof (CLAUDE.md, "Import tiers").
-/
module

public import Proof.encoding.json.Registry

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions] [reflect.Assumptions]

theorem kindOf_pointer (E : go.GoType) : go.kindOf (go.PointerType E) = some 22 := by
  simp [go.kindOf]

theorem directIfaceN_pointer (E : go.GoType) :
    reflect.directIfaceN 1 (go.PointerType E) = some true := by
  simpa [reflect.directKind] using
    reflect.directIfaceN_of_kind (t := go.PointerType E) (u := go.PointerType E) 0
      (kindOf_pointer E) (by omega) (by omega)

theorem typeQuery_elem_pointer (E : go.GoType) :
    go.typeQuery .elem (go.PointerType E) 0 = some #(go.tok E) := by
  have h : underlying (go.PointerType E) = go.PointerType E := go.is_underlying
  simp [go.typeQuery, h, go.layoutModelled]


/-- `go.tok`, folded back. -/
theorem tok_fold (t : go.GoType) : interface.mkOk (go.PointerType t) #null = go.tok t := rfl

theorem typeQuery_elem_slice (T E : go.GoType) [T ↓u go.SliceType E] [go.NotLayoutModelled T] :
    go.typeQuery .elem T 0 = some #(go.tok E) := by
  have h : underlying T = go.SliceType E := go.is_underlying
  have hm : go.layoutModelled T = false := go.NotLayoutModelled.not_layout_modelled
  simp [go.typeQuery, h, hm]

theorem kindOf_slice (E : go.GoType) : go.kindOf (go.SliceType E) = some 23 := by
  simp [go.kindOf]

theorem zero_bool : zero_val Bool = false := rfl

end lemmas

end encoding.json
end Perennial
