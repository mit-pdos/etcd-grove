/-
The slice route of `Marshal` for a caller (#85 M1, 2026-12-04): `marshalElemsAt J v` (`Registry.lean`,
the last case of `marshalVia`) for `v` an unnamed `[]*T` whose `*T` has the generated
`JSONModelMarshalPtr`, from `marshalElems.spec` and the caller's contract `J` at `v`: `J.enc v Ψ`
holds the slice's elements (`elemPre`: each `null`, or with its method's contract and resource) and,
given them back, `Ψ` of the slice's encoding (`sliceBytes`). A lemma over the spec (a defs module):
a proof that needs it takes `marshalElems.spec` as a callee.
-/
module

public import Spec.encoding.json.Codec.marshalElems

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

/-- **`Marshal` of a `[]*T` through its elements' methods**: if `J.enc` at the slice `v` gives its
elements (`s ↦*{dq}` their pointers, each `elemPre`) and takes them back for `Ψ` of the slice's
encoding, then `marshalElems` meets `J` at `v` (with the package initialized). -/
theorem marshalElemsAt_slice (wp_marshalElems : marshalElems.spec (GF := GF) (hG := hG))
    (J : models_lab.jsoncodec.JsonCodec GF) (T : go.GoType) (s : GoSlice)
    (hT : go.typeSetContains (go.PointerType T) encoding.json.modelMarshalerPtr.ty = true)
    (henc : ∀ Ψ, J.enc (interface.mkOk (go.SliceType (go.PointerType T)) #s) Ψ ⊢
      ∃ (dq : DFrac) (es : List (Loc × List w8)) (R : Nat → IProp GF),
        s ↦*{dq} (es.map Prod.fst) ∗ ([∗list] i ↦ e ∈ es, elemPre T e.1 e.2 (R i)) ∗
        ((s ↦*{dq} (es.map Prod.fst) ∗ [∗list] i ↦ e ∈ es, elemPre T e.1 e.2 (R i)) -∗
          Ψ (some (sliceBytes s (es.map Prod.snd))))) :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.json ⊢
      marshalElemsAt J (interface.mkOk (go.SliceType (go.PointerType T)) #s) := by
  unfold marshalElemsAt
  iintro #Hinit %Ψ %Φ Henc Hk
  ihave ⟨%dq, %es, %R, Hs, Hel, Hback⟩ := henc Ψ $$ Henc
  iapply (wp_marshalElems.2 T s dq es R hT) $$ [Hs Hel]
  · iframe; try iexact Hinit
  inext
  iintro %b ⟨Hb, Hbc, Hs, Hel⟩
  icases Hk with ⟨Hk, -⟩
  iapply Hk $$ Hb Hbc
  iapply Hback
  iframe

end lemmas

end encoding.json
end Perennial
