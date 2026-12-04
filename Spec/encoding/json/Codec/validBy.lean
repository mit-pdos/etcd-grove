/-
`validBy(m, data)` (the encoding/json model's element dispatch, `model.go`, `notes/json-model.md`) at
`m = any(p)`, a `*E` whose `JSONModelScan` (jsongen's, `jsoncodec.Scan`) computes `F`: whether
`data` is one JSON value with whitespace around it (`jsonValid F bs`), as `valid` over a codec.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.Registry

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace encoding.json

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

/-- See the file header. -/
abbrev validBy.spec : Prop :=
  ∀ (F : List w8 → Bool → w64 × w64) (E : go.GoType) (p : Loc)
    (data : GoSlice) (dq : DFrac) (bs : List w8),
  {{ models_lab.jsoncodec.scanOk (GF := GF) F
        (methods (go.PointerType E) go!"JSONModelScan" #p) ∗ data ↦*{dq} bs }}
    (App (App (Val (@! encoding.json.validBy)) (Val #(interface.mkOk (go.PointerType E) #p)))
      (Val #data))
  {{ RET #(decide (models_lab.jsoncodec.jsonValid F bs)); data ↦*{dq} bs }}

end spec

end encoding.json
end Perennial
