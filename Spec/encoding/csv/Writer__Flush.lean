/-
`(*csv.Writer).Flush()`: sends the buffered bytes, or, if the underlying writer fails, a prefix of them (the error is kept).
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.encoding.csv.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.encoding.csv.Assumptions]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

/-- See the file header. -/
abbrev csv.Writer.Flush.spec : Prop :=
  ∀ (w : Loc) (wi : GoInterfaceOk) (J : List w8 → IProp GF) (Ew : GoInterface → IProp GF) (sent pend : List w8) (err : GoInterface),
  {{ csv.ownWriter w wi J Ew sent pend err }}
    (App (Val (w @!! go.GoType.PointerType _root_.Perennial.encoding.csv.Writer.ty @!! go!"Flush")) (Val #()))
  {{ (k : Nat) (e : GoInterface), RET #(); ⌜e = interface.nil → k = pend.length⌝ ∗ csv.ownWriter w wi J Ew (sent ++ pend.take k) (pend.drop k) e }}

end spec

end EtcdGrove
end Perennial
