/-
`(*csv.Writer).fieldNeedsQuotes(field)`, for the delimiter `,`: whether the field is to be quoted. Which, the spec does not say: `Write`'s
spec holds either way.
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
abbrev csv.Writer.fieldNeedsQuotes.spec : Prop :=
  ∀ (w bw : Loc) (field : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.csv ∗ w ↦ _root_.Perennial.encoding.csv.Writer.mk (W32 44) false bw }}
    (App (Val (w @!! go.GoType.PointerType _root_.Perennial.encoding.csv.Writer.ty @!! go!"fieldNeedsQuotes")) (Val #field))
  {{ (b : Bool), RET #b; w ↦ _root_.Perennial.encoding.csv.Writer.mk (W32 44) false bw }}

end spec

end EtcdGrove
end Perennial
