/-
`(*csv.Writer).Write(record)` of a healthy writer, in the scope of `csv.fits`: buffers the record's text, sends nothing and returns `nil`.
Which text, the spec does not say.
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
abbrev csv.Writer.Write.spec : Prop :=
  ∀ (w : Loc) (wi : GoInterfaceOk) (J : List w8 → IProp GF) (Ew : GoInterface → IProp GF) (sent : List w8) (sl : GoSlice) (dq : DFrac)
    (record : List GoString) (hr : csv.fits record 4096),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.csv ∗ csv.ownWriter w wi J Ew sent [] interface.nil ∗ sl ↦*{dq} record }}
    (App (Val (w @!! go.GoType.PointerType _root_.Perennial.encoding.csv.Writer.ty @!! go!"Write")) (Val #sl))
  {{ (text : List w8), RET #interface.nil; csv.ownWriter w wi J Ew sent text interface.nil ∗ sl ↦*{dq} record }}

end spec

end EtcdGrove
end Perennial
