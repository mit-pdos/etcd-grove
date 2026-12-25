/-
`csv.NewWriter(w)`: a new writer over `w`, which may be any writer but a `*bufio.Writer` (that one would be used as it is).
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
abbrev csv.NewWriter.spec : Prop :=
  ∀ (wi : GoInterfaceOk) (J : List w8 → IProp GF) (Ew : GoInterface → IProp GF) (sent : List w8)
    (hwi : wi.ty ≠ go.GoType.PointerType _root_.Perennial.bufio.Writer.ty),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.csv ∗ io.streamWriterOk wi J (fun _ => iprop(True)) Ew ∗ J sent }}
    (App (Val (@! _root_.Perennial.encoding.csv.NewWriter)) (Val #(GoInterface.ok wi)))
  {{ (w : Loc), RET #w; csv.ownWriter w wi J Ew sent [] interface.nil }}

end spec

end EtcdGrove
end Perennial
