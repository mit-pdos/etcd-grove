/-
`format(f, x...)` of protobuf's `internal/errors` (`errors.go:70`), without arguments.
Lean-first (real start-up, 2026-12-24).
-/
module

public import Proof.google_golang_org.protobuf.internal.errors.Base
public import Proof.fmt.SprintfPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove.pberrors

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section x
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.protobuf.internal.errors.Assumptions]

/-- `format(f)` is `fmt.Sprintf(f)`: a format in the verified subset that needs no argument. -/
abbrev format.spec : Prop :=
  ∀ (f : GoString) (ps : List _root_.Perennial.fmt.Piece),
  f = _root_.Perennial.fmt.encode ps → _root_.Perennial.fmt.Fits ps [] → _root_.Perennial.fmt.NoQuote ps →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.internal.errors }}
    (App (App (Val (@! google_golang_org.protobuf.internal.errors.format)) (Val #f)) (Val #slice.nil))
  {{ RET #(_root_.Perennial.fmt.render ps []); (True : IProp GF) }}

end x

end EtcdGrove.pberrors
end Perennial
