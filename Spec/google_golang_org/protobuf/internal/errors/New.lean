/-
`New(f, x...)` of protobuf's `internal/errors` (`errors.go:19`), without arguments.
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

/-- `New(f)` returns a new `*prefixError` that holds the formatted text. -/
abbrev New.spec : Prop :=
  ∀ (f : GoString) (ps : List _root_.Perennial.fmt.Piece),
  f = _root_.Perennial.fmt.encode ps → _root_.Perennial.fmt.Fits ps [] → _root_.Perennial.fmt.NoQuote ps →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.internal.errors }}
    (App (App (Val (@! google_golang_org.protobuf.internal.errors.New)) (Val #f)) (Val #slice.nil))
  {{ (l : Loc),
      RET #(interface.ok ⟨go.GoType.PointerType google_golang_org.protobuf.internal.errors.prefixError.ty, #l⟩ : GoInterface);
      (l ↦ ({ s' := _root_.Perennial.fmt.render ps [] } : google_golang_org.protobuf.internal.errors.prefixError) : IProp GF) }}

end x

end EtcdGrove.pberrors
end Perennial
