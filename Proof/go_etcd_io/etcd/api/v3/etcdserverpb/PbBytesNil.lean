/-
**A decoded `bytes` field's slice, `nil` when its content is empty** (#37 (B), 2026-12-04, pb37-h-nil): the
real `Unmarshal` leaves a proto3 `bytes` field without presence `nil` when it is empty (`CopyBytesOrNil`'s post,
`vs = [] → s = slice.nil`; the zero struct's field is `nil`; `MergeFrom` stores only a non-empty source's
copy). `bytesNilOwn s xs` is the field's resource in a decoding state (`rangeReqDecSt`, `delRangeReqDecSt`,
`cmpDecSt`): the slice owned whole with that fact, so that the steps which do not touch the field carry it
unchanged. Instance-internal: what a client sees is each type's `<t>BytesNil` (frozen cells), from its
`<t>DecC_freeze`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbOwned

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A decoded `bytes` field's slice**: owned whole, holding `xs`, `nil` when `xs` is empty. -/
def bytesNilOwn (s : GoSlice) (xs : List w8) : IProp GF :=
  iprop(s ↦* xs ∗ ⌜xs = [] → s = slice.nil⌝)

open Iris.ProofMode in
theorem bytesNilOwn_intro (s : GoSlice) (xs : List w8) (h : xs = [] → s = slice.nil) :
    s ↦* xs ⊢ bytesNilOwn (GF := GF) s xs := by
  unfold bytesNilOwn
  iintro H
  iframe H
  ipureintro; exact h

theorem bytesNilOwn_of_ne (s : GoSlice) (xs : List w8) (h : xs ≠ []) :
    s ↦* xs ⊢ bytesNilOwn (GF := GF) s xs :=
  bytesNilOwn_intro s xs (fun e => absurd e h)

open Iris.ProofMode in
/-- The zero struct's field. -/
theorem bytesNilOwn_nil : ⊢ bytesNilOwn (GF := GF) slice.nil [] := by
  unfold bytesNilOwn
  isplitr
  · iapply ownSlice_nil
  · ipureintro; intro _; rfl

end defs

end EtcdPb
end EtcdGrove
end Perennial
