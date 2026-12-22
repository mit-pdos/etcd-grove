/- Lean-first (no Rocq counterpart).

# An `os` error that `fmt` formats and whose tree is known is `http.errStrOk`

F2b-2 (d), 2026-12-05 (`notes/specs-only/ledger.md`): `os.File.ReadAt.specRacyLt`'s failure arm states
`fmtErrorOk err ∗ osErrKnown err` (a `*PathError` of a nonzero errno); the `io.ReaderAt` contract's error
predicate at bbolt's file (`io.readerAtOk`, F2b-2 (b)) asks `http.errStrOk`, the `Error()` method and
the tree together. `errStrOk_of_osErrKnown` is the step between them.
-/
module

public import Proof.errors.ErrStr
public import Proof.errors.ErrKnown
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [syscall.Assumptions] [os.Assumptions] [errs_sem : _root_.Perennial.errors.Assumptions]

/-- **An error `fmt` formats whose tree is known is `errStrOk`** (from `syscall`'s initialization, which
`errTreeTerm_osErrKnown` takes for the errno's `Is`). -/
theorem errStrOk_of_osErrKnown (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.syscall ⊢
      fmtErrorOk (GF := GF) err -∗ osErrKnown (GF := GF) err -∗ http.errStrOk (GF := GF) err := by
  iintro #Hsys #Hf #Hk
  ihave #Ht := errTreeTerm_osErrKnown err $$ Hsys Hk
  cases err with
  | nil => iapply http.errStrOk_nil
  | ok ei =>
    iunfold fmtErrorOk at Hf
    icases Hf with ⟨%hm, #HM⟩
    unfold http.errStrOk
    iright
    iexists ei
    isplitr
    · ipureintro; rfl
    isplitr
    · iunfold fmt.stringMethodSpec at HM
      iexact HM
    isplitr
    · iunfold errTreeTerm at Ht
      unfold http.errTreeOk
      iintro !> %t %ht
      ihave ⟨%S, %M, HT, %hS⟩ := Ht $$ %t %ht
      iexists S, M
      isplitr
      · ipureintro; exact hS
      iexact HT
    ipureintro; exact hm

/-- **`errStrOk_of_osErrKnown` for an error that may be `nil`** (#88 W3e): what `os.File.Write.wp_proofLongK`/
`wp_emptyK` give (`fmtErrorOkOrNil`, `osErrKnown`) is `errStrOk`. -/
theorem errStrOk_of_osErrKnownOrNil (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.syscall ⊢
      fmtErrorOkOrNil (GF := GF) err -∗ osErrKnown (GF := GF) err -∗ http.errStrOk (GF := GF) err := by
  iintro #Hsys #Hf #Hk
  cases err with
  | nil => iapply http.errStrOk_nil
  | ok ei =>
    iapply errStrOk_of_osErrKnown $$ Hsys [] Hk
    iapply fmtErrorOkOrNil_ne _ (by intro h; cases h) $$ Hf

end lemmas

end EtcdGrove
end Perennial
