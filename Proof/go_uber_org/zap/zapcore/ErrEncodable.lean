/-
Errors zap can encode (`zapcore.errEncodable`), from what the specs of the functions that return them say: an error a program can
read (`errReadable`), an error of bbolt's storage (`storageErr`). For the fields of `Logger.Fatal`.
-/
module

public import Spec.go_uber_org.zap.zapcore.CoreOk
public import Proof.errors.ErrReadable
public import Proof.errors.StorageError

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem zapcore.errEncodable_of_readable (err : GoInterface) : errReadable (GF := GF) (hG := hG) err ⊢ zapcore.errEncodable (GF := GF) (hG := hG) err := by
  cases err with
  | nil => unfold errReadable; iintro %h; exact h.elim
  | ok ii =>
    unfold errReadable zapcore.errEncodable
    iintro ⟨#H, %h, -⟩
    iframe H
    ipureintro; intro ii' he; cases he; exact h

theorem zapcore.errEncodable_of_readableOrNil (err : GoInterface) (h : err ≠ GoInterface.nil) :
    errReadableOrNil (GF := GF) err ⊢ zapcore.errEncodable err := by
  cases err with
  | nil => exact absurd rfl h
  | ok ii =>
    unfold errReadableOrNil
    exact zapcore.errEncodable_of_readable (GF := GF) (hG := hG) (sem := sem) (GoInterface.ok ii)

variable [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions] [syscall.Assumptions] [io.fs.Assumptions]

theorem zapcore.errEncodable_of_storage (err : GoInterface) : storageErr (GF := GF) err ⊢ zapcore.errEncodable err := by
  unfold storageErr zapcore.errEncodable
  iintro ⟨#H, #Hc⟩
  iframe H
  unfold storageCause storageBaseCause storageExistPath fmt.wrapsTo os.errnoPathErr
  icases Hc with ((%h | ⟨%e, %he, (%h | ⟨%pe, %op, %path, %h, -⟩)⟩ | ⟨%pe, %xe, %h, -⟩) | ⟨%ei, %c, %h, ⟨%l, %hw, -⟩, -⟩)
  · obtain ⟨x, rfl⟩ := h
    ipureintro; intro ii hi; unfold esErr interface.mkOk at hi; cases hi; err_method
  · subst h
    ipureintro; intro ii hi
    unfold errnoErr at hi; simp only [he, ↓reduceIte, interface.mkOk] at hi; cases hi; err_method
  · subst h
    ipureintro; intro ii hi; unfold interface.mkOk at hi; cases hi; err_method
  · subst h
    ipureintro; intro ii hi; unfold interface.mkOk at hi; cases hi; err_method
  · subst h hw
    ipureintro; intro ii hi; cases hi; err_method

/-- An error of a known shape (`osErrKnown`), known to `fmt`. -/
theorem zapcore.errEncodable_of_known (err : GoInterface) (h : err ≠ GoInterface.nil) :
    fmtErrorOkOrNil (GF := GF) err ∗ osErrKnown err ⊢ zapcore.errEncodable err := by
  iintro ⟨#H, #Hk⟩
  iapply zapcore.errEncodable_of_storage
  unfold storageErr
  isplitr
  · cases err with
    | nil => exact absurd rfl h
    | ok ii => unfold fmtErrorOkOrNil; iexact H
  unfold storageCause storageBaseCause
  iunfold osErrKnown at Hk
  icases Hk with (%hn | Hk)
  · exact absurd hn h
  ileft; iright; ileft; iexact Hk

end lemmas

end EtcdGrove
end Perennial
