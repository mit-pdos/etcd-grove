/-
**The generated codecs' invalid-UTF-8 error is neither context variable's value** (#91, landing B, 2026-12-23): once
`context` is initialized, `context.Canceled` holds an `*errors.errorString` and `context.DeadlineExceeded` a
`deadlineExceededError{}`; the error is a `*pbcodec.Error`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalErrOk
public import Perennial.Proof.context.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [_root_.Perennial.context.Assumptions]

/-- See the file header. -/
theorem pbUtf8Err_notCtx (l : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      (□ ∀ c : GoInterface, globalAddr _root_.Perennial.context.Canceled ↦□ c -∗
        ⌜c ≠ interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #l⌝) ∗
      (□ ∀ c : GoInterface, globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ c -∗
        ⌜c ≠ interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #l⌝) := by
  iintro #Pctx
  ihave Hci : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply _root_.Perennial.context.isInit_access $$ Pctx
  iNamed Hci
  icases HCanceledCell with ⟨%x, #Hx, -⟩
  isplitl
  · iintro !> %c #Hc
    icombine Hc Hx gives %Heq
    subst Heq
    ipureintro
    intro h
    simp [interface.mkOk, models_lab.pbcodec.Error.ty, _root_.Perennial.errors.errorString.ty] at h
  · iintro !> %c #Hc
    icombine Hc HDeadlineExceededTy gives %Heq
    subst Heq
    ipureintro
    intro h
    simp [interface.mkOk, models_lab.pbcodec.Error.ty, _root_.Perennial.context.deadlineExceededError.ty] at h

end proof

end EtcdGrove
end Perennial
