/-
**A failed listen's error can be read** (`resErr_errReadable`): the error of an operation of the net extension that has no deadline
(`net.Listen`) is `errReadable`, so `errors.AsType` and `Error()` can be called on it. It is an `*net.OpError`, whose `Unwrap` gives
`poll.ErrNetClosing` or an `*os.SyscallError`, whose `Unwrap` gives a nonzero `Errno`. (`netErrOk` says that its methods return, not what it
wraps.) A linking module (`CLAUDE.md`, "Import tiers"): it uses the net package's `OpError.Unwrap`.
-/
module

public import Proof.net.ListenerTcpLinked
public import Proof.errors.ErrReadable
public import Net.Proof.net.OpError__Unwrap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]
variable [π : NetProtoGS]

/-- `(*os.SyscallError).Unwrap` returns its `Err`. -/
theorem os.SyscallError.Unwrap.wp_proofRo (p : Loc) (v : _root_.Perennial.os.SyscallError) :
    {{ (p ↦□ v : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType _root_.Perennial.os.SyscallError.ty) go!"Unwrap" #p)) (Val #()))
    {{ RET #v.Err'; True }} := by
  wp_start as #Hv
  iStructNamed Hv
  wp_auto
  iapply HΦ
  itrivial

/-- The tree of an `*os.SyscallError` around a nonzero `Errno`. -/
theorem sysErr_errTreeAs (nm : GoString → Prop) (e : GoInterface) : net.sysErr (GF := GF) nm e ⊢ errTreeAs e := by
  iintro #H
  iunfold net.sysErr at H
  icases H with ⟨%p, %name, %n, %h, #Hp⟩
  obtain ⟨rfl, -, hn⟩ := h
  have hen : errnoErr n = interface.mkOk syscall.Errno.ty #n := by
    unfold errnoErr; simp only [hn, ↓reduceIte]
  iapply errTreeAs_wrap _root_.Perennial.os.SyscallError.ty p (interface.mkOk syscall.Errno.ty #n)
  · err_method
  · err_method
  isplitr
  · imodintro
    iintro %Φ !> - HΦ
    wp_apply os.SyscallError.Unwrap.wp_proofRo p _ $$ Hp
    iapply HΦ
    itrivial
  · rw [← hen]
    iapply errTreeAs_errno n hn

/-- The tree of `poll.ErrNetClosing`: a leaf. -/
theorem closedErr_errTreeAs : ⊢ errTreeAs (GF := GF) net.closedErr := by
  unfold net.closedErr interface.mkOk
  iapply errTreeAs_leaf
  · refine ⟨?_, ?_, ?_⟩ <;> err_method
  · intro X h
    unfold internal.poll.errNetClosing.ty at h
    cases h

/-- See the file header. -/
theorem resErr_errReadable (k : NetErr) (op : GoString) (src addr : GoInterface) (nm : GoString → Prop) (err : GoInterface) :
    syscall.errnoOk (GF := GF) ∗ net.resErr (some k) op src addr none nm err ⊢ errReadable (GF := GF) err := by
  iintro ⟨#Hsys, #HE⟩
  ihave #Hok := resErr_netErrOk k op src addr none nm err net.edTyped_none $$ [$Hsys $HE]
  iunfold net.resErr at HE
  icases HE with ⟨%e, #Hop, #Hk, -, -, -⟩
  iunfold net.opErr at Hop
  icases Hop with ⟨%pe, %nw, %h, #Hpe⟩
  obtain ⟨rfl, -⟩ := h
  ihave #Hf : fmtErrorOk (GF := GF) (interface.mkOk (go.GoType.PointerType net.OpError.ty) #pe) $$ []
  · iunfold netErrOk at Hok
    icases Hok with ⟨%ii, %hii, #Hf, -⟩
    rw [hii.1]
    iexact Hf
  ihave #Ht : errTreeAs (GF := GF) e $$ []
  · cases k
    · iunfold net.kindErr at Hk
      icases Hk with %he
      rw [he]
      iapply closedErr_errTreeAs
    · iunfold net.kindErr at Hk
      iexfalso; iexact Hk
    · iunfold net.kindErr at Hk
      iapply sysErr_errTreeAs nm e $$ Hk
  unfold interface.mkOk
  iapply errReadable_intro _ (by err_method)
  isplitr
  · iexact Hf
  iapply errTreeAs_wrap net.OpError.ty pe e
  · err_method
  · err_method
  isplitr
  · imodintro
    iintro %Φ !> - HΦ
    wp_apply net.OpError.Unwrap.wp_proof pe _ $$ Hpe
    iapply HΦ
    itrivial
  · iexact Ht

end proof

end EtcdGrove
end Perennial
