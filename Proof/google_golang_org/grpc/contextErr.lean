/-
The proof of `grpc.contextErr` (`Spec/google_golang_org/grpc/contextErr.lean`): the switch on the
context's error, against `context`'s two error variables (`context`'s initializer: `Canceled` an
`*errors.errorString`, `DeadlineExceeded` the `deadlineExceededError{}`), then `status.Error` of its
`Error()`, or `status.Errorf` of `nil` with `%v`.
-/
module

public import Spec.google_golang_org.grpc.contextErr
public import Spec.google_golang_org.grpc.status.Errorf
public import Spec.google_golang_org.grpc.status.Error
public import Perennial.Proof.fmt.PureArgs
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

theorem grpc.contextErr.wp_proof
    (wp_Error : status.Error.spec (GF := GF) (hG := hG))
    (wp_Errorf : status.Errorf.spec_args (GF := GF) (hG := hG)) :
    grpc.contextErr.spec (GF := GF) (hG := hG) := by
  intro err
  wp_start as Herr
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hi := _root_.Perennial.context.isInit_access $$ Pctx
  icases Hi with ⟨-, -, -, -, -, ⟨%x, #Hcx, #Hxs⟩, #Hdv, -⟩
  icases Herr with (%hnil | #Hce)
  · subst hnil
    wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.any))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := GoInterface) (t := go.any) [GoInterface.nil]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    ihave Hargs : ([∗list] x;a ∈ [GoInterface.nil];[_root_.Perennial.fmt.Arg.nil],
        _root_.Perennial.fmt.isArg (GF := GF) x a) $$ []
    · iapply BigSepL2.bigSepL2_cons.2
      isplitl
      · simp only [_root_.Perennial.fmt.isArg]; itrivial
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
    wp_apply (wp_Errorf (W32 13) _
        [.lit go!"Unexpected error from context packet: ", .dir none _root_.Perennial.fmt.verb_v] _
        [GoInterface.nil] [.nil] (DFrac.own 1) (by fmt_encode) (by fmt_fits))
      $$ [$Hasl $Hargs] as %e ⟨%s, -, -, -, %hne, #Hok, #Hd, %hty, %hl, #Hc, %hgs⟩
    · ipureintro
      simp only [google_golang_org.grpc.codes.OK]
      exact fun h => absurd (go.intoVal_inj h) (by decide)
    iapply HΦ
    iframe Hok
    isplitr
    · ipureintro; exact ⟨srvEndErr_of_statusErr e hne hty hl, hgs⟩
    iexists s, W32 13
    iframe Hd Hc
    ipureintro
    simp only [google_golang_org.grpc.codes.OK]
    exact fun h => absurd (go.intoVal_inj h) (by decide)
  · iunfold _root_.Perennial.context.isCtxErr at Hce
    icases Hce with (⟨#Hce, %y, %hy, #Hys⟩ | ⟨#Hce, %hy⟩)
    · subst hy
      wp_auto
      rw [method_unfold]
      wp_auto
      wp_apply wp_Error (W32 1) _ $$ [] as %e ⟨%hne, #Hok, #Hd, %hty, %hl, #Hc, %hgs⟩
      · ipureintro
        simp only [google_golang_org.grpc.codes.OK]
        exact fun h => absurd (go.intoVal_inj h) (by decide)
      iapply HΦ
      iframe Hok
      isplitr
      · ipureintro; exact ⟨srvEndErr_of_statusErr e hne hty hl, hgs⟩
      iexists _, W32 1
      iframe Hd Hc
      ipureintro
      simp only [google_golang_org.grpc.codes.OK]
      exact fun h => absurd (go.intoVal_inj h) (by decide)
    · subst hy
      wp_auto
      rw [method_unfold]
      wp_auto
      wp_apply wp_Error (W32 4) _ $$ [] as %e ⟨%hne, #Hok, #Hd, %hty, %hl, #Hc, %hgs⟩
      · ipureintro
        simp only [google_golang_org.grpc.codes.OK]
        exact fun h => absurd (go.intoVal_inj h) (by decide)
      iapply HΦ
      iframe Hok
      isplitr
      · ipureintro; exact ⟨srvEndErr_of_statusErr e hne hty hl, hgs⟩
      iexists _, W32 4
      iframe Hd Hc
      ipureintro
      simp only [google_golang_org.grpc.codes.OK]
      exact fun h => absurd (go.intoVal_inj h) (by decide)

end proof

end EtcdGrove
end Perennial
