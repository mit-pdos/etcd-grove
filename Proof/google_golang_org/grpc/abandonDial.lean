/-
The proof of `grpc.abandonDial` (`Spec/google_golang_org/grpc/abandonDial.lean`): the future's
one receive (`wp_future_await`) gives the pending contract's result, whose connection is `nil` or
closed (`Conn.Close`, `close_au`; its result ignored).
-/
module

public import Spec.google_golang_org.grpc.abandonDial
public import Net.Spec.net.Conn__Close

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [net.Assumptions]
variable [π : NetProtoGS]

theorem grpc.abandonDial.wp_proof (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG)) :
    grpc.abandonDial.spec (GF := GF) (hG := hG) := by
  intro ch γ P
  wp_start as ⟨#Hf, HA, HP⟩
  wp_auto
  wp_apply (wp_future_await (V := google_golang_org.grpc.dialResult) γ ch [P]) $$ [HA]
    as %r %Q %pre %post ⟨%hs, HQ, -⟩
  · iframe Hf HA
  have hQ : Q = P := by
    rcases pre with _ | ⟨x, pre⟩
    · simp only [List.nil_append, List.cons.injEq] at hs; exact hs.1.symm
    · simp only [List.cons_append, List.cons.injEq] at hs
      have := congrArg List.length hs.2; simp at this
  subst hQ
  ihave #Hok := HP $$ HQ
  iunfold dialConnOk at Hok
  icases Hok with (%hn | ⟨%cn, %a, #Hc, #Hcis⟩)
  · (try wp_auto)
    rw [hn]
    (try wp_auto)
    iapply HΦ
    itrivial
  · iunfold net.isConn at Hc
    icases Hc with ⟨%t, %la, %ra, %hc, #Hca⟩
    (try wp_auto)
    rw [hc]
    (try wp_auto)
    rw [hc]
    (try wp_auto)
    wp_apply wp_Close t cn false a la ra (fun _ => iprop(True)) $$ [] as %cerr -
    · iframe Hca
      imod close_au cn false $$ Hcis with ⟨%st, %dd, Hst, Hdd, Hcl⟩
      imodintro
      iexists st, dd
      iframe Hst Hdd
      iintro %r' %st' %d' %Hd Hst Hdd
      imod Hcl $$ %r' %st' %d' %Hd Hst Hdd with -
      imodintro
      itrivial
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
