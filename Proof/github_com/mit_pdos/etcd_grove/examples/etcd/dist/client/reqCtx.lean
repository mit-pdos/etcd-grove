/-
Proof of `Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.reqCtx.lean`: the timeout context
with no outgoing metadata (`client.wp_WithTimeout_bgMdI`, with its innermost `*cancelCtx`), and for the bad principal its token appended (C3); the appended
context's `Err()` returns client errors as every `isContext`'s does (`ctxErrClientAllW_of`).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.reqCtx
public import Spec.google_golang_org.grpc.metadata.AppendToOutgoingContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode etcd_auth client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem reqCtx.wp_proof
    (hWT : context.WithTimeoutBackgroundMd.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Append : metadata.AppendToOutgoingContext.spec (GF := GF) (hG := hG)) :
    reqCtx.spec (GF := GF) (hG := hG) := by
  intro _ _ _ who hAs
  wp_start
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_auto
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bgMdI hWT wp_ErrAny hAs _) $$ []
    as %cctx %cd %cancel ⟨#Hcancel, #Hok, #Hce, #Hctx, #Hnone, #Hlib, #Hinner⟩
  (try wp_auto)
  wp_if_destruct
  · -- the bad principal: its token appended
    ihave #Pmd : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata $$ []
    · iPkgInit
    wp_apply wp_slice_literal (V := GoString) [go!"token", etcd_auth.badToken]
    isplitr
    · ipureintro; rfl
    iintro %ksl ⟨Hksl, -⟩
    simp only [go.arrayLiteralSize, List.foldl, Int.reduceAdd,
      show max (max (2 : Int) 0) 0 = 2 from rfl]
    (try wp_auto)
    ihave #Hout0 := context.outgoingCtxOk_of_libCtxOk cctx $$ Hlib
    wp_apply wp_Append cctx cd _ (DFrac.own 1) go!"token" etcd_auth.badToken none (by unfold metadata.lowerKey; decide) $$ [Hksl]
      as %c' ⟨%ci, %vs, %Hc', #Hctx', #Hinner', #Hout', #HoutC', #Hmd, -⟩
    · iframe; iframe #
    (try wp_auto)
    ihave #Hall := client.ctxErrClientAllW_of wp_ErrAny hAs $$ Pctx
    iunfold client.ctxErrClientAllW at Hall
    iapply HΦ
    isplitr; · iexact Hcancel
    iexists ci, { cd with Values := vs }
    isplitr; · ipureintro; exact Hc'
    isplitr; · iapply ctxOk_of_isContext; iframe Hctx' Hinner' HoutC'
    isplitr; · iapply Hall; iexact Hctx'
    (try simp only [reqMd, ↓reduceIte, *])
    iexact Hmd
  · (try wp_auto)
    iapply HΦ
    iframe #
    simp only [reqMd, Hif, ↓reduceIte]
    iframe Hnone

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
