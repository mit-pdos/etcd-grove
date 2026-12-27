/-
Proof of `Spec/google_golang_org/grpc/grpclog/internal/combineLoggers.lean`, over `io.MultiWriter`'s spec. (p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import Spec.google_golang_org.grpc.grpclog.internal.combineLoggers
public import Perennial.Proof.io.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.grpclog.internal.Assumptions]

theorem grpclog.internal.combineLoggers.wp_proof (wp_MultiWriter : io.MultiWriter.spec (GF := GF) (hG := hG)) :
    grpclog.internal.combineLoggers.spec (GF := GF) (hG := hG) := by
  intro lower higher
  wp_start as ⟨#Hl, #Hh⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #HI := _root_.Perennial.io.isInit_access $$ Hio
  iNamed HI
  wp_auto
  -- `lower == io.Discard`
  rcases lower with li | _
  case' ok => by_cases h : li.ty = _root_.Perennial.io.discard.ty
  all_goals (try simp only [h, ↓reduceIte])
  all_goals wp_auto
  · iapply HΦ; iexact Hh
  -- `higher == io.Discard`
  all_goals
    rcases higher with hi | _
    case' ok => by_cases h' : hi.ty = _root_.Perennial.io.discard.ty
    all_goals (try simp only [h', ↓reduceIte])
    all_goals wp_auto
    all_goals first
      | (iapply HΦ; iexact Hl; done)
      | (wp_apply wp_slice_literal (V := GoInterface) [_, _]
         isplitr
         · ipureintro; rfl
         iintro %a ⟨Hsl, -⟩
         try wp_auto
         wp_apply wp_MultiWriter _ _ [_, _] $$ [Hsl] as %w ⟨-, #Hw⟩
         · iframe Hsl
           iframe #
         try wp_auto
         iapply HΦ
         iexact Hw)

end proof

end EtcdGrove
end Perennial
