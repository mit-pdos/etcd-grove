/-
Proof of `Spec/google_golang_org/grpc/mem/Buffer__ReadOnlyData.lean` (grpc-mem, 2026-12-03): by the
receiver's case.
-/
module

public import Spec.google_golang_org.grpc.mem.Buffer__ReadOnlyData
public import Spec.google_golang_org.grpc.mem.SliceBuffer__ReadOnlyData
public import Spec.google_golang_org.grpc.mem.emptyBuffer__ReadOnlyData
public import Spec.google_golang_org.grpc.mem.buffer__ReadOnlyData

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.mem.Assumptions]

theorem grpc.mem.Buffer__ReadOnlyData.wp_proof
    (wp_S : grpc.mem.SliceBuffer__ReadOnlyData.spec (GF := GF) (hG := hG))
    (wp_E : grpc.mem.emptyBuffer__ReadOnlyData.spec (GF := GF) (hG := hG))
    (wp_B : grpc.mem.buffer__ReadOnlyData.spec (GF := GF) (hG := hG)) :
    grpc.mem.Buffer__ReadOnlyData.spec (GF := GF) (hG := hG) := by
  intro b k bs
  iintro %Φ H HΦ
  iunfold grpc.mem.memBuf at H
  icases H with (⟨%sl, %dq, %Hb, Hs⟩ | %Hb | ⟨%l, %Hb, Hr⟩)
  · subst Hb
    wp_apply wp_S sl
    iapply HΦ
    iexists dq
    iframe Hs
    iintro Hs
    iapply grpc.mem.memBuf_sliceBuffer $$ Hs
  · obtain ⟨rfl, rfl⟩ := Hb
    wp_apply wp_E _
    iapply HΦ
    iexists (DFrac.own 1)
    isplitl []
    · iapply ownSlice_nil
    iintro -
    unfold grpc.mem.memBuf
    iright; ileft
    ipureintro; exact ⟨rfl, rfl⟩
  · subst Hb
    wp_apply wp_B l k bs $$ [Hr] as %sl ⟨%dq, Hs, Hback⟩
    · iexact Hr
    iapply HΦ
    iexists dq
    iframe Hs
    iintro Hs
    ihave Hr := Hback $$ Hs
    unfold grpc.mem.memBuf
    iright; iright
    iexists l
    iframe Hr
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
