/-
Proof of `Spec/google_golang_org/grpc/mem/Buffer__Len.lean` (grpc-mem, 2026-12-03): by the receiver's
case.
-/
module

public import Spec.google_golang_org.grpc.mem.Buffer__Len
public import Spec.google_golang_org.grpc.mem.SliceBuffer__Len
public import Spec.google_golang_org.grpc.mem.emptyBuffer__Len
public import Spec.google_golang_org.grpc.mem.buffer__Len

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

theorem grpc.mem.Buffer__Len.wp_proof
    (wp_S : grpc.mem.SliceBuffer__Len.spec (GF := GF) (hG := hG))
    (wp_E : grpc.mem.emptyBuffer__Len.spec (GF := GF) (hG := hG))
    (wp_B : grpc.mem.buffer__Len.spec (GF := GF) (hG := hG)) :
    grpc.mem.Buffer__Len.spec (GF := GF) (hG := hG) := by
  intro b k bs
  iintro %Φ H HΦ
  iunfold grpc.mem.memBuf at H
  icases H with (⟨%sl, %dq, %Hb, Hs⟩ | %Hb | ⟨%l, %Hb, Hr⟩)
  · subst Hb
    ihave %Hl := ownSlice_len _ _ _ $$ Hs
    wp_apply wp_S sl
    have e : sl.len = W64 bs.length := by word
    rw [e]
    iapply HΦ
    iapply grpc.mem.memBuf_sliceBuffer $$ Hs
  · obtain ⟨rfl, rfl⟩ := Hb
    wp_apply wp_E _
    iapply HΦ
    unfold grpc.mem.memBuf
    iright; ileft
    ipureintro; exact ⟨rfl, rfl⟩
  · subst Hb
    wp_apply wp_B l k bs $$ [Hr] as Hr
    · iexact Hr
    iapply HΦ
    unfold grpc.mem.memBuf
    iright; iright
    iexists l
    iframe Hr
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
