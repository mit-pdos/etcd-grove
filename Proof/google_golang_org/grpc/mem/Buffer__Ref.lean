/-
Proof of `Spec/google_golang_org/grpc/mem/Buffer__Ref.lean` (grpc-mem, 2026-12-03): by the receiver's
case (a `SliceBuffer`'s bytes are made read-only to be shared).
-/
module

public import Spec.google_golang_org.grpc.mem.Buffer__Ref
public import Spec.google_golang_org.grpc.mem.SliceBuffer__Ref
public import Spec.google_golang_org.grpc.mem.emptyBuffer__Ref
public import Spec.google_golang_org.grpc.mem.buffer__Ref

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

theorem grpc.mem.Buffer__Ref.wp_proof
    (wp_S : grpc.mem.SliceBuffer__Ref.spec (GF := GF) (hG := hG))
    (wp_E : grpc.mem.emptyBuffer__Ref.spec (GF := GF) (hG := hG))
    (wp_B : grpc.mem.buffer__Ref.spec (GF := GF) (hG := hG)) :
    grpc.mem.Buffer__Ref.spec (GF := GF) (hG := hG) := by
  intro b k1 k2 bs
  iintro %Φ H HΦ
  iunfold grpc.mem.memBuf at H
  icases H with (⟨%sl, %dq, %Hb, Hs⟩ | %Hb | ⟨%l, %Hb, Hr⟩)
  · subst Hb
    imod ownSlice_persist sl dq bs $$ Hs with #Hs
    wp_apply wp_S sl
    iapply HΦ
    isplitl []
    · iapply grpc.mem.memBuf_sliceBuffer $$ Hs
    · iapply grpc.mem.memBuf_sliceBuffer $$ Hs
  · obtain ⟨rfl, rfl⟩ := Hb
    wp_apply wp_E _
    iapply HΦ
    unfold grpc.mem.memBuf
    isplitl []
    · iright; ileft; ipureintro; exact ⟨rfl, rfl⟩
    · iright; ileft; ipureintro; exact ⟨rfl, rfl⟩
  · subst Hb
    wp_apply wp_B l k1 k2 bs $$ [Hr] as ⟨H1, H2⟩
    · iexact Hr
    iapply HΦ
    unfold grpc.mem.memBuf
    isplitl [H1]
    · iright; iright; iexists l; iframe H1; ipureintro; rfl
    · iright; iright; iexists l; iframe H2; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
