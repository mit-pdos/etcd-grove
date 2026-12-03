/-
Proof of `Spec/google_golang_org/grpc/internal/mem/BinaryTieredBufferPool__Put.lean` (grpc-mem, 2026-12-03).
-/
module

public import Spec.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__Put
public import Spec.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__poolForPut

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
variable [package_sem : google_golang_org.grpc.internal.mem.Assumptions]

theorem grpc.internal.mem.BinaryTieredBufferPool__Put.wp_proof
    (wp_poolForPut : grpc.internal.mem.BinaryTieredBufferPool__poolForPut.spec (GF := GF) (hG := hG)) :
    grpc.internal.mem.BinaryTieredBufferPool__Put.spec (GF := GF) (hG := hG) := by
  intro l fm d k
  wp_start as ⟨#Hb, Hd⟩
  unfold grpc.internal.mem.ownBuf
  icases Hd with ⟨%sl, %bs, Hd, Hsl, Hcap, %Hlen⟩
  ihave %Hcw := ownSliceCap_wf _ _ $$ Hcap
  wp_auto
  wp_apply wp_poolForPut l fm sl.cap (by omega) $$ [] as %p #Hp
  · iexact Hb
  unfold grpc.internal.mem.isPoolUpTo
  icases Hp with ⟨%m, -, #HP⟩
  ihave #HPd := HP $$ %d %k
  wp_apply HPd $$ [Hd Hsl Hcap]
  · unfold grpc.internal.mem.ownBuf
    iexists sl, bs
    iframe
    ipureintro; exact Hlen
  wp_end

end proof

end EtcdGrove
end Perennial
