/-
Proof of `Spec/google_golang_org/grpc/mem/buffer__Len.lean` (grpc-mem, 2026-12-03).
-/
module

public import Spec.google_golang_org.grpc.mem.buffer__Len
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

theorem grpc.mem.buffer__Len.wp_proof
    (wp_ReadOnlyData : grpc.mem.buffer__ReadOnlyData.spec (GF := GF) (hG := hG)) :
    grpc.mem.buffer__Len.spec (GF := GF) (hG := hG) := by
  intro l k bs
  wp_start as H
  wp_auto
  wp_apply wp_ReadOnlyData l k bs $$ [H] as %sl ⟨%dq, Hb, Hback⟩
  · iexact H
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  have : sl.len = W64 bs.length := by word
  rw [this]
  iapply HΦ
  iapply Hback $$ Hb

end proof

end EtcdGrove
end Perennial
