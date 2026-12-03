/-
Proof of `Spec/google_golang_org/grpc/mem/buffer__ReadOnlyData.lean` (grpc-mem, 2026-12-03): the
reference's share of `rootBuf` (`l`, not `nil`) and `data`, and of the bytes.
-/
module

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

theorem grpc.mem.buffer__ReadOnlyData.wp_proof :
    grpc.mem.buffer__ReadOnlyData.spec (GF := GF) (hG := hG) := by
  intro l k bs
  wp_start as H
  rw [grpc.mem.memRootBuf_unseal]
  unfold grpc.mem.memRootBufDef
  icases H with ⟨%γa, %γc, %sl, %d, %p, %Hnn, #Hinv, Hsh, Hcr, #Hpool, #Hm, #Ha, #Hs⟩
  unfold grpc.mem.memShare
  icases Hsh with ⟨Hg, Hd, Hr, Hb⟩
  wp_auto
  wp_if_destruct
  · exfalso; exact Hnn (by simpa using Hif)
  iapply HΦ
  iexists _
  iframe Hb
  iintro Hb
  iexists γa, γc, sl, d, p
  iframe
  iframe #
  ipureintro; exact Hnn

end proof

end EtcdGrove
end Perennial
