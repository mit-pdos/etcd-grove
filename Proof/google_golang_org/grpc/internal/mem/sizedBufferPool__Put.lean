/-
Proof of `Spec/google_golang_org/grpc/internal/mem/sizedBufferPool__Put.lean` (grpc-mem, 2026-12-03), over
Perennial's linked `sync.Pool.Put`.
-/
module

public import Spec.google_golang_org.grpc.internal.mem.sizedBufferPool__Put
public import Perennial.Proof.sync.Link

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

theorem grpc.internal.mem.sizedBufferPool__Put.wp_proof :
    grpc.internal.mem.sizedBufferPool__Put.spec (GF := GF) (hG := hG) := by
  intro l size d k
  wp_start as ⟨#Hp, Hb⟩
  unfold grpc.internal.mem.isSizedPool
  icases Hp with ⟨%z, #Hds, #Hsz, #Hsync, #Hpool⟩
  unfold grpc.internal.mem.ownBuf
  icases Hb with ⟨%sl, %bs, Hd, Hsl, Hcap, %Hlen⟩
  wp_auto
  wp_if_destruct
  · wp_end
  · wp_apply sync.Pool.wp_Put $$ [Hd Hsl Hcap]
    · iframe #
      unfold grpc.internal.mem.sizedElem
      iexists d, sl, bs
      iframe
      ipureintro; refine ⟨rfl, ?_⟩; word
    wp_end

end proof

end EtcdGrove
end Perennial
