/-
Proof of `Spec/google_golang_org/grpc/internal/mem/SimpleBufferPool__Put.lean` (grpc-mem, 2026-12-03), over
Perennial's linked `sync.Pool.Put`.
-/
module

public import Spec.google_golang_org.grpc.internal.mem.SimpleBufferPool__Put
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

theorem grpc.internal.mem.SimpleBufferPool__Put.wp_proof :
    grpc.internal.mem.SimpleBufferPool__Put.spec (GF := GF) (hG := hG) := by
  intro l d k
  wp_start as ⟨#Hp, Hb⟩
  unfold grpc.internal.mem.isSimplePool
  icases Hp with ⟨%z, #Hsz, #Hsync, #Hpool⟩
  unfold grpc.internal.mem.ownBuf
  icases Hb with ⟨%sl, %bs, Hd, Hsl, Hcap, %Hlen⟩
  wp_auto
  wp_apply sync.Pool.wp_Put $$ [Hd Hsl Hcap]
  · iframe #
    unfold grpc.internal.mem.simpleElem
    iexists d, sl, bs
    iframe
    ipureintro; rfl
  wp_end

end proof

end EtcdGrove
end Perennial
