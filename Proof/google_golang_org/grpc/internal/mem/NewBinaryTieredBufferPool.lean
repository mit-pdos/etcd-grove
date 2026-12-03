/-
Proof of `Spec/google_golang_org/grpc/internal/mem/NewBinaryTieredBufferPool.lean` (grpc-mem, 2026-11-26).
-/
module

public import Spec.google_golang_org.grpc.internal.mem.NewBinaryTieredBufferPool
public import Spec.google_golang_org.grpc.internal.mem.newBinaryTiered
public import Spec.google_golang_org.grpc.internal.mem.newSizedBufferPool
public import Spec.google_golang_org.grpc.internal.mem.sizedBufferPool__Get
public import Spec.google_golang_org.grpc.internal.mem.sizedBufferPool__Put
public import Spec.google_golang_org.grpc.internal.mem.SimpleBufferPool__Get
public import Spec.google_golang_org.grpc.internal.mem.SimpleBufferPool__Put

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

/-- A `*sizedBufferPool` of size `size` serves sizes up to `size`. -/
theorem grpc.internal.mem.isPoolUpTo_sized
    (wp_Get : grpc.internal.mem.sizedBufferPool__Get.spec (GF := GF) (hG := hG))
    (wp_Put : grpc.internal.mem.sizedBufferPool__Put.spec (GF := GF) (hG := hG))
    (l : Loc) (size : w64) :
    grpc.internal.mem.isSizedPool (GF := GF) l size ⊢
      grpc.internal.mem.isPoolUpTo
        (interface.mk (go.GoType.PointerType google_golang_org.grpc.internal.mem.sizedBufferPool.ty) #l)
        (sint.Z size) := by
  iintro #Hp
  unfold grpc.internal.mem.isPoolUpTo
  isplitl
  · imodintro
    iintro %n %Hn %Φ
    imodintro
    iintro - HΦ
    wp_apply wp_Get l size n Hn.1 Hn.2 $$ [] as %d Hd
    · iframe #
    iapply HΦ; iexact Hd
  · imodintro
    iintro %d %k %Φ
    imodintro
    iintro Hd HΦ
    wp_apply wp_Put l size d k $$ [Hd]
    · iframe #; iexact Hd
    iapply HΦ; itrivial

/-- A `*SimpleBufferPool` serves sizes up to `fm`: any `fm ≤ -1` (no `Get`), or up to `fallbackMax`
given `SimpleBufferPool.Get`'s spec. -/
theorem grpc.internal.mem.isPoolUpTo_simple
    (fm : Int)
    (wp_Get : fm ≤ -1 ∨ (fm ≤ grpc.internal.mem.fallbackMax ∧
      grpc.internal.mem.SimpleBufferPool__Get.spec (GF := GF) (hG := hG)))
    (wp_Put : grpc.internal.mem.SimpleBufferPool__Put.spec (GF := GF) (hG := hG))
    (l : Loc) :
    grpc.internal.mem.isSimplePool (GF := GF) l ⊢
      grpc.internal.mem.isPoolUpTo
        (interface.mk (go.GoType.PointerType google_golang_org.grpc.internal.mem.SimpleBufferPool.ty) #l)
        fm := by
  iintro #Hp
  unfold grpc.internal.mem.isPoolUpTo
  isplitl
  · imodintro
    iintro %n %Hn %Φ
    imodintro
    iintro - HΦ
    rcases wp_Get with hfm | ⟨hfm, wp_Get⟩
    · exfalso; omega
    wp_apply wp_Get l n Hn.1 (Int.le_trans Hn.2 hfm) $$ [] as %d Hd
    · iframe #
    iapply HΦ; iexact Hd
  · imodintro
    iintro %d %k %Φ
    imodintro
    iintro Hd HΦ
    wp_apply wp_Put l d k $$ [Hd]
    · iframe #; iexact Hd
    iapply HΦ; itrivial

set_option goose.wp.extras true in
theorem grpc.internal.mem.NewBinaryTieredBufferPool.wp_proof
    (wp_newBinaryTiered : grpc.internal.mem.newBinaryTiered.spec (GF := GF) (hG := hG))
    (wp_newSizedBufferPool : grpc.internal.mem.newSizedBufferPool.spec (GF := GF) (hG := hG))
    (wp_sizedGet : grpc.internal.mem.sizedBufferPool__Get.spec (GF := GF) (hG := hG))
    (wp_sizedPut : grpc.internal.mem.sizedBufferPool__Put.spec (GF := GF) (hG := hG))
    (wp_simplePut : grpc.internal.mem.SimpleBufferPool__Put.spec (GF := GF) (hG := hG)) :
    grpc.internal.mem.NewBinaryTieredBufferPool.spec (GF := GF) (hG := hG) := by
  intro s xs fm Hxs Hlen Hfm
  wp_start as Hs
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.google_golang_org.grpc.internal.mem $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, -, #Hsync, -⟩
  wp_auto
  wp_apply (IntoValTyped.wp_alloc (V := google_golang_org.grpc.internal.mem.SimpleBufferPool)
    (t := google_golang_org.grpc.internal.mem.SimpleBufferPool.ty) _) as %sp Hsp
  iStructNamed Hsp
  imod sync.init_Pool (sp.[google_golang_org.grpc.internal.mem.SimpleBufferPool, go!"pool"])
    (zeroValDef : sync.Pool) iprop(True) grpc.internal.mem.simpleElem ⊤ rfl $$ [pool] with #Hpool
  · iframe pool
    iapply sync.newSpec_of_true
    ileft; ipureintro; rfl
  ipersist shouldZero
  ihave #Hsimple : grpc.internal.mem.isSimplePool sp $$ []
  · unfold grpc.internal.mem.isSimplePool; iexists true; iframe #
  ihave #Hfb := grpc.internal.mem.isPoolUpTo_simple fm Hfm wp_simplePut sp $$ Hsimple
  wp_apply wp_newBinaryTiered _ _ fm s xs Hxs Hlen $$ [Hs] as %l #Hl
  · iframe Hs; iframe #
    isplitl []
    · unfold grpc.internal.mem.isTier; iexists _; iframe #; ipureintro; rfl
    imodintro
    iintro %n %Ψ %Hn HΨ
    wp_auto
    wp_apply wp_newSizedBufferPool $$ [] as %p #Hp
    iapply HΨ
    unfold grpc.internal.mem.isTier
    iexists _
    isplitr
    · ipureintro; rfl
    iapply grpc.internal.mem.isPoolUpTo_sized wp_sizedGet wp_sizedPut $$ Hp
  wp_end

end proof

end EtcdGrove
end Perennial
