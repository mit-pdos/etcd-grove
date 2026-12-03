/-
Proof of `Spec/google_golang_org/grpc/mem/NewBuffer.lean` (grpc-mem, 2026-12-03): a capacity at most
1 KiB gives a `SliceBuffer`; otherwise a `*buffer` from `newBuffer`, set up as a root with `refs = 1`, and
its invariant allocated (the reference's share `1/2^32` and `memRefMax` credits).
-/
module

public import Spec.google_golang_org.grpc.mem.NewBuffer
public import Spec.google_golang_org.grpc.mem.IsBelowBufferPoolingThreshold
public import Spec.google_golang_org.grpc.mem.newBuffer
public import Perennial.Proof.sync.atomic.Link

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

theorem grpc.mem.NewBuffer.wp_proof
    (wp_IsBelow : grpc.mem.IsBelowBufferPoolingThreshold.spec (GF := GF) (hG := hG))
    (wp_newBuffer : grpc.mem.newBuffer.spec (GF := GF) (hG := hG)) :
    grpc.mem.NewBuffer.spec (GF := GF) (hG := hG) := by
  intro d sl bs p
  wp_start as ⟨Hd, Hsl, Hcap, #Hpool⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.google_golang_org.grpc.mem $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, -, -, #Hsync, #Hatomic, -⟩
  wp_auto
  wp_apply wp_IsBelow sl.cap
  wp_if_destruct
  · iapply HΦ
    iapply grpc.mem.memBuf_sliceBuffer $$ Hsl
  wp_apply wp_newBuffer as %l ⟨%v, Hl⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hnn⟩
  iStructNamed Hl
  try wp_auto
  generalize hrv : v.refs' = R at *
  obtain ⟨⟨⟩, w⟩ := R
  wp_apply_core sync.atomic.Int32.wp_Store (l.[google_golang_org.grpc.mem.buffer, go!"refs"]) (W32 1)
    $$ [] [-]
  · iexact Hatomic
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hcl
  inext
  iexists w
  rw [sync.atomic.ownInt32_unseal]
  unfold sync.atomic.ownInt32Def
  iframe refs
  iintro Href
  imod Hcl with -
  imod (ghostVar_alloc (GF := GF) ()) with ⟨%γa, Hga⟩
  imod (ghostVar_alloc (GF := GF) ()) with ⟨%γc, Hgc⟩
  icases grpc.mem.credit_init γc $$ Hgc with ⟨HC, Hcr⟩
  icases grpc.mem.memShare_init γa l sl bs $$ [Hga data rootBuf Hsl] with ⟨HshI, Hsh⟩
  · unfold grpc.mem.memShare; iframe
  imod inv_alloc grpc.mem.memN ⊤ (grpc.mem.memInv l γa γc sl bs d p)
    $$ [Href HC HshI origData pool Hd Hcap] with #Hinv
  · inext
    unfold grpc.mem.memInv
    ileft
    iexists 1, 2
    rw [sync.atomic.ownInt32_unseal]
    unfold sync.atomic.ownInt32Def
    iframe
    ipureintro; decide
  imodintro
  wp_auto
  iapply HΦ
  unfold grpc.mem.memBuf
  iright; iright
  iexists l
  isplitr
  · ipureintro; rfl
  rw [grpc.mem.memRootBuf_unseal]
  unfold grpc.mem.memRootBufDef
  iexists γa, γc, sl, d, p
  iframe
  iframe #
  ipureintro; exact Hnn

end proof

end EtcdGrove
end Perennial
