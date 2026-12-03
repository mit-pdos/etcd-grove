/-
Proof of `Spec/google_golang_org/grpc/mem/buffer__Ref.lean` (grpc-mem, 2026-12-03): `refs.Add(1)` in the
buffer's invariant; the reference's credit (`1/2^31` of `γc`) bounds the counter below `2^31 - 1`, and a
share `1/2^32` is taken from the invariant for the new reference.
-/
module

public import Spec.google_golang_org.grpc.mem.buffer__Ref
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Std.Qextra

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

theorem grpc.mem.buffer__Ref.wp_proof : grpc.mem.buffer__Ref.spec (GF := GF) (hG := hG) := by
  intro l k1 k2 bs
  wp_start as H
  rw [grpc.mem.memRootBuf_unseal]
  unfold grpc.mem.memRootBufDef
  icases H with ⟨%γa, %γc, %sl, %d, %p, %Hnn, #Hinv, Hsh, Hcr, #Hpool, #Hm, #Ha, #Hs⟩
  icases (grpc.mem.creditTok_split γc k1 k2).1 $$ Hcr with ⟨Hc0, Hc1, Hc2⟩
  wp_auto
  wp_apply_core sync.atomic.Int32.wp_Add (l.[google_golang_org.grpc.mem.buffer, go!"refs"]) (W32 1)
    $$ [] [-]
  · iexact Ha
  iinv Hinv with Hbody Hclose
  all_goals (try exact (fun _ _ => CoPset.mem_full))
  iunfold grpc.mem.memInv at Hbody
  icases Hbody with (⟨%r, %D, >Href, >%Hb, >HC, >HshI, >Hod, >Hpl, >Hdd, Hcap⟩ | >Hdead)
  · icombine Hc0 HC gives %Hv
    obtain ⟨Hv, -⟩ := Hv
    rw [grpc.mem.fracC_add] at Hv
    have hD := grpc.mem.fracN_le _ _ _ Hv
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑grpc.mem.memN from Std.LawfulSet.empty_subset)
    iintro Hcl2
    inext
    iexists _
    iframe Href
    iintro Href
    ihave HC := grpc.mem.ghostVar_fracC_merge γc (D - 1) 0 (D + 1 - 1) (by omega) $$ [HC Hc0]
    · iframe
    icases (grpc.mem.memShare_fracA_split γa l sl bs (2 ^ 32 - (r + 1) - 1) 0 (2 ^ 32 - r - 1)
      (by omega)).1 $$ HshI with ⟨HshI, Hsh2⟩
    imod Hcl2 with -
    imod Hclose $$ [Href HC HshI Hod Hpl Hdd Hcap] with -
    · inext
      iunfold grpc.mem.memInv
      ileft
      iexists r + 1, D + 1
      have e : (W32 (r : Int) + W32 1) = W32 ((r + 1 : Nat) : Int) := by word
      rw [e]
      iframe
      ipureintro; omega
    imodintro
    wp_auto
    wp_if_destruct
    · exfalso; word
    iapply HΦ
    isplitl [Hsh Hc1]
    · iexists γa, γc, sl, d, p
      iframe; iframe #; ipureintro; exact Hnn
    · iexists γa, γc, sl, d, p
      iframe; iframe #; ipureintro; exact Hnn
  · unfold grpc.mem.memShare
    icases Hsh with ⟨Hg, -⟩
    icombine Hdead Hg gives %Hv
    exfalso; exact Qp_one_add_not_le _ Hv.1

end proof

end EtcdGrove
end Perennial
