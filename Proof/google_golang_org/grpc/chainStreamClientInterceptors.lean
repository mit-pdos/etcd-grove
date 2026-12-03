/-
The proof of `grpc.chainStreamClientInterceptors` (`Spec/google_golang_org/grpc/chainStreamClientInterceptors.lean`).
-/
module

public import Spec.google_golang_org.grpc.chainStreamClientInterceptors

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.chainStreamClientInterceptors.wp_proof :
    grpc.chainStreamClientInterceptors.spec (GF := GF) (hG := hG) := by
  intro cc d
  wp_start as ⟨Hd, %Hc⟩
  wp_auto
  wp_if_destruct
  · -- `streamInt` nil: `[defaultStreamInterceptor]`, of length one: it
    rw [Hc]
    try wp_auto
    wp_apply wp_slice_literal (V := GoFunc)
      [(functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)]
    isplitr
    · ipureintro; rfl
    iintro %pl ⟨Hpl, Hplc⟩
    try wp_auto
    ihave Hn := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
    ihave Hnc := ownSliceCap_nil (V := GoFunc) (GF := GF)
    wp_apply (wp_slice_append (V := GoFunc) slice.nil [] _
      [(functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)] (DFrac.own 1)) $$ [$Hn $Hnc $Hpl] as %s ⟨Hs, Hcap, -⟩
    try wp_auto
    ihave %Hlen := ownSlice_len _ _ _ $$ Hs
    have hl : s.len = W64 1 := by
      obtain ⟨h1, h2⟩ := Hlen
      simp only [List.length_singleton, List.nil_append] at h1
      word
    rw [hl]
    wp_auto
    rw [hl]
    wp_auto
    rw [hl]
    simp only [show sint.Z (W64 0) < sint.Z (W64 1) by decide]
    wp_apply (wp_load_slice_index (V := GoFunc) s (sint.Z (W64 0))
      ([] ++ [(functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)]) (DFrac.own 1)
      _ (by decide)) $$ [$Hs] as Hs
    · ipureintro; rfl
    try wp_auto
    iapply HΦ
    isplitl [Hd]
    · rw [Hc]
      iexact Hd
    iunfold streamChainIs
    ileft
    ipureintro
    exact ⟨Hif, rfl⟩
  · -- `streamInt` non-nil: `[streamInt, defaultStreamInterceptor]`: the chaining closure
    wp_apply wp_slice_literal (V := GoFunc) [d.streamInt']
    isplitr
    · ipureintro; rfl
    iintro %pl ⟨Hpl, Hplc⟩
    try wp_auto
    ihave Hn := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
    rw [Hc]
    wp_apply wp_slice_append $$ [$Hpl $Hplc $Hn] as %s' ⟨Hs, Hcap, -⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoFunc)
      [(functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)]
    isplitr
    · ipureintro; rfl
    iintro %pl2 ⟨Hpl2, Hplc2⟩
    try wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hpl2] as %s ⟨Hs, Hcap, -⟩
    try wp_auto
    ihave %Hlen := ownSlice_len _ _ _ $$ Hs
    have hl : s.len = W64 2 := by
      obtain ⟨h1, h2⟩ := Hlen
      simp only [List.length_append, List.length_singleton, List.length_nil] at h1
      word
    rw [hl]
    wp_auto
    rw [hl]
    iapply wp_fupd
    wp_auto
    imod ownSlice_persist _ _ _ $$ Hs with #Hs
    ipersist interceptors
    imodintro
    iapply HΦ
    isplitl [Hd]
    · rw [Hc]
      iexact Hd
    iunfold streamChainIs
    iright
    isplitr
    · ipureintro; exact Hif
    iexists interceptors_ptr, s
    isplitr
    · ipureintro; rfl
    simp only [List.append_nil, List.singleton_append]
    iframe #

end proof

end EtcdGrove
end Perennial
