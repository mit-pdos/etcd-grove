/-
The proof of `grpc.chainUnaryClientInterceptors` (`Spec/google_golang_org/grpc/chainUnaryClientInterceptors.lean`).
-/
module

public import Spec.google_golang_org.grpc.chainUnaryClientInterceptors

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

theorem grpc.chainUnaryClientInterceptors.wp_proof :
    grpc.chainUnaryClientInterceptors.spec (GF := GF) (hG := hG) := by
  intro cc d
  wp_start as ⟨Hd, %Hc⟩
  wp_auto
  wp_if_destruct
  · -- `unaryInt` nil: no interceptor, `nil`
    rw [Hc]
    wp_auto
    rw [← Hif]
    iapply HΦ
    iexact Hd
  · -- `unaryInt` non-nil: `[unaryInt]`, of length one: `interceptors[0]`
    wp_apply wp_slice_literal (V := GoFunc) [d.unaryInt']
    isplitr
    · ipureintro; rfl
    iintro %pl ⟨Hpl, Hplc⟩
    try wp_auto
    ihave Hn := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
    rw [Hc]
    wp_apply wp_slice_append $$ [$Hpl $Hplc $Hn] as %s' ⟨Hs, Hcap, -⟩
    try wp_auto
    ihave %Hlen := ownSlice_len _ _ _ $$ Hs
    have hl : s'.len = W64 1 := by
      obtain ⟨h1, h2⟩ := Hlen
      simp only [List.length_singleton, List.append_nil] at h1
      word
    rw [hl]
    wp_auto
    rw [hl]
    wp_auto
    rw [hl]
    simp only [show sint.Z (W64 0) < sint.Z (W64 1) by decide, ↓reduceIte]
    wp_apply (wp_load_slice_index (V := GoFunc) s' (sint.Z (W64 0))
      ([d.unaryInt'] ++ []) (DFrac.own 1) d.unaryInt' (by decide)) $$ [$Hs] as Hs
    · ipureintro; rfl
    try wp_auto
    iapply HΦ
    iexact Hd

end proof

end EtcdGrove
end Perennial
