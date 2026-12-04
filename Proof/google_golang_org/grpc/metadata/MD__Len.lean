/-
Proof of `Spec/google_golang_org/grpc/metadata/MD__Len.lean` over the real body (#81 stage A11,
2026-12-04): `len(md)`, `0` for a `nil` map. Lean-first.
-/
module

public import Spec.google_golang_org.grpc.metadata.MD__Len

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode google_golang_org.grpc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.metadata.Assumptions]

theorem metadata.MD.Len.wp_proof : metadata.MD.Len.spec (GF := GF) (hG := hG) := by
  intro l dl md m dq
  wp_start as ⟨Hl, Hm⟩
  haveI : go.NotInterface (go.GoType.MapType go.string (go.GoType.SliceType go.string)) :=
    ⟨trivial⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  icases Hm with (⟨%Hnil, %Hm0⟩ | Hm)
  · subst Hnil Hm0
    wp_auto
    rw [GMap.map_size_empty]
    iapply HΦ
    iframe
    ileft
    ipureintro
    exact ⟨rfl, rfl⟩
  · wp_apply (wp_map_len (K := GoString) (V := GoSlice) md m dq) $$ [$Hm] as Hm
    (try wp_auto)
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
