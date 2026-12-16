/-
The proof of `Spec/google_golang_org/grpc/metadata/MD__Set.lean` over grpc's translated body
(`metadata.go:189`): `md[strings.ToLower(k)] = vals`, the key unchanged (`metadata.lowerKey`), after the
early return on no values (not taken).
-/
module

public import Spec.google_golang_org.grpc.metadata.MD__Set
public import Spec.strings.ToLower
public import Proof.google_golang_org.grpc.metadata.OutView

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode google_golang_org.grpc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

theorem metadata.MD.Set.wp_proof
    (wp_ToLower : strings.ToLower.spec (GF := GF) (hG := hG)) :
    metadata.MD.Set.spec (GF := GF) (hG := hG) := by
  intro l dl md m k vals dq vs hk hne
  wp_start as ⟨Hl, Hm, Hvals⟩
  ihave %Hvl := ownSlice_len _ _ _ $$ Hvals
  haveI : go.NotInterface (go.GoType.MapType go.string (go.GoType.SliceType go.string)) :=
    ⟨trivial⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  have hz : vals.len ≠ W64 0 := by
    intro h
    apply hne
    apply List.eq_nil_of_length_eq_zero
    have h1 := Hvl.1
    rw [h] at h1
    rw [h1]; rfl
  wp_if_destruct
  · exact absurd Hif hz
  wp_apply (wp_ToLower k) as %k' %hk'
  have hkk : k' = k := (hk' k hk).2 (metadata.lowersTo_self k)
  subst hkk
  (try wp_auto)
  wp_apply (wp_mapInsert go.string md m k' vals) $$ [$Hm] as Hm
  (try wp_auto)
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
