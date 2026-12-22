/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalCachedPbOwned.lean` (#37 S4.0, 2026-12-03):
`o.Marshal(m)` of a non-nil interface is `o.modelMarshal(nil, modelOf(m))` with `UseCachedSize`
(`wp_modelMarshalCached_owned`, over `PbOwnedOk`), then, for an empty result, `modelEmptyBytes`: `nil` for
a nil `*T` (`PbModelIsNil`), else `emptyBuf[:]`. As `proto.MarshalCachedPb`'s. No axiom.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalCachedPbOwned
public import Proof.google_golang_org.protobuf.proto.PbOwnedWp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

set_option goose.wp.extras true

theorem proto.MarshalCachedPbOwned.wp_proof :
    proto.MarshalCachedPbOwned.spec (GF := GF) (hG := hG) := by
  intro I hok O hown o dq l c hm hs
  have hty := hok.1
  have wp_IsNil := hown.2.2.2.2.2.2.2.2.2.1
  wp_start as ⟨Ho, Hown⟩
  ihave %Hnn := google_golang_org.protobuf.proto_emptyBuf_of_pkgInit $$ Hpkg
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := w8) (GF := GF)
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelMarshalCached_owned I O hown _ rfl rfl l c slice.nil [] hm (by simpa using hs))
    $$ [$Hown $Hnil $Hnilc] as %out ⟨Hown, Hout, Hcap, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hout
  simp only [List.nil_append] at Hlen ⊢
  by_cases h0 : out.len = W64 0
  · have he : pbEncC I c = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [Hlen.1, h0]; rfl
    rw [he]
    simp only [h0, decide_true]
    wp_auto
    wp_func_call
    wp_call
    wp_auto
    wp_apply (wp_IsNil l c) $$ [$Hown] as %r ⟨Hown, %Hr⟩
    cases r
    · wp_auto
      have hp : arrayIndexRef w8 (sint.Z (W64 0))
          (globalAddr google_golang_org.protobuf.proto.emptyBuf) ≠ null :=
        fun h => Hnn (go.arrayIndexRef_null_inv _ _ _ h)
      iapply HΦ
      iframe Ho Hown
      isplitl []
      · iapply ownSlice_empty (DFrac.own 1) _ (by rfl) (by simp only; word)
        iapply array_empty _ _ hp
      isplitl []
      · iapply ownSliceCap_empty _ rfl (by simp only; word)
      ipureintro
      intro _ h
      apply hp
      have := congrArg GoSlice.ptr h
      simpa [slice.nil] using this
    · wp_auto
      iapply HΦ
      iframe Ho Hown
      isplitl []
      · iexact Hnil
      isplitl []
      · iexact Hnilc
      ipureintro
      intro hl
      exact absurd (Hr rfl) hl
  · simp only [h0, decide_false]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    intro _ hn
    subst hn
    exact h0 rfl

end proof

end EtcdGrove
end Perennial
