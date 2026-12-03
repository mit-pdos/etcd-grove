/-
Proof of `Spec/go_etcd_io/raft/v3/raftpb/jenc_S_uint64.lean` (jsongen's generated code, raftpb's
`json_model_gen.go`), over `models.lab/jsoncodec`'s proved helpers: `null` for nil, else `[`, each
number (`AppendUint`, at most 20 digits) after a comma but the first, `]`.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.jenc_S_uint64
public import Proof.go_etcd_io.raft.v3.raftpb.ConfStateJson
public import Net.Spec.models_lab.jsoncodec.AppendUint
public import Net.Spec.models_lab.jsoncodec.AppendRaw

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

set_option goose.wp.extras true

theorem raftpb.jenc_S_uint64.wp_proof
    (wp_AppendUint : models_lab.jsoncodec.AppendUint.spec (GF := GF) (hG := hG))
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG)) :
    raftpb.jenc_S_uint64.spec (GF := GF) (hG := hG) := by
  intro b bs v dq xs d hd
  wp_start as ⟨Hb, Hcap, Hv⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_AppendRaw $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    try wp_auto
    iapply HΦ
    iexists _
    iframe
    ipureintro
    simp <;> omega
  · wp_if_destruct
    · exfalso
      have : uint.Z (W64 1000) = 1000 := rfl
      omega
    · wp_apply wp_slice_literal (V := w8)
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %b1 ⟨Hb, Hcap, -⟩
      try wp_auto
      wp_pures
      rename_i gip
      irename : (gip ↦ (zero_val w64 : w64)) => gi
      ihave %Hvlen := ownSlice_len _ _ _ $$ Hv
      ihave HI : (∃ (k : w64) (o : GoSlice) (g : w64) (xv : w64) (acc : List w8),
          "i" ∷ i_ptr ↦ k ∗ "gi" ∷ gip ↦ g ∗ "x" ∷ x_ptr ↦ xv ∗ "b" ∷ b_ptr ↦ o ∗
          "Hb" ∷ o ↦* (bs ++ acc) ∗
          "Hcap" ∷ ownSliceCap w8 o (DFrac.own 1) ∗ "Hv" ∷ v ↦*{dq} xs ∗
          "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.nat k ≤ xs.length ∧ acc.length ≤ 1 + 21 * sint.nat k⌝ : IProp GF)
          $$ [i gi x b Hb Hcap Hv]
      · iexists (W64 0), b1, (zero_val w64 : w64), (zero_val w64 : w64), [W8 91]
        simp only [show sint.nat (W64 0) = 0 from rfl]
        iframe
        ipureintro
        exact ⟨by decide, by omega, by simp⟩
      wp_for HI
      by_cases hlt : sint.Z k < sint.Z v.len
      · simp only [hlt, decide_true, ↓reduceIte]
        have hkl : sint.nat k < xs.length := by rw [Hvlen.1]; word
        obtain ⟨xk, Hxk⟩ : ∃ xk, xs[sint.nat k]? = some xk := ⟨_, List.getElem?_eq_getElem hkl⟩
        wp_auto
        simp only [show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z v.len from ⟨Hk.1, hlt⟩]
        wp_apply wp_load_slice_index _ _ _ _ xk Hk.1 $$ [Hv] with Hv
        · iframe; ipureintro; exact Hxk
        try wp_auto
        have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
        have hdl := raftpb.decU64_length_le xk
        wp_if_destruct
        · wp_apply wp_slice_literal (V := w8)
          isplitr
          · ipureintro; rfl
          iintro %lsl2 ⟨Hlsl, -⟩
          wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %o1 ⟨Hb, Hcap, -⟩
          try wp_auto
          wp_apply wp_AppendUint $$ [$Hb $Hcap] as %o2 ⟨Hb, Hcap⟩
          wp_for_post
          iframe
          iexists (k + W64 1), o2, k, xk, (acc ++ [W8 44] ++ models_lab.jsoncodec.decU64 xk)
          iframe
          isplitl [Hb]
          · iapply (models_lab.jsoncodec.slice_pts_eq _ _ _ ?_) $$ Hb
            simp only [List.append_assoc]
          · ipureintro
            refine ⟨by word, by rw [hk1]; omega, ?_⟩
            simp only [List.length_append, List.length_singleton]
            rw [hk1]; omega
        · wp_apply wp_AppendUint $$ [$Hb $Hcap] as %o2 ⟨Hb, Hcap⟩
          wp_for_post
          iframe
          iexists (k + W64 1), o2, k, xk, (acc ++ models_lab.jsoncodec.decU64 xk)
          iframe
          isplitl [Hb]
          · iapply (models_lab.jsoncodec.slice_pts_eq _ _ _ ?_) $$ Hb
            simp only [List.append_assoc]
          · ipureintro
            refine ⟨by word, by rw [hk1]; omega, ?_⟩
            simp only [List.length_append]
            rw [hk1]; omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        try wp_auto
        wp_apply wp_slice_literal (V := w8)
        isplitr
        · ipureintro; rfl
        iintro %lsl2 ⟨Hlsl, -⟩
        wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %o1 ⟨Hb, Hcap, -⟩
        try wp_auto
        iapply HΦ
        iexists _
        iframe
        ipureintro
        have hke : sint.nat k = xs.length := by rw [Hvlen.1] at Hk ⊢; word
        simp only [List.length_append, List.length_singleton]
        omega

end proof

end EtcdGrove
end Perennial
