/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `setPending`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setPending
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem setPending.wp_proof : setPending.spec (GF := GF) (hG := hG) := by
  intro a xs k v x
  wp_start as ⟨#Ha, #Hv, %Hk⟩
  ihave #Ha0 := Ha
  iunfold pendingRO at Ha0
  icases Ha0 with ⟨%ps, #Hps, #Hpu⟩
  ihave %Hpl := ownSlice_len $$ Hps
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hpu
  have h0 : sint.Z (W64 0) = 0 := rfl
  wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    unfold setPending setAt
    rw [ite_eq_left (by omega)]
    iexact Ha
  iapply wp_fupd
  try wp_auto
  wp_apply wp_slice_make2 (V := Loc) a.len $$ [] as %out ⟨Hout, -⟩
  · ipureintro; exact Hpl.2
  try wp_auto
  wp_apply wp_slice_copy out _ a ps DFrac.discard $$ [Hout Hps] as %c ⟨-, Hout, -⟩
  · iframe Hout Hps
  rw [copy_full ps _ _ Hpl.1]
  try wp_auto
  ihave %Hol := ownSlice_len $$ Hout
  have hk0 : 0 ≤ sint.Z k := by omega
  have hko : sint.Z k < sint.Z out.len := by have := Hk; rw [← Hl, Hol.1] at this; word
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z out.len from ⟨hk0, hko⟩))]
  wp_apply wp_store_slice_index out (sint.Z k) ps v $$ [Hout] as Hout
  · iframe Hout; ipureintro; exact ⟨hk0, by rw [Hl]; exact Hk⟩
  try wp_auto
  imod ownSlice_persist $$ Hout with #Hout
  imodintro
  iapply HΦ
  unfold setPending setAt
  rw [ite_eq_right (by omega)]
  iunfold pendingRO
  iexists _
  iframe Hout
  iapply bigSepL2_set (fun p u => factPtrRO (GF := GF) p u) ps xs _ v x (by have := Hk; omega)
  iframe Hpu Hv

end proof

end HraftCheck
end EtcdGrove
end Perennial
