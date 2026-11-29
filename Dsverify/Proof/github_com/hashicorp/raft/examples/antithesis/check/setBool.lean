/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): the proof of `setBool`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setBool
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws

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

theorem setBool.wp_proof : setBool.spec (GF := GF) (hG := hG) := by
  intro a ps k v
  wp_start as ⟨#Ha, %Hk⟩
  iunfold boolsRO at Ha
  ihave #Hps := Ha
  ihave %Hpl := ownSlice_len $$ Hps
  have h0 : sint.Z (W64 0) = 0 := rfl
  wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    iunfold boolsRO
    unfold setBool setAt
    rw [ite_eq_left (by omega)]
    iexact Ha
  iapply wp_fupd
  try wp_auto
  wp_apply wp_slice_make2 (V := Bool) a.len $$ [] as %out ⟨Hout, -⟩
  · ipureintro; exact Hpl.2
  try wp_auto
  wp_apply wp_slice_copy out _ a ps DFrac.discard $$ [Hout Hps] as %c ⟨-, Hout, -⟩
  · iframe Hout Hps
  rw [copy_full ps _ _ Hpl.1]
  try wp_auto
  ihave %Hol := ownSlice_len $$ Hout
  have hko : sint.Z k < sint.Z out.len := by have := Hk; rw [Hol.1] at this; word
  have hk0 : 0 ≤ sint.Z k := by omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z out.len from ⟨hk0, hko⟩))]
  wp_apply wp_store_slice_index out (sint.Z k) ps v $$ [Hout] as Hout
  · iframe Hout; ipureintro; exact ⟨hk0, Hk⟩
  try wp_auto
  imod ownSlice_persist $$ Hout with #Hout
  imodintro
  iapply HΦ
  iunfold boolsRO
  unfold setBool setAt
  rw [ite_eq_right (by omega)]
  iexact Hout

end proof

end HraftCheck
end EtcdGrove
end Perennial
