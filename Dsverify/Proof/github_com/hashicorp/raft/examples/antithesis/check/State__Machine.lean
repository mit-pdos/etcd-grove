/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.Machine`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Machine
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Concat
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Parts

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

theorem State.Machine.wp_proof (wp_SubSeq : SubSeq.spec (GF := GF) (hG := hG))
    (wp_Concat : Concat.spec (GF := GF) (hG := hG)) :
    State.Machine.spec (GF := GF) (hG := hG) := by
  intro p s k n l
  wp_start as ⟨#Hs, %H⟩
  obtain ⟨Hk0, Hk1, ⟨b, hb, hw⟩, Hl⟩ := H
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  have hkn := sint_nat_cast Hk0
  have hkl : sint.nat k < s.log.length := by rw [HWf.len_log]; omega
  have hks : sint.nat k < s.snap.length := by rw [HWf.len_snap]; omega
  icases logsRO_at g.Log' s.log k ⟨Hk0, by rw [HWf.len_log]; exact Hk1⟩ $$ HLog with ⟨%v, #Hva, #Hv⟩
  icases logsRO_at g.Snap' s.snap k ⟨Hk0, by rw [HWf.len_snap]; exact Hk1⟩ $$ HSnap with ⟨%u, #Hua, #Hu⟩
  ihave %Hul := logRO_len u _ $$ Hu
  have hsw := (State.Within.snap hw) _ (getElem!_mem hks)
  have hlw := (State.Within.log hw) _ (getElem!_mem hkl)
  unfold State.machine at Hl
  obtain ⟨r, hr, hl⟩ := bind_ok Hl
  cases hl
  have hrl := subSeq_len hr
  unfold logWithin at hsw hlw
  unfold numBound at hb
  wp_auto
  wp_apply wp_load_at _ _ u Hk0 $$ [Hua]
  · iexact Hua
  try iintro -
  try wp_auto
  wp_apply wp_load_at _ _ v Hk0 $$ [Hva]
  · iexact Hva
  try iintro -
  try wp_auto
  wp_apply wp_load_at _ _ u Hk0 $$ [Hua]
  · iexact Hua
  try iintro -
  try wp_auto
  wp_apply wp_SubSeq v _ (u.len + W64 1) n r $$ [Hv] as %w #Hw
  · iframe Hv; ipureintro
    rw [show sint.Z (u.len + W64 1) = (s.snap[sint.nat k]!.length : Int) + 1 by rw [← Hul]; word]
    exact hr
  try wp_auto
  wp_apply wp_Concat u _ w r $$ [Hu Hw] as %c #Hc
  · iframe Hu Hw; ipureintro; omega
  try wp_auto
  iapply HΦ
  iexact Hc

end proof

end HraftCheck
end EtcdGrove
end Perennial
