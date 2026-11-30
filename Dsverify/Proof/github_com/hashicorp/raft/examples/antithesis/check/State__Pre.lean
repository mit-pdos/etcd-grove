/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Pre`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Pre
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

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

set_option goose.wp.extras false in
theorem State.Pre.wp_proof : State.Pre.spec (GF := GF) (hG := hG) := by
  intro p s k
  wp_start as ⟨#Hs, %Hpre⟩
  obtain ⟨Hk0, Hk1⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hn : sint.Z k < s.cfg.server.length := Hk1
  icases intsRO_at _ _ k (by rw [HWf.len_currentTerm]; exact ⟨Hk0, hn⟩) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
  icases intsRO_at _ _ k (by rw [HWf.len_voteTerm]; exact ⟨Hk0, hn⟩) $$ HVoteTerm with ⟨%wvt, #Hvt, %Hvtv⟩
  ihave #Hvf := strsRO_at _ _ k (by rw [HWf.len_voteFor]; exact ⟨Hk0, hn⟩) $$ HVoteFor
  icases logsRO_at _ _ k (by rw [HWf.len_log]; exact ⟨Hk0, hn⟩) $$ HLog with ⟨%lv, #Hlv, #Hl⟩
  icases confirmedsRO_at _ _ k (by rw [HWf.len_confirmed]; exact ⟨Hk0, hn⟩) $$ HConfirmed with ⟨%cv, #Hcv, %Hcr⟩
  icases logsRO_at _ _ k (by rw [HWf.len_snap]; exact ⟨Hk0, hn⟩) $$ HSnap with ⟨%sv, #Hsv, #Hsn⟩
  icases intsRO_at _ _ k (by rw [HWf.len_base]; exact ⟨Hk0, hn⟩) $$ HBase with ⟨%wb, #Hb, %Hbv⟩
  ihave %Hlen := logRO_len lv _ $$ Hl
  wpx
  wp_apply wp_load_at g.CurrentTerm' k wct Hk0 $$ [Hct]
  · iexact Hct
  wpx
  wp_apply wp_load_at g.VoteTerm' k wvt Hk0 $$ [Hvt]
  · iexact Hvt
  wpx
  wp_apply wp_load_at g.VoteFor' k _ Hk0 $$ [Hvf]
  · iexact Hvf
  try iintro -
  wpx
  wp_apply wp_load_at g.Log' k lv Hk0 $$ [Hlv]
  · iexact Hlv
  wpx
  wp_apply wp_load_at g.Confirmed' k cv Hk0 $$ [Hcv]
  · iexact Hcv
  wpx
  wp_apply wp_load_at g.Snap' k sv Hk0 $$ [Hsv]
  · iexact Hsv
  wpx
  wp_apply wp_load_at g.Base' k wb Hk0 $$ [Hb]
  · iexact Hb
  wpx
  iapply HΦ
  iunfold undoOwn
  iexists _
  iframe «$r0»
  unfold State.pre
  isplitr
  · ipureintro
    exact ⟨Hctv, Hvtv, rfl, by rw [Hlen], Hcr, Hbv⟩
  iframe Hsn
  isplitr
  · iapply logRO_nil
  isplitr
  · iapply factsRO_nil
  iapply votesRO_nil

end proof

end HraftCheck
end EtcdGrove
end Perennial
