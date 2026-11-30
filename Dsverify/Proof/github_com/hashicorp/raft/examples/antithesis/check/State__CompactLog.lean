/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.CompactLog`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__CompactLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftActLaws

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

theorem State.CompactLog.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG)) :
    State.CompactLog.spec (GF := GF) (hG := hG) := by
  intro p s k b o
  wp_start as ⟨#Hs, %Hk⟩
  obtain ⟨hk0, hkn, Ho⟩ := Hk
  subst Ho
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  icases intsRO_at g.Base' s.base k (by rw [HWf.len_base]; exact ⟨hk0, hkn⟩) $$ HBase with ⟨%w, #Hw, %Hwv⟩
  icases logsRO_at g.Snap' s.snap k (by rw [HWf.len_snap]; exact ⟨hk0, hkn⟩) $$ HSnap with ⟨%v, #Hv, #Hvl⟩
  ihave %Hvlen := logRO_len v _ $$ Hvl
  try wp_auto
  wp_apply wp_load_at g.Base' k w hk0 $$ [Hw]
  · iexact Hw
  try iintro -
  try wp_auto
  wp_if_destruct
  · -- `b > s.Base[k]`
    wp_apply wp_load_at g.Snap' k v hk0 $$ [Hv]
    · iexact Hv
    try iintro -
    try wp_auto
    wp_if_destruct
    · -- `b <= len(s.Snap[k])`
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      try wp_auto
      wp_apply wp_setInt g.Base' s.base k b $$ [HBase] as %u #Hu
      · iframe HBase; ipureintro; rw [HWf.len_base]; exact hkn
      try wp_auto
      wp_apply wp_set_base q s u (setInt s.base (sint.Z k) (sint.Z b)) (by unfold setInt; rw [setAt_length, HWf.len_base]) $$ [Hq Hu] as Hq
      · iframe Hq Hu
      try wp_auto
      iapply HΦ
      unfold State.compactLog
      rw [if_neg (nd_false (by omega)), if_neg (nd_false (by omega)), hk]
      simp only [succOwn]
      iframe Hq
    · try wp_auto
      iapply HΦ
      unfold State.compactLog
      rw [if_neg (nd_false (by omega)), if_pos (nd_true (by omega))]
      simp only [succOwn]; ipureintro; trivial
  · try wp_auto
    iapply HΦ
    unfold State.compactLog
    rw [if_pos (nd_true (by omega))]
    simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
