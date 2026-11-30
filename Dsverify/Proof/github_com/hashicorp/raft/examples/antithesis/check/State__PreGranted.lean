/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.PreGranted`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PreGranted
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetAdd
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws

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

/-- The step of `State.preGranted`'s fold. -/
def State.PreGranted_G (s : State) (me : Str) (t : Int) (out : SSet) (j : Str) : SSet :=
  if j != me && factsHas s.msgs { type := go!"pregrant", src := j, dst := me, term := t + 1 } then setAdd out j else out

theorem State.PreGranted_eq (s : State) (k : Nat) :
    s.preGranted k = s.cfg.server.foldl (State.PreGranted_G s (s.name k) s.currentTerm[k]!) [s.name k] := rfl

theorem State.PreGranted_G_len (s : State) (me : Str) (t : Int) (o : SSet) (x : Str) :
    (State.PreGranted_G s me t o x).length ≤ o.length + 1 := by
  unfold State.PreGranted_G; split
  · exact setAdd_len o x
  · omega

/-- A fact with no entries, as a Go `Fact` with nil `Entries`. -/
theorem State.PreGranted_factRO (g : G.Fact) (f : Fact) (hr : factRel g f) (he : g.Entries' = slice.nil) (hf : f.entries = []) :
    ⊢ factRO (GF := GF) g f := by
  iunfold factRO
  isplitr
  · ipureintro; exact hr
  rw [he, hf]
  iunfold logRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  ipureintro; exact .nil

theorem State.PreGranted.wp_proof (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_factsHas : factsHas.spec (GF := GF) (hG := hG))
    (wp_SetAdd : SetAdd.spec (GF := GF) (hG := hG)) :
    State.PreGranted.spec (GF := GF) (hG := hG) := by
  intro p s i
  wp_start as ⟨#Hs, %Hi⟩
  obtain ⟨Hi0, Hi1, Hsl, Hbig⟩ := Hi
  unfold bigOk at Hbig
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  iunfold configRO at HCfg
  icases HCfg with ⟨%gc, #Hc, #Hsv, %Hb⟩
  iStructNamed Hc
  iunfold strsRO at Hsv
  ihave %Hsvl := ownSlice_len $$ Hsv
  icases intsRO_at g.CurrentTerm' s.currentTerm i ⟨Hi0, by rw [HWf.len_currentTerm]; exact Hi1⟩ $$ HCurrentTerm with ⟨%w, #Hwa, %Hw⟩
  unfold Config.Bounded numBound at Hsl
  wp_auto
  wp_apply wp_name p s i $$ [Hs]
  · iframe Hs; ipureintro; exact ⟨Hi0, Hi1⟩
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  imod ownSlice_persist $$ Hsl1 with #Hsl1
  try wp_auto
  have hgl : sint.Z gc.Server'.len = s.cfg.server.length := by rw [Hsvl.1]; word
  ihave IH : iprop(∃ (n : w64) (jv : GoString) (ov : GoSlice),
      "i" ∷ i_ptr ↦ n ∗ "j" ∷ j_ptr ↦ jv ∗ "out" ∷ out_ptr ↦ ov ∗
      "Hov" ∷ strsRO ov ((s.cfg.server.take (sint.nat n)).foldl
        (State.PreGranted_G s (s.name (sint.nat i)) s.currentTerm[sint.nat i]!) [s.name (sint.nat i)]) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z gc.Server'.len⌝)
      $$ [i j out]
  · iexists _, _, _
    iframe
    isplitr
    · iunfold strsRO
      rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.foldl_nil]
      iexact Hsl1
    ipureintro
    refine ⟨by word, by word⟩
  wp_for IH
  icases Hov with #Hov
  obtain ⟨hn0, hn1⟩ := Hn
  wp_if_destruct
  · rw [hgl] at Hif
    have hlt : sint.nat n < s.cfg.server.length := by word
    have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    have hp0 : 0 ≤ sint.Z (n + W64 1) := by word
    have hp1 : sint.Z (n + W64 1) ≤ s.cfg.server.length := by word
    obtain ⟨y, hy⟩ : ∃ y, s.cfg.server[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hstep := fold_take_succ (State.PreGranted_G s (s.name (sint.nat i)) s.currentTerm[sint.nat i]!) [s.name (sint.nat i)]
      s.cfg.server (sint.nat n) y hy
    have hol := fold_len_le (State.PreGranted_G s (s.name (sint.nat i)) s.currentTerm[sint.nat i]!)
      (State.PreGranted_G_len s _ _) (s.cfg.server.take (sint.nat n)) [s.name (sint.nat i)]
    have htl : (s.cfg.server.take (sint.nat n)).length = sint.nat n := by
      rw [List.length_take]; omega
    rw [htl, List.length_singleton] at hol
    wp_apply wp_load_index gc.Server' n s.cfg.server y hn0 hy $$ [Hsv]
    · iexact Hsv
    try wp_auto
    by_cases hym : y = s.name (sint.nat i)
    · rw [decide_eq_true hym]
      try wp_auto
      have hG : ∀ o, State.PreGranted_G s (s.name (sint.nat i)) s.currentTerm[sint.nat i]! o y = o := by
        intro o; unfold State.PreGranted_G; rw [← hym, bne_self_eq_false, Bool.false_and]; rfl
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      isplitr
      · rw [hn1', hstep, hG]; iexact Hov
      ipureintro; rw [hgl]; exact ⟨hp0, hp1⟩
    · rw [decide_eq_false hym]
      try wp_auto
      wp_apply wp_load_at _ _ w Hi0 $$ [Hwa]
      · iexact Hwa
      try iintro -
      try wp_auto
      wp_apply wp_factsHas g.Msgs' s.msgs _
          { type := go!"pregrant", src := y, dst := s.name (sint.nat i), term := s.currentTerm[sint.nat i]! + 1 }
          $$ [HMsgs]
      · iframe HMsgs
        iapply State.PreGranted_factRO _ _ ?_ rfl rfl
        unfold factRel; simp only
        refine ⟨trivial, trivial, trivial, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [← Hw]; word
      try wp_auto
      cases hc : factsHas s.msgs
          { type := go!"pregrant", src := y, dst := s.name (sint.nat i), term := s.currentTerm[sint.nat i]! + 1 }
      · have hG : ∀ o, State.PreGranted_G s (s.name (sint.nat i)) s.currentTerm[sint.nat i]! o y = o := by
          intro o; unfold State.PreGranted_G; rw [hc, Bool.and_false]; rfl
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        isplitr
        · rw [hn1', hstep, hG]; iexact Hov
        ipureintro; rw [hgl]; exact ⟨hp0, hp1⟩
      · have hG : ∀ o, State.PreGranted_G s (s.name (sint.nat i)) s.currentTerm[sint.nat i]! o y = setAdd o y := by
          intro o; unfold State.PreGranted_G; rw [hc, show (y != s.name (sint.nat i)) = true from bne_iff_ne.mpr hym, Bool.true_and]; rfl
        try wp_auto
        wp_apply wp_SetAdd ov _ y $$ [Hov] as %u #Hu
        · iframe Hov; ipureintro; omega
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        isplitr
        · rw [hn1', hstep, hG]; iexact Hu
        ipureintro; rw [hgl]; exact ⟨hp0, hp1⟩
  · try wp_auto
    have hnx : sint.nat n = s.cfg.server.length := by
      rw [hgl] at hn1 Hif; word
    rw [hnx, List.take_length]
    rw [State.PreGranted_eq]
    iapply HΦ
    iexact Hov

end proof

end HraftCheck
end EtcdGrove
end Perennial
