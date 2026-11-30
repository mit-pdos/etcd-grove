/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `Run` (`check.go`), as etcd's
checker's: `NewChecker`, `Next` on each report until a verdict, `End`; the loop invariant the
budget of the reports taken (`CheckLaws.run_step_of`, from `StepWithin` and `GCWithin`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Run
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.NewChecker
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Checker__Next
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Checker__End
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.CheckLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
set_option linter.unusedSimpArgs false
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem Run.wp_proof
    (wp_NewChecker : NewChecker.spec (GF := GF) (hG := hG))
    (wp_Next : Checker.Next.spec (GF := GF) (hG := hG))
    (wp_End : Checker.End.spec (GF := GF) (hG := hG))
    (step_within : StepWithin) (gc_within : GCWithin) (init0_within : Init0Within) :
    Run.spec (GF := GF) (hG := hG) := by
  intro cp cfg sl evs v
  wp_start as ⟨#Hc, #Hevs, %Hcb, %Hsb, %Hrun⟩
  unfold run at Hrun
  obtain ⟨cF, hcF, Hrun⟩ := bind_ok Hrun
  have hW0 := init0_within cfg Hcb
  wp_auto
  wp_apply wp_NewChecker cp cfg $$ [Hc] as %c0 Hc0
  · iframe Hc; ipureintro; exact Hcb
  try wp_auto
  iunfold eventsRO at Hevs
  icases Hevs with ⟨%ps, #Hps, #Hpe⟩
  ihave %Hl := ownSlice_len $$ Hps
  ihave %Hl2 := BigSepL2.bigSepL2_length $$ Hpe
  irename «$res0» => Hres
  ihave IH : iprop(∃ (n : w64) (y : Loc) (ck : Checker),
      "i" ∷ i_ptr ↦ n ∗ "ev" ∷ ev_ptr ↦ y ∗ "Hck" ∷ checkerOwn c0 ck ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len ∧
        ck.nextAll (evs.drop (sint.nat n)) = .ok cF ∧ ck.done = false ∧
        ck.state.Within (1 + ((evs.take (sint.nat n)).map Event.weight).sum)⌝)
      $$ [i ev Hc0]
  · iexists _, _, _
    iframe
    ipureintro
    rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, List.take_zero]
    exact ⟨by word, by word, hcF, rfl, hW0⟩
  wp_for IH
  obtain ⟨hn0, hn1, hfold, hdone, hWk⟩ := Hn
  wp_if_destruct
  · have Hlt : sint.nat n < ps.length := by rw [Hl.1]; word
    have Hlt' : sint.nat n < evs.length := by omega
    obtain ⟨y', Hy'⟩ : ∃ z, ps[sint.nat n]? = some z := ⟨_, List.getElem?_eq_getElem Hlt⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard y' hn0 $$ [Hps] as -
    · isplitr
      · iexact Hps
      ipureintro; exact Hy'
    try wp_auto
    icases bigSepL2_at _ ps evs (sint.nat n) Hlt' $$ Hpe with ⟨%x, %Hx, #Hex⟩
    rw [Hy'] at Hx; cases Hx
    have hev : evs[sint.nat n]! = evs[sint.nat n] := getElem!_pos evs (sint.nat n) Hlt'
    rw [List.drop_eq_getElem_cons Hlt'] at hfold
    obtain ⟨ck', hnext, hdT, hdF⟩ := CheckLaws.nextAll_cons hfold
    have hBF := CheckLaws.run_boundedFor Hlt' Hsb hWk
    rw [← hev] at hnext hBF
    wp_apply wp_Next c0 ck y' evs[sint.nat n]! ck' $$ [Hck Hex]
    · iframe Hck Hex; ipureintro; exact ⟨fun _ => hBF, hnext⟩
    iintro Hck
    iunfold checkerOwn at Hck
    icases Hck with ⟨%g, Hp, #Hs, #Hv, %Hd⟩
    obtain ⟨Hd, Hk⟩ := Hd
    icases typedPointsto_not_null_dup _ _ _ $$ Hp with ⟨Hp, %Hpn⟩
    iStructNamed Hp
    try wp_auto
    rw [Hd]
    ihave Hck : checkerOwn c0 ck' $$ [State Done Verdict GCs At KeepNotes Notes]
    · iunfold checkerOwn
      iexists g
      isplitl [State Done Verdict GCs At KeepNotes Notes]
      · iapply typedPointsto_combine _ _ _ Hpn
        simp only [TypedPointsto.typedPointstoDef, named, Hd]
        iframe
      iframe Hs Hv
      ipureintro; exact ⟨Hd, Hk⟩
    cases hd' : ck'.done
    · have hW' := CheckLaws.run_step_of step_within gc_within Hlt' Hsb hdone hWk
        (by rw [← hev]; exact hnext) hd'
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, ck'
      iframe
      ipureintro
      have h1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      rw [h1]
      exact ⟨by word, by word, hdF hd', hd', hW'⟩
    · try wp_auto
      wp_for_post
      have hc := hdT hd'
      subst hc
      try wp_auto
      wp_apply wp_End c0 _ v $$ [Hck] as %r ⟨#Hr, -⟩
      · iframe Hck; ipureintro; exact ⟨fun h => (by rw [hd'] at h; cases h), Hrun⟩
      try wp_auto
      iapply HΦ
      iexact Hr
  · have hnx : sint.nat n = evs.length := by have := Hl.1; word
    rw [hnx, List.drop_length] at hfold
    unfold Checker.nextAll at hfold
    simp only [pure_ok, Except.ok.injEq] at hfold
    subst hfold
    rw [hnx] at hWk
    try wp_auto
    wp_apply wp_End c0 _ v $$ [Hck] as %r ⟨#Hr, -⟩
    · iframe Hck; ipureintro; exact ⟨fun _ => CheckLaws.run_bounded Hsb hWk, Hrun⟩
    try wp_auto
    iapply HΦ
    iexact Hr

end proof

end HraftCheck
end EtcdGrove
end Perennial
