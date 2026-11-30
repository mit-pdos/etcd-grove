/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `Checker.End` (`check.go`):
the verdict reached, or the `GC` steps due in the last state (`gcLoop`), then `Accepted`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Checker__End
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__GCDue
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__GC
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.violated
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

theorem Checker.End.wp_proof
    (wp_violated : violated.spec (GF := GF) (hG := hG))
    (wp_GCDue : State.GCDue.spec (GF := GF) (hG := hG))
    (wp_GC : State.GC.spec (GF := GF) (hG := hG))
    (gc_within : GCWithin) :
    Checker.End.spec (GF := GF) (hG := hG) := by
  intro p c v
  wp_start as ⟨Hc, %Hb, %Hv⟩
  iunfold checkerOwn at Hc
  icases Hc with ⟨%g, Hp, #Hs, #Hvd, %Hd⟩
  obtain ⟨Hd, Hk⟩ := Hd
  icases typedPointsto_not_null_dup _ _ _ $$ Hp with ⟨Hp, %Hpn⟩
  iStructNamed Hp
  cases hd : c.done
  case true =>
    rw [hd] at Hd
    unfold Checker.finish at Hv; simp only [hd, ↓reduceIte, pure_ok, Except.ok.injEq] at Hv
    subst Hv
    wp_auto
    rw [Hd]
    wp_auto
    iapply HΦ
    iframe Hvd
    iexists c
    iunfold checkerOwn
    iexists g
    iframe Hs Hvd
    isplitl
    · iapply typedPointsto_combine _ _ _ Hpn
      simp only [TypedPointsto.typedPointstoDef, named, Hd]
      iframe
    ipureintro; exact ⟨by rw [Hd, hd], Hk⟩
  rw [hd] at Hd
  obtain ⟨b, hbN, hW⟩ := Hb hd
  unfold Checker.finish at Hv
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at Hv
  obtain ⟨⟨sF, vo⟩, hg, Hv⟩ := bind_ok Hv
  icases stateRO_I _ _ $$ Hs with ⟨%wi, #HIp, %HIw⟩
  wp_auto
  rw [Hd]
  wp_auto
  irename «$res0» => Hres
  ihave IH : iprop(∃ (sp : Loc) (s0 : State) (k : Nat) (gc : w64),
      "State" ∷ p.[github_com.hashicorp.raft.examples.antithesis.check.Checker, go!"State"] ↦ sp ∗
      "GCs" ∷ p.[github_com.hashicorp.raft.examples.antithesis.check.Checker, go!"GCs"] ↦ gc ∗
      "Hs0" ∷ stateRO sp s0 ∗
      "%Hk" ∷ ⌜gcLoop k s0 = .ok (sF, vo) ∧ s0.Within b⌝) $$ [State GCs]
  · iexists _, _, _, _
    iframe State GCs Hs
    ipureintro; exact ⟨hg, hW⟩
  irename : ("_" ∷ True) => Hjunk
  iclear Hjunk
  wp_for_core
  icases IH with ⟨%sp, %s0, %k, %gc, HSt, HGc, #Hs0, %Hk⟩
  iNamed HSt
  iNamed HGc
  try wp_auto
  obtain ⟨hk, hWs0⟩ := Hk
  obtain ⟨k', -, due, hdue, hf, ht⟩ := CheckLaws.gcLoop_ok hk
  wp_apply wp_GCDue sp s0 due $$ [Hs0]
  · iframe Hs0; ipureintro; exact ⟨⟨b, hbN, hWs0⟩, hdue⟩
  cases due
  case false =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf rfl)
    simp only [pure_ok, Except.ok.injEq] at Hv
    subst Hv
    icases stateRO_I _ _ $$ Hs0 with ⟨%wF, #HIF, %HIwF⟩

    have hi1 := hWs0.i_pos
    cleanup_bool_decide
    try wp_auto
    try wp_for_post
    try wp_auto
    iapply HΦ
    isplitr
    · iunfold verdictRO
      isplitr
      · ipureintro
        refine ⟨rfl, ?_, rfl⟩
        rw [sint_sub_one (by have := sint_ge_bound wF; omega), HIwF]
      · iunfold strsRO; iapply ownSlice_nil
    iexists { state := sF, done := false, verdict := c.verdict }
    iunfold checkerOwn
    iexists { g with State' := sp, GCs' := gc, At' := _ }
    iframe Hs0 Hvd
    isplitl
    · iapply typedPointsto_combine _ _ _ Hpn
      simp only [TypedPointsto.typedPointstoDef, named, Hd]
      iframe
    ipureintro; exact ⟨Hd, Hk⟩
  case true =>
    obtain ⟨s1, hg1, hv1, hn1⟩ := ht rfl
    cleanup_bool_decide
    try rw [ite_eq_left (decide_eq_true rfl)]
    try wp_auto
    wp_apply wp_GC sp s0 s1 $$ [Hs0] as %q1 Hq1
    · iframe Hs0; ipureintro; exact ⟨⟨b, hbN, hWs0⟩, hg1⟩
    imod stateOwn_persist _ _ $$ Hq1 with #Hq1
    have hW1 := gc_within _ _ _ hWs0 hg1
    try wp_auto
    wp_apply wp_violated q1 s1 $$ [Hq1] as %u ⟨#Hu, %Hnil⟩
    · iexact Hq1
    try wp_auto
    by_cases h0 : violated s1 = []
    · rw [decide_eq_true (Hnil h0)]
      try wp_auto
      wp_for_post
      iframe HΦ Done Verdict At KeepNotes Notes c Hres
      iexists q1, s1, k', _
      iframe State GCs Hq1
      ipureintro; exact ⟨hn1 h0, hW1⟩
    · ihave %Hul := strsRO_len _ _ $$ Hu
      have hun : u ≠ slice.nil := by
        intro h; subst h; apply h0
        exact List.eq_nil_of_length_eq_zero (by simp [slice.nil] at Hul; omega)
      rw [decide_eq_false hun]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hv1 h0)
      simp only [pure_ok, Except.ok.injEq] at Hv
      subst Hv
      icases stateRO_I _ _ $$ Hq1 with ⟨%w1, #HI1, %HIw1⟩

      have hi1 := hW1.i_pos
      try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      ihave #Hvv : iprop(verdictRO (GF := GF) { Kind' := W64 2, K' := w1 - W64 1, Names' := u, Err' := [] }
          { kind := .violated, k := sF.i - 1, names := violated sF }) $$ []
      · iunfold verdictRO
        isplitr
        · ipureintro; exact ⟨rfl, by rw [sint_sub_one (by have := sint_ge_bound w1; omega), HIw1], rfl⟩
        · iexact Hu
      iframe Hvv
      iexists { state := sF, done := true, verdict := { kind := .violated, k := sF.i - 1, names := violated sF } }
      iunfold checkerOwn
      iexists { State' := q1, Done' := true, Verdict' := { Kind' := W64 2, K' := w1 - W64 1, Names' := u, Err' := [] }, GCs' := gc + W64 1, At' := wi - W64 1, KeepNotes' := g.KeepNotes', Notes' := g.Notes' }
      isplitl [State Done Verdict GCs At KeepNotes Notes]
      · iapply typedPointsto_combine _ _ _ Hpn
        simp only [TypedPointsto.typedPointstoDef, named]
        iframe
      iframe Hq1 Hvv
      ipureintro; exact ⟨rfl, Hk⟩


end proof

end HraftCheck
end EtcdGrove
end Perennial
