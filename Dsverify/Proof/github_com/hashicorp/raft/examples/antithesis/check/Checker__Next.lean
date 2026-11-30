/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `Checker.Next` (`check.go`),
as etcd's checker's: the `GC` steps due (`gcLoop`), then `Step`, the invariants checked.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Checker__Next
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__GCDue
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__GC
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Step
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

theorem Checker.Next.wp_proof
    (wp_violated : violated.spec (GF := GF) (hG := hG))
    (wp_GCDue : State.GCDue.spec (GF := GF) (hG := hG))
    (wp_GC : State.GC.spec (GF := GF) (hG := hG))
    (wp_Step : State.Step.spec (GF := GF) (hG := hG))
    (gc_within : GCWithin) :
    Checker.Next.spec (GF := GF) (hG := hG) := by
  intro p c e ev c'
  wp_start as ⟨Hc, #He, %Hb, %Hn⟩
  iunfold checkerOwn at Hc
  icases Hc with ⟨%g, Hp, #Hs, #Hvd, %Hd⟩
  obtain ⟨Hd, Hk⟩ := Hd
  icases typedPointsto_not_null_dup _ _ _ $$ Hp with ⟨Hp, %Hpn⟩
  iStructNamed Hp
  wp_auto
  cases hd : c.done
  case true =>
    have hc' := CheckLaws.next_of_done ev hd
    rw [hc'] at Hn; cases Hn
    rw [hd] at Hd
    rw [Hd]
    wp_auto
    iapply HΦ
    iunfold checkerOwn
    iexists g
    isplitl
    · iapply typedPointsto_combine _ _ _ Hpn
      simp only [TypedPointsto.typedPointstoDef, named, Hd]
      iframe
    iframe Hs Hvd
    ipureintro; exact ⟨by rw [Hd, hd], Hk⟩
  rw [hd] at Hd
  obtain ⟨b, hW, hNO, hb⟩ := Hb hd
  obtain ⟨sF, vo, hg, hsome, hnone⟩ := CheckLaws.next_ok hd Hn
  have hbN : (b : Int) < numBound := by
    have : (b : Int) ≤ ((b + ev.weight : Nat) : Int) := by omega
    omega
  icases stateRO_I _ _ $$ Hs with ⟨%wi, #HIp, %HIw⟩
  rw [Hd]
  wp_auto
  irename : ("_" ∷ True) => Hjunk
  iclear Hjunk
  ihave IH : iprop(∃ (sp : Loc) (s0 : State) (k : Nat) (gc : w64),
      "s" ∷ s_ptr ↦ sp ∗
      "GCs" ∷ p.[github_com.hashicorp.raft.examples.antithesis.check.Checker, go!"GCs"] ↦ gc ∗
      "Hs0" ∷ stateRO sp s0 ∗
      "%Hk" ∷ ⌜gcLoop k s0 = .ok (sF, vo) ∧ s0.Within b⌝) $$ [s GCs]
  · iexists _, _, _, _
    iframe s GCs Hs
    ipureintro; exact ⟨hg, hW⟩
  wp_for_core
  icases IH with ⟨%sp, %s0, %k, %gc, Hsv, HGc, #Hs0, %Hk⟩
  iNamed Hsv
  iNamed HGc
  try wp_auto
  obtain ⟨hk, hWs0⟩ := Hk
  obtain ⟨k', -, due, hdue, hf, ht⟩ := CheckLaws.gcLoop_ok hk
  wp_apply wp_GCDue sp s0 due $$ [Hs0]
  · iframe Hs0; ipureintro; exact ⟨⟨b, hbN, hWs0⟩, hdue⟩
  cases due
  case false =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf rfl)
    cleanup_bool_decide
    try wp_auto
    try wp_for_post
    try wp_auto
    obtain ⟨o, hso, hno, hsome'⟩ := hnone rfl
    have hBF : sF.BoundedFor ev := ⟨b, hWs0, hNO, hb⟩
    icases stateRO_I _ _ $$ Hs0 with ⟨%wF, #HIF, %HIwF⟩
    try wp_auto
    wp_apply wp_Step sp sF e ev o $$ [Hs0 He] as %q %nl %ok Ho
    · iframe Hs0 He; ipureintro; exact ⟨hBF, hso⟩
    cases o with
    | none =>
      icases Ho with %Hok
      subst Hok
      have hc' := hno rfl
      subst hc'
      try wp_auto
      iapply HΦ
      iunfold checkerOwn
      iexists { State' := sp, Done' := true, Verdict' := { Kind' := W64 1, K' := wF, Names' := slice.nil, Err' := [] }, GCs' := gc, At' := wF, KeepNotes' := g.KeepNotes', Notes' := g.Notes' }
      isplitl [State Done Verdict GCs At KeepNotes Notes]
      · iapply typedPointsto_combine _ _ _ Hpn
        simp only [TypedPointsto.typedPointstoDef, named]
        iframe
      iframe Hs0
      isplitl
      · iunfold verdictRO
        isplitr
        · ipureintro; exact ⟨rfl, HIwF, rfl⟩
        · iunfold strsRO; iapply ownSlice_nil
      · ipureintro; exact ⟨rfl, Hk⟩
    | some pr =>
      obtain ⟨ns, xs⟩ := pr
      icases Ho with ⟨%Hok, Hq, #Hnl⟩
      subst Hok
      imod stateOwn_persist _ _ $$ Hq with #Hq
      obtain ⟨hv1, hv0⟩ := hsome' ns xs rfl
      try wp_auto
      rw [Hk]
      try wp_auto
      wp_apply wp_violated q ns $$ [Hq] as %u ⟨#Hu, %Hnil⟩
      · iexact Hq
      try wp_auto
      by_cases h0 : violated ns = []
      · rw [decide_eq_true (Hnil h0)]
        have hc' := hv0 h0
        subst hc'
        try wp_auto
        iapply HΦ
        iunfold checkerOwn
        iexists { State' := q, Done' := false, Verdict' := g.Verdict', GCs' := gc, At' := wF, KeepNotes' := g.KeepNotes', Notes' := g.Notes' }
        isplitl [State Done Verdict GCs At KeepNotes Notes]
        · iapply typedPointsto_combine _ _ _ Hpn
          simp only [TypedPointsto.typedPointstoDef, named, Hk]
          iframe
        iframe Hq Hvd
        ipureintro; exact ⟨hd.symm, Hk⟩
      · ihave %Hul := strsRO_len _ _ $$ Hu
        have hun : u ≠ slice.nil := by
          intro h; subst h; apply h0
          exact List.eq_nil_of_length_eq_zero (by simp [slice.nil] at Hul; omega)
        rw [decide_eq_false hun]
        have hc' := hv1 h0
        subst hc'
        try wp_auto
        iapply HΦ
        iunfold checkerOwn
        iexists { State' := q, Done' := true, Verdict' := { Kind' := W64 2, K' := wF, Names' := u, Err' := [] }, GCs' := gc, At' := wF, KeepNotes' := g.KeepNotes', Notes' := g.Notes' }
        isplitl [State Done Verdict GCs At KeepNotes Notes]
        · iapply typedPointsto_combine _ _ _ Hpn
          simp only [TypedPointsto.typedPointstoDef, named, Hk]
          iframe
        iframe Hq
        isplitl
        · iunfold verdictRO
          isplitr
          · ipureintro; exact ⟨rfl, HIwF, rfl⟩
          · iexact Hu
        · ipureintro; exact ⟨rfl, Hk⟩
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
      iframe HΦ State Done Verdict At KeepNotes Notes c ev
      iexists q1, s1, k', _
      iframe s GCs Hq1
      ipureintro; exact ⟨hn1 h0, hW1⟩
    · ihave %Hul := strsRO_len _ _ $$ Hu
      have hun : u ≠ slice.nil := by
        intro h; subst h; apply h0
        exact List.eq_nil_of_length_eq_zero (by simp [slice.nil] at Hul; omega)
      rw [decide_eq_false hun]
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hv1 h0)
      subst h1; subst h2
      have hc' := hsome _ rfl
      subst hc'
      icases stateRO_I _ _ $$ Hq1 with ⟨%w1, #HI1, %HIw1⟩
      have hi1 := hW1.i_pos
      try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      ihave #Hvv : iprop(verdictRO (GF := GF) { Kind' := W64 2, K' := w1 - W64 1, Names' := u, Err' := [] } { kind := .violated, k := sF.i - 1, names := violated sF }) $$ []
      · iunfold verdictRO
        isplitr
        · ipureintro; exact ⟨rfl, by rw [sint_sub_one (by have := sint_ge_bound w1; omega), HIw1], rfl⟩
        · iexact Hu
      iunfold checkerOwn
      iexists { State' := q1, Done' := true, Verdict' := { Kind' := W64 2, K' := w1 - W64 1, Names' := u, Err' := [] }, GCs' := gc + W64 1, At' := wi - W64 1, KeepNotes' := g.KeepNotes', Notes' := g.Notes' }
      isplitl [State Done Verdict GCs At KeepNotes Notes]
      · iapply typedPointsto_combine _ _ _ Hpn
        simp only [TypedPointsto.typedPointstoDef, named, Hk]
        iframe
      iframe Hq1 Hvv
      ipureintro; exact ⟨rfl, Hk⟩

end proof

end HraftCheck
end EtcdGrove
end Perennial
