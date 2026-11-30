/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.StableSet`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__StableSet
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__key
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__value
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Scalar__int
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__StartElection
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__AdoptTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SetVoteTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__setVoteForValue
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Pre
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Remember
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Laws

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

theorem State.StableSet.wp_proof (wp_Has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_key : Event.key.spec (GF := GF) (hG := hG))
    (wp_value : Event.value.spec (GF := GF) (hG := hG))
    (wp_int : Scalar.int.spec (GF := GF) (hG := hG))
    (wp_StartElection : State.StartElection.spec (GF := GF) (hG := hG))
    (wp_AdoptTerm : State.AdoptTerm.spec (GF := GF) (hG := hG))
    (wp_SetVoteTerm : State.SetVoteTerm.spec (GF := GF) (hG := hG))
    (wp_setVoteForValue : State.setVoteForValue.spec (GF := GF) (hG := hG))
    (wp_Pre : State.Pre.spec (GF := GF) (hG := hG))
    (wp_Remember : State.Remember.spec (GF := GF) (hG := hG)) :
    State.StableSet.spec (GF := GF) (hG := hG) := by
  intro p s n e ev o
  wp_start as ⟨#Hs, #He, %Hr⟩
  obtain ⟨hbf, hr⟩ := Hr
  have hbd := hbf.bounded
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  wp_auto
  rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
  try wp_auto
  wp_apply wp_Has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  unfold State.stableSet at hr
  cases hrd : s.ready.has n
  · simp only [hrd, Bool.not_false, ite_true] at hr
    cases hr
    try wp_auto
    wp_apply wp_clone p s $$ [Hs] as %q Hq
    · iexact Hs
    try wp_auto
    iapply HΦ
    simp only [succOwn]
    iframe Hq
  simp only [hrd, Bool.not_true, Bool.false_eq_true, ite_false] at hr
  cases hk : s.idx n with
  | error _ => simp [hk] at hr
  | ok k =>
  cases hky : ev.key_ with
  | error _ => simp [hk, hky] at hr
  | ok key =>
  simp only [hk, hky, ok_bind] at hr
  try wp_auto
  wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
  · iframe Hs; ipureintro; exact hk
  obtain ⟨hwk, hkl⟩ := Hwk
  have hk0 : 0 ≤ sint.Z wk := by omega
  have hkn : sint.nat wk = k := by have := hwk; word
  subst hkn
  have hkb : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨hk0, by omega⟩
  try wp_auto
  wp_apply wp_key e ev key $$ [He]
  · iframe He; ipureintro; exact hky
  try wp_auto
  wp_if_destruct
  · -- CurrentTerm
    simp only [beq_self_eq_true, ite_true] at hr
    cases hv : ev.value_ with
    | error _ => simp [hv] at hr
    | ok vv =>
    cases hi : vv.int_ with
    | error _ => simp [hv, hi] at hr
    | ok iv =>
    simp only [hv, hi, ok_bind] at hr
    icases intsRO_at g.CurrentTerm' s.currentTerm wk (by rw [HWf.len_currentTerm]; exact hkb) $$ HCurrentTerm with ⟨%wc, #Hwc, %Hwcv⟩
    have hct := hbd.ct HWf hkl
    try wp_auto
    wp_apply wp_value e ev vv $$ [He] as %gv %Hgv
    · iframe He; ipureintro; exact hv
    try wp_auto
    wp_apply wp_int gv vv iv $$ [] as %wi %Hwi
    · ipureintro; exact ⟨Hgv, hi⟩
    try wp_auto
    wp_apply wp_load_at g.CurrentTerm' wk wc hk0 $$ [Hwc]
    · iexact Hwc
    try iintro -
    try wp_auto
    wp_if_destruct
    · -- the term already: no change
      have h1 : (iv == s.currentTerm[sint.nat wk]!) = true := by rw [← Hwi, ← Hwcv]; simp; try (first | rfl | word)
      simp only [h1, ite_true, pure_ok] at hr
      try wp_auto
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      try wp_auto
      simp at hr; subst hr
      try wp_auto
      wp_apply wp_Pre p s wk $$ [Hs] as %u Hu
      · iframe Hs; ipureintro; exact hkb
      try wp_auto
      wp_apply wp_Remember p s q s wk u (s.pre (sint.nat wk)) $$ [Hs Hq Hu] as %r Hr
      · iframe Hs Hq Hu; ipureintro; exact ⟨hkb.1, hkb.2, rfl⟩
      try wp_auto
      iapply HΦ
      simp only [succOwn]
      iframe Hr
    have h1 : (iv == s.currentTerm[sint.nat wk]!) = false := by rw [← Hwi, ← Hwcv]; simp; intro h; apply Hif; word
    simp only [h1, Bool.false_eq_true, ite_false] at hr
    try wp_auto
    ihave #Hro := strsRO_at g.Role' s.role wk (by rw [HWf.len_role]; exact hkb) $$ HRole
    wp_apply wp_load_at g.Role' wk _ hk0 $$ [Hro]
    · iexact Hro
    try iintro -
    try wp_auto
    wp_if_destruct
    · have hrc : (s.role[sint.nat wk]! == candidate) = true := by simpa [candidate] using Hif
      try wp_auto
      wp_apply wp_value e ev vv $$ [He] as %gv2 %Hgv2
      · iframe He; ipureintro; exact hv
      try wp_auto
      wp_apply wp_int gv2 vv iv $$ [] as %wi2 %Hwi2
      · ipureintro; exact ⟨Hgv2, hi⟩
      try wp_auto
      wp_apply wp_load_at g.CurrentTerm' wk wc hk0 $$ [Hwc]
      · iexact Hwc
      try iintro -
      try wp_auto
      have hc1 : sint.Z (wc + W64 1) = s.currentTerm[sint.nat wk]! + 1 := by rw [← Hwcv]; rw [← Hwcv] at hct; word
      wp_if_destruct
      · have h2 : (iv == s.currentTerm[sint.nat wk]! + 1) = true := by rw [← Hwi2, ← hc1]; simp; try (first | rfl | word)
        simp only [hrc, h2, pure_ok, andM_ok_true, ite_true, ok_bind] at hr
        try wp_auto
        wp_apply wp_StartElection p s wk $$ [Hs] as %q %ok Hq
        · iframe Hs; ipureintro; exact ⟨hkb.1, hkb.2, hbd⟩
        try wp_auto
        cases ho : s.startElection (sint.nat wk) with
        | none =>
          simp only [succOwn]
          icases Hq with %hok
          subst hok
          simp [ho] at hr; subst hr
          try wp_auto
          iapply HΦ; simp only [succOwn]; ipureintro; trivial
        | some ns =>
          simp only [succOwn]
          icases Hq with ⟨%hok, Hq⟩
          subst hok
          simp [ho] at hr; subst hr
          try wp_auto
          wp_apply wp_Pre p s wk $$ [Hs] as %u Hu
          · iframe Hs; ipureintro; exact hkb
          try wp_auto
          wp_apply wp_Remember p s q ns wk u (s.pre (sint.nat wk)) $$ [Hs Hq Hu] as %r Hr
          · iframe Hs Hq Hu; ipureintro; exact ⟨hkb.1, hkb.2, State.startElection_cfg ho⟩
          try wp_auto
          iapply HΦ
          simp only [succOwn]
          iframe Hr
      · have h2 : (iv == s.currentTerm[sint.nat wk]! + 1) = false := by rw [← Hwi2, ← hc1]; simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply Hif; word
        simp only [hrc, h2, pure_ok, andM_ok_true, Bool.false_eq_true, ite_false, ok_bind] at hr
        try wp_auto
        wp_apply wp_value e ev vv $$ [He] as %gv3 %Hgv3
        · iframe He; ipureintro; exact hv
        try wp_auto
        wp_apply wp_int gv3 vv iv $$ [] as %wi3 %Hwi3
        · ipureintro; exact ⟨Hgv3, hi⟩
        try wp_auto
        wp_apply wp_AdoptTerm p s wk wi3 (s.adoptTerm (sint.nat wk) iv) $$ [Hs] as %q %ok Hq
        · iframe Hs; ipureintro; exact ⟨hkb.1, hkb.2, by rw [Hwi3]⟩
        try wp_auto
        cases ho : s.adoptTerm (sint.nat wk) iv with
        | none =>
          simp only [succOwn]
          icases Hq with %hok
          subst hok
          simp [ho] at hr; subst hr
          try wp_auto
          iapply HΦ; simp only [succOwn]; ipureintro; trivial
        | some ns =>
          simp only [succOwn]
          icases Hq with ⟨%hok, Hq⟩
          subst hok
          simp [ho] at hr; subst hr
          try wp_auto
          wp_apply wp_Pre p s wk $$ [Hs] as %u Hu
          · iframe Hs; ipureintro; exact hkb
          try wp_auto
          wp_apply wp_Remember p s q ns wk u (s.pre (sint.nat wk)) $$ [Hs Hq Hu] as %r Hr
          · iframe Hs Hq Hu; ipureintro; exact ⟨hkb.1, hkb.2, State.adoptTerm_cfg ho⟩
          try wp_auto
          iapply HΦ
          simp only [succOwn]
          iframe Hr
    · have hrc : (s.role[sint.nat wk]! == candidate) = false := by simpa [candidate] using Hif
      simp only [hrc, pure_ok, andM_ok_false, Bool.false_eq_true, ite_false, ok_bind] at hr
      try wp_auto
      wp_apply wp_value e ev vv $$ [He] as %gv3 %Hgv3
      · iframe He; ipureintro; exact hv
      try wp_auto
      wp_apply wp_int gv3 vv iv $$ [] as %wi3 %Hwi3
      · ipureintro; exact ⟨Hgv3, hi⟩
      try wp_auto
      wp_apply wp_AdoptTerm p s wk wi3 (s.adoptTerm (sint.nat wk) iv) $$ [Hs] as %q %ok Hq
      · iframe Hs; ipureintro; exact ⟨hkb.1, hkb.2, by rw [Hwi3]⟩
      try wp_auto
      cases ho : s.adoptTerm (sint.nat wk) iv with
      | none =>
        simp only [succOwn]
        icases Hq with %hok
        subst hok
        simp [ho] at hr; subst hr
        try wp_auto
        iapply HΦ; simp only [succOwn]; ipureintro; trivial
      | some ns =>
        simp only [succOwn]
        icases Hq with ⟨%hok, Hq⟩
        subst hok
        simp [ho] at hr; subst hr
        try wp_auto
        wp_apply wp_Pre p s wk $$ [Hs] as %u Hu
        · iframe Hs; ipureintro; exact hkb
        try wp_auto
        wp_apply wp_Remember p s q ns wk u (s.pre (sint.nat wk)) $$ [Hs Hq Hu] as %r Hr
        · iframe Hs Hq Hu; ipureintro; exact ⟨hkb.1, hkb.2, State.adoptTerm_cfg ho⟩
        try wp_auto
        iapply HΦ
        simp only [succOwn]
        iframe Hr
  · have h1 : (key == go!"CurrentTerm") = false := by simpa using Hif
    simp only [h1, Bool.false_eq_true, ite_false] at hr
    try wp_auto
    wp_if_destruct
    · -- LastVoteTerm
      simp only [beq_self_eq_true, ite_true] at hr
      cases hv : ev.value_ with
      | error _ => simp [hv] at hr
      | ok vv =>
      cases hi : vv.int_ with
      | error _ => simp [hv, hi] at hr
      | ok iv =>
      simp only [hv, hi, ok_bind] at hr
      icases intsRO_at g.CurrentTerm' s.currentTerm wk (by rw [HWf.len_currentTerm]; exact hkb) $$ HCurrentTerm with ⟨%wc, #Hwc, %Hwcv⟩
      try wp_auto
      wp_apply wp_value e ev vv $$ [He] as %gv %Hgv
      · iframe He; ipureintro; exact hv
      try wp_auto
      wp_apply wp_int gv vv iv $$ [] as %wi %Hwi
      · ipureintro; exact ⟨Hgv, hi⟩
      try wp_auto
      wp_apply wp_load_at g.CurrentTerm' wk wc hk0 $$ [Hwc]
      · iexact Hwc
      try iintro -
      try wp_auto
      wp_if_destruct
      · have h2 : (iv == s.currentTerm[sint.nat wk]!) = true := by rw [← Hwi, ← Hwcv]; simp; try (first | rfl | word)
        simp only [h2, ite_true, pure_ok, ok_bind] at hr
        try wp_auto
        wp_apply wp_SetVoteTerm p s wk $$ [Hs] as %q %ok Hq
        · iframe Hs; ipureintro; exact ⟨hkb.1, hkb.2, hbd⟩
        try wp_auto
        cases ho : s.setVoteTerm (sint.nat wk) with
        | none =>
          simp only [succOwn]
          icases Hq with %hok
          subst hok
          simp [ho] at hr; subst hr
          try wp_auto
          iapply HΦ; simp only [succOwn]; ipureintro; trivial
        | some ns =>
          simp only [succOwn]
          icases Hq with ⟨%hok, Hq⟩
          subst hok
          simp [ho] at hr; subst hr
          try wp_auto
          wp_apply wp_Pre p s wk $$ [Hs] as %u Hu
          · iframe Hs; ipureintro; exact hkb
          try wp_auto
          wp_apply wp_Remember p s q ns wk u (s.pre (sint.nat wk)) $$ [Hs Hq Hu] as %r Hr
          · iframe Hs Hq Hu; ipureintro; exact ⟨hkb.1, hkb.2, State.setVoteTerm_cfg ho⟩
          try wp_auto
          iapply HΦ
          simp only [succOwn]
          iframe Hr
      · have h2 : (iv == s.currentTerm[sint.nat wk]!) = false := by rw [← Hwi, ← Hwcv]; simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply Hif; word
        simp only [h2, Bool.false_eq_true, ite_false, pure_ok, ok_bind] at hr
        simp at hr; subst hr
        try wp_auto
        iapply HΦ; simp only [succOwn]; ipureintro; trivial
    have h2 : (key == go!"LastVoteTerm") = false := by simpa using Hif
    simp only [h2, Bool.false_eq_true, ite_false] at hr
    try wp_auto
    wp_if_destruct
    · -- LastVoteCand
      simp only [beq_self_eq_true, ite_true] at hr
      cases hv : ev.value_ with
      | error _ => simp [hv] at hr
      | ok vv =>
      simp only [hv, ok_bind] at hr
      cases hsv : s.setVoteForValue (sint.nat wk) vv with
      | error _ => simp [hsv] at hr
      | ok o' =>
      simp only [hsv, ok_bind] at hr
      try wp_auto
      wp_apply wp_value e ev vv $$ [He] as %gv %Hgv
      · iframe He; ipureintro; exact hv
      try wp_auto
      wp_apply wp_setVoteForValue p s wk gv vv o' $$ [Hs] as %q %ok Hq
      · iframe Hs; ipureintro; exact ⟨hkb.1, hkb.2, Hgv, hsv⟩
      try wp_auto
      cases ho : o' with
      | none =>
        simp only [succOwn]
        icases Hq with %hok
        subst hok
        simp [ho] at hr; subst hr
        try wp_auto
        iapply HΦ; simp only [succOwn]; ipureintro; trivial
      | some ns =>
        simp only [succOwn]
        icases Hq with ⟨%hok, Hq⟩
        subst hok
        simp [ho] at hr; subst hr
        try wp_auto
        wp_apply wp_Pre p s wk $$ [Hs] as %u Hu
        · iframe Hs; ipureintro; exact hkb
        try wp_auto
        wp_apply wp_Remember p s q ns wk u (s.pre (sint.nat wk)) $$ [Hs Hq Hu] as %r Hr
        · iframe Hs Hq Hu; ipureintro; exact ⟨hkb.1, hkb.2, (fun h => State.setVoteForValue_cfg (h ▸ hsv)) ho⟩
        try wp_auto
        iapply HΦ
        simp only [succOwn]
        iframe Hr
    have h3 : (key == go!"LastVoteCand") = false := by simpa using Hif
    simp only [h3, Bool.false_eq_true, ite_false] at hr
    simp at hr; subst hr
    try wp_auto
    iapply HΦ; simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
