/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.Collector.fits`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.Collector__fits
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.numsOk

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.collector

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

set_option goose.wp.extras true


theorem Collector.fits.wp_proof (wp_numsOk : numsOk.spec (GF := GF)) : Collector.fits.spec (GF := GF) := by
  intro s cl cs e ev
  wp_start as ⟨Hown, #He⟩
  iunfold collectorOwn at Hown
  icases Hown with ⟨Hk, Hw, Hf, Hn, Hc⟩
  ihave #He0 := He
  iunfold eventRO at He0
  icases He0 with ⟨%g, #Hg, %Hrel, #Hes, #Hq⟩
  iunfold reqRO at Hq
  icases Hq with ⟨%Hqr, #Hqes⟩
  iunfold logRO at Hes
  icases Hes with ⟨%es1, #Hes1, %Hr1⟩
  iunfold logRO at Hqes
  icases Hqes with ⟨%es2, #Hes2, %Hr2⟩
  ihave %Hl1 := ownSlice_len $$ Hes1
  ihave %Hl2 := ownSlice_len $$ Hes2
  have h1 := Hr1.length_eq
  have h2 := Hr2.length_eq
  iStructNamed Hg
  iStructNamedPrefix Req "q"
  wp_auto
  cases hf : cs.full
  · try wp_auto
    wp_apply wp_numsOk e ev $$ [He] as %b %Hb
    · iexact He
    try wp_auto
    have hw1 : g.Entries'.len = W64 ev.entries.length := by rw [← h1, Hl1.1]; exact len_eq_W64 _ Hl1.2
    have hw2 : g.Req'.Entries'.len = W64 ev.req.entries.length := by rw [← h2, Hl2.1]; exact len_eq_W64 _ Hl2.2
    have hw : fitsW ev = g.Entries'.len + g.Req'.Entries'.len + W64 2 := by rw [fitsW, hw1, hw2]
    cases b
    · try wp_auto
      have hfit : fitsB cs ev = false := by unfold fitsB; rw [hf, ← Hb]; rfl
      rw [hfit, show fitsAfter cs ev = cs by simp only [fitsAfter, hfit, Bool.false_eq_true, ↓reduceIte]]
      iapply HΦ
      iunfold collectorOwn
      iframe
      rw [hf]; iframe
    · try wp_auto
      wp_if_destruct
      · have hlt : ¬ (uint.nat (fitsW ev) < uint.nat (boundW - cs.weight)) := by rw [hw]; unfold boundW; word
        have hfit : fitsB cs ev = false := by unfold fitsB; rw [hf, ← Hb, decide_eq_false hlt]; rfl
        rw [hfit, show fitsAfter cs ev = cs by simp only [fitsAfter, hfit, Bool.false_eq_true, ↓reduceIte]]
        iapply HΦ
        iunfold collectorOwn
        iframe
        rw [hf]; iframe
      · have hlt : uint.nat (fitsW ev) < uint.nat (boundW - cs.weight) := by rw [hw]; unfold boundW; word
        have hfit : fitsB cs ev = true := by unfold fitsB; rw [hf, ← Hb, decide_eq_true hlt]; rfl
        rw [hfit, show fitsAfter cs ev = { cs with weight := cs.weight + fitsW ev } by simp only [fitsAfter, hfit, ↓reduceIte]]
        iapply HΦ
        iunfold collectorOwn
        dsimp only
        rw [hw]
        iframe
        rw [hf]; iframe
  · try wp_auto
    have hfit : fitsB cs ev = false := by unfold fitsB; rw [hf]; rfl
    rw [hfit, show fitsAfter cs ev = cs by simp only [fitsAfter, hfit, Bool.false_eq_true, ↓reduceIte]]
    iapply HΦ
    iunfold collectorOwn
    iframe
    rw [hf]; iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.collector

end Perennial
