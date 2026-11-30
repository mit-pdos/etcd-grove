/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Installing`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Installing
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Installable
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__term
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
theorem State.Installing.wp_proof
    (wp_inst : Installable.spec (GF := GF) (hG := hG))
    (wp_idx : Event.index.spec (GF := GF) (hG := hG))
    (wp_at : At.spec (GF := GF) (hG := hG))
    (wp_term : Event.term.spec (GF := GF) (hG := hG)) :
    State.Installing.spec (GF := GF) (hG := hG) := by
  intro p s k e ev b
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hb⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.installing at Hb
  icases pendingRO_at _ _ k (by rw [HWf.len_pending]; exact ⟨Hk0, Hk1⟩) $$ HPending with ⟨%v, #Hv, #Hpv⟩
  wpx
  wp_apply wp_load_at g.Pending' k v Hk0 $$ [Hv]
  · iexact Hv
  wpx
  irevert Hpv
  cases hpk : s.pending[sint.nat k]! with
  | none =>
    iintro #Hpv
    rw [hpk] at Hb
    cases Hb
    iunfold factPtrRO at Hpv
    icases Hpv with %Hnull
    subst Hnull
    wpx
    iapply HΦ; iempintro
  | some m =>
    iintro #Hpv
    rw [hpk] at Hb
    iunfold factPtrRO at Hpv
    icases Hpv with ⟨%gm, #Hgm, #Hm⟩
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hgm
    rw [decide_eq_false Hnn]
    wpx
    wp_apply wp_load_at g.Pending' k v Hk0 $$ [Hv]
    · iexact Hv
    wpx
    iunfold factRO at Hm
    icases Hm with ⟨%Hmr, #Hme⟩
    ihave %Hml := logRO_len _ _ $$ Hme
    wp_apply wp_inst gm m $$ [Hme]
    · iunfold factRO; iframe Hme; ipureintro; exact Hmr
    wpx
    cases hi : installable m
    · simp only [hi, Bool.not_false, if_true] at Hb
      cases Hb
      wpx
      iapply HΦ; iempintro
    · simp only [hi, Bool.not_true, Bool.false_eq_true, if_false] at Hb
      obtain ⟨x, hx, Hb⟩ := bind_ok Hb
      wpx
      wp_apply wp_idx e ev x $$ [He] as %wi %Hwi
      · iframe He; ipureintro; exact hx
      wpx
      wp_if_destruct
      · -- lengths agree
        rw [if_neg (by simp only [bne_iff_ne, ne_eq, Decidable.not_not]; rw [← Hml, ← Hwi]; try word)] at Hb
        obtain ⟨x2, hx2, Hb⟩ := bind_ok Hb
        rw [hx] at hx2; cases hx2
        obtain ⟨en, hen, Hb⟩ := bind_ok Hb
        obtain ⟨tm, htm, Hb⟩ := bind_ok Hb
        cases Hb
        wpx
        wp_apply wp_idx e ev x $$ [He] as %wi2 %Hwi2
        · iframe He; ipureintro; exact hx
        wpx
        wp_apply wp_at gm.Entries' m.entries wi2 en $$ [Hme] as %ge %Hge
        · iframe Hme; ipureintro; rw [Hwi2]; exact hen
        wpx
        wp_apply wp_term e ev tm $$ [He] as %wt %Hwt
        · iframe He; ipureintro; exact htm
        wpx
        have : decide (ge.Term' = wt) = (en.term == tm) := by
          rw [← Hge.1, ← Hwt]
          by_cases h : ge.Term' = wt
          · simp [h]
          · have : sint.Z ge.Term' ≠ sint.Z wt := fun h' => h (by word)
            simp [h, this]
        rw [this]
        iapply HΦ; iempintro
      · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; rw [← Hml, ← Hwi]; intro h; exact Hif (by word))] at Hb
        cases Hb
        wpx
        iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
