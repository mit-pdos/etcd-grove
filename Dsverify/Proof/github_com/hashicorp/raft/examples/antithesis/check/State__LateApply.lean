/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.LateApply`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LateApply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Installable
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__entry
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
theorem State.LateApply.wp_proof
    (wp_inst : Installable.spec (GF := GF) (hG := hG))
    (wp_idx : Event.index.spec (GF := GF) (hG := hG))
    (wp_at : At.spec (GF := GF) (hG := hG))
    (wp_entry : Event.entry.spec (GF := GF) (hG := hG)) :
    State.LateApply.spec (GF := GF) (hG := hG) := by
  intro p s k e ev b
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hb⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.lateApply at Hb
  have hkn : 0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length := ⟨Hk0, Hk1⟩
  icases pendingRO_at _ _ k (by rw [HWf.len_pending]; exact hkn) $$ HPending with ⟨%v, #Hv, #Hpv⟩
  icases logsRO_at _ _ k (by rw [HWf.len_snap]; exact hkn) $$ HSnap with ⟨%sv, #Hsv, #Hsn⟩
  ihave %Hsl := logRO_len sv _ $$ Hsn
  icases intsRO_at _ _ k (by rw [HWf.len_lastApplied]; exact hkn) $$ HLastApplied with ⟨%wl, #Hwl, %Hwlv⟩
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
    wp_apply wp_inst gm m $$ [Hm]
    · iexact Hm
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
      wp_apply wp_load_at g.Snap' k sv Hk0 $$ [Hsv]
      · iexact Hsv
      wpx
      wp_if_destruct
      · rw [if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]; rw [← Hsl, ← Hwi]; simpa using Hif)] at Hb
        obtain ⟨x2, hx2, Hb⟩ := bind_ok Hb
        rw [hx] at hx2; cases hx2
        wpx
        wp_apply wp_idx e ev x $$ [He] as %wi2 %Hwi2
        · iframe He; ipureintro; exact hx
        wpx
        wp_apply wp_load_at g.LastApplied' k wl Hk0 $$ [Hwl]
        · iexact Hwl
        wpx
        wp_if_destruct
        · rw [if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]; rw [← Hwlv, ← Hwi2]; omega)] at Hb
          obtain ⟨x3, hx3, Hb⟩ := bind_ok Hb
          rw [hx] at hx3; cases hx3
          obtain ⟨en, hen, Hb⟩ := bind_ok Hb
          obtain ⟨y, hy, Hb⟩ := bind_ok Hb
          cases Hb
          wpx
          wp_apply wp_load_at g.Snap' k sv Hk0 $$ [Hsv]
          · iexact Hsv
          wpx
          wp_apply wp_idx e ev x $$ [He] as %wi3 %Hwi3
          · iframe He; ipureintro; exact hx
          wpx
          wp_apply wp_at sv _ wi3 en $$ [Hsn] as %ge %Hge
          · iframe Hsn; ipureintro; rw [Hwi3]; exact hen
          wpx
          wp_apply wp_entry e ev y $$ [He] as %gy %Hgy
          · iframe He; ipureintro; exact hy
          wpx
          rw [entryRel_beq Hge Hgy]
          wp_if_destruct
          · have Ht := Hif
            wpx
            wp_if_destruct
            · wpx
              simp only [Ht, Hif, _root_.decide_true, Bool.true_and]
              iapply HΦ; iempintro
            · wpx
              simp only [Ht, Hif, _root_.decide_true, _root_.decide_false, Bool.true_and, Bool.false_and]
              iapply HΦ; iempintro
          · wpx
            simp only [Hif, _root_.decide_false, Bool.false_and]
            iapply HΦ; iempintro
        · rw [if_pos (by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; rw [← Hwlv, ← Hwi2]; omega)] at Hb
          cases Hb
          wpx
          iapply HΦ; iempintro
      · rw [if_pos (by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; rw [← Hsl, ← Hwi]; simpa using Hif)] at Hb
        cases Hb
        wpx
        iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
