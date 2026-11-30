/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Replaces`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Replaces
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Installing
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__HasFirst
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
theorem State.Replaces.wp_proof
    (wp_e : Event.e.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_inst : State.Installing.spec (GF := GF) (hG := hG))
    (wp_index : Event.index.spec (GF := GF) (hG := hG))
    (wp_hf : State.HasFirst.spec (GF := GF) (hG := hG)) :
    State.Replaces.spec (GF := GF) (hG := hG) := by
  intro p s n e ev b
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbd, Hb⟩ := Hpre
  obtain ⟨bb, hbb, hW⟩ := Hbd
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.replaces at Hb
  obtain ⟨c1, hc1, Hb⟩ := bind_ok Hb
  obtain ⟨x1, hx1, h11, h12⟩ := andM_ok hc1
  obtain ⟨ee, hee, hx1⟩ := bind_ok hx1
  cases hx1
  wpx
  wp_apply wp_e e ev ee $$ [He]
  · iframe He; ipureintro; exact hee
  wpx
  wp_if_destruct
  · have h11 := h11 (by simp)
    obtain ⟨x2, hx2, h21, h22⟩ := andM_ok h11
    obtain ⟨kk, hkk, hx2⟩ := bind_ok hx2
    cases hx2
    wpx
    wp_apply wp_kind e ev kk $$ [He]
    · iframe He; ipureintro; exact hkk
    wpx
    wp_if_destruct
    · have h21 := h21 (by simp)
      cases h21
      wpx
      wp_method_call
      try wp_auto
      wp_apply wp_has g.Ready' s.ready n $$ [HReady]
      · iexact HReady
      wpx
      cases hr : s.ready.has n
      · rw [hr] at Hb
        simp only [Bool.not_false, if_true] at Hb
        cases Hb
        wpx
        iapply HΦ; iempintro
      · rw [hr] at Hb
        simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb
        obtain ⟨k, hk, Hb⟩ := bind_ok Hb
        obtain ⟨ins, hins, Hb⟩ := bind_ok Hb
        wpx
        wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
        · iframe Hs; ipureintro; exact hk
        obtain ⟨Hwk1, Hwk2⟩ := Hwk
        have Hk0 : 0 ≤ sint.Z wk := by omega
        have hkn : sint.nat wk = k := by
          have := sint_nat_cast Hk0; omega
        wpx
        wp_apply wp_inst p s wk e ev ins $$ [Hs He]
        · iframe Hs He; ipureintro; exact ⟨Hk0, by rw [Hwk1]; exact_mod_cast Hwk2, by rw [hkn]; exact hins⟩
        wpx
        cases ins
        · simp only [Bool.not_false, if_true] at Hb
          cases Hb
          wpx
          iapply HΦ; iempintro
        · simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb
          have hkn' : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨Hk0, by rw [Hwk1]; exact_mod_cast Hwk2⟩
          icases pendingRO_at _ _ wk (by rw [HWf.len_pending]; exact hkn') $$ HPending with ⟨%v, #Hv, #Hpv⟩
          irevert Hpv
          rw [hkn]
          cases hpk : s.pending[k]! with
          | none => rw [hpk] at Hb; cases Hb
          | some m =>
            iintro #Hpv
            rw [hpk] at Hb
            unfold notM at Hb
            obtain ⟨x, hx, Hb⟩ := bind_ok Hb
            obtain ⟨hf, hhf, Hb⟩ := bind_ok Hb
            cases Hb
            iunfold factPtrRO at Hpv
            icases Hpv with ⟨%gm, #Hgm, #Hm⟩
            have hnb : m.NumsIn bb := State.Within.pending_at hW
              (by rw [HWf.len_pending]; exact Hwk2) hpk
            have hlen := State.installing_len hins hpk hx
            have hpl : bigOk m.prevLogIndex := numIn.lt hbb hnb.2.2.2.1
            have hel : (m.entries.length : Int) ≤ bb := by exact_mod_cast hnb.2.2.2.2.2.1.1
            ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hgm
            wpx
            wp_apply wp_load_at g.Pending' wk v Hk0 $$ [Hv]
            · iexact Hv
            wpx
            wp_apply wp_index e ev x $$ [He] as %wi %Hwi
            · iframe He; ipureintro; exact hx
            wpx
            wp_apply wp_hf p s wk gm m wi hf $$ [Hs Hm]
            · iframe Hs Hm; ipureintro
              refine ⟨Hk0, hkn'.2, hpl, ?_, by rw [hkn, Hwi]; exact hhf⟩
              unfold bigOk; rw [Hwi, ← hlen]; rw [numBound_eq] at hbb; omega
            wpx
            iapply HΦ; iempintro
    · have h22 := h22 (by simpa using Hif)
      cases h22
      simp only [Bool.not_false, if_true] at Hb
      cases Hb
      wpx
      iapply HΦ; iempintro
  · have h12 := h12 (by simpa using Hif)
    cases h12
    simp only [Bool.not_false, if_true] at Hb
    cases Hb
    wpx
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
