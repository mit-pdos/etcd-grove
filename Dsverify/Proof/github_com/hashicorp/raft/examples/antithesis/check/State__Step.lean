/-
Lean-first (no Rocq counterpart). #68 H1 P4 (2026-11-29): the proof of `State.Step` (B 765-790):
`Bind`'s successor, then `Replied`'s and `Track`'s on it (their premise `ns.cfg = s.cfg` from
`Within/Cfg`), `tn'` (`stepTn`) and `junk'` (`stepJunk`) set on it, each `if` chain joined
(`wp_join`) at the successor holding the Lean's so far, the notes and the violations unioned
(their lengths from `StepLaws`), `I` incremented.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Step
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Bind
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Replied
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Track
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Notes
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Replaces
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__JunkAt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__node
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__role
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__to
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__lastIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.BootSnapIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetAdd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetRemove
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Union
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Minus
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StepLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.TrackLaws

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

theorem stp_beq_false {a b : Str} (h : ¬ a = b) : (a == b) = false := by simp [h]

theorem stp_recv_role : ((go!"rpc.recv" : Str) == go!"role") = false := by decide
theorem stp_recv_reply : ((go!"rpc.recv" : Str) == go!"rpc.reply") = false := by decide
theorem stp_recv_boot : ((go!"rpc.recv" : Str) == go!"boot") = false := by decide
theorem stp_role_reply : ((go!"role" : Str) == go!"rpc.reply") = false := by decide
theorem stp_role_boot : ((go!"role" : Str) == go!"boot") = false := by decide
theorem stp_reply_boot : ((go!"rpc.reply" : Str) == go!"boot") = false := by decide

theorem stp_del_boot : ((go!"log.delete" : Str) == go!"boot") = false := by decide

theorem stp_bne_true {a b : Int} (h : ¬ a = b) : (a != b) = true := by simp [h]

theorem stp_setInt_len (xs : List Int) (k v : Int) : (setInt xs k v).length = xs.length :=
  WOps.setAt_length xs k v

theorem stp_w64_eq {a b : w64} {x y : Int} (ha : sint.Z a = x) (hb : sint.Z b = y) :
    decide (a = b) = (x == y) := by
  subst ha hb
  by_cases h : a = b
  · subst h; simp
  · have : sint.Z a ≠ sint.Z b := fun h' => h ((sint_eq_iff _ _).2 h')
    simp [h, this]

set_option maxHeartbeats 1600000 in
set_option goose.wp.extras false in
theorem State.Step.wp_proof
    (wp_e : Event.e.spec (GF := GF) (hG := hG))
    (wp_bind : State.Bind.spec (GF := GF) (hG := hG))
    (wp_node : Event.node.spec (GF := GF) (hG := hG))
    (wp_replied : State.Replied.spec (GF := GF) (hG := hG))
    (wp_track : State.Track.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_setAdd : SetAdd.spec (GF := GF) (hG := hG))
    (wp_role : Event.role.spec (GF := GF) (hG := hG))
    (wp_setRemove : SetRemove.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_replaces : State.Replaces.spec (GF := GF) (hG := hG))
    (wp_index : Event.index.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG))
    (wp_to : Event.to.spec (GF := GF) (hG := hG))
    (wp_bsi : BootSnapIndex.spec (GF := GF) (hG := hG))
    (wp_lastIndex : Event.lastIndex.spec (GF := GF) (hG := hG))
    (wp_junkAt : State.JunkAt.spec (GF := GF) (hG := hG))
    (wp_notes : State.Notes.spec (GF := GF) (hG := hG))
    (wp_minus : Set.Minus.spec (GF := GF) (hG := hG))
    (wp_union : Set.Union.spec (GF := GF) (hG := hG)) :
    State.Step.spec (GF := GF) (hG := hG) := by
  intro p s e ev o
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbf, Ho⟩ := Hpre
  obtain ⟨bb, hW, hnums, hroom⟩ := id Hbf
  have hbb : (bb : Int) < numBound := by have := hroom; omega
  have hN := numBound_eq
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.step at Ho
  obtain ⟨x0, hx0, Ho⟩ := bind_ok Ho
  wpx
  wp_apply wp_e e ev x0 $$ [He]
  · iframe He; ipureintro; exact hx0
  wpx
  wp_if_destruct
  · -- End
    simp only [beq_self_eq_true, ite_true] at Ho
    have ho := WOps.pure_ok_eq Ho
    subst ho
    wpx
    iapply HΦ; ipureintro; rfl
  have hxe := Hif
  simp only [stp_beq_false hxe, Bool.false_eq_true, ite_false] at Ho
  obtain ⟨ob, hob, Ho⟩ := bind_ok Ho
  wpx
  wp_apply wp_bind p s e ev ob $$ [Hs He] as %q %ok Hq
  · iframe Hs He; ipureintro; exact ⟨Hbf, hob⟩
  cases ob with
  | none =>
    iunfold succOwn at Hq
    icases Hq with %Hok
    subst Hok
    have ho := WOps.pure_ok_eq Ho
    subst ho
    wpx
    iapply HΦ; ipureintro; rfl
  | some ns0 =>
  iunfold succOwn at Hq
  icases Hq with ⟨%Hok, Hq⟩
  subst Hok
  simp only at Ho
  obtain ⟨n, hn, Ho⟩ := bind_ok Ho
  obtain ⟨ns1, h1, Ho⟩ := bind_ok Ho
  obtain ⟨ns2, h2, Ho⟩ := bind_ok Ho
  obtain ⟨e1, he1, Ho⟩ := bind_ok Ho
  rw [hx0] at he1
  cases he1
  obtain ⟨tn, htn, Ho⟩ := bind_ok Ho
  obtain ⟨k, hk, Ho⟩ := bind_ok Ho
  obtain ⟨junk, hjunk, Ho⟩ := bind_ok Ho
  obtain ⟨nt, hnt, Ho⟩ := bind_ok Ho
  have ho := WOps.pure_ok_eq Ho
  subst ho
  have hc0 : ns0.cfg = s.cfg := State.bind_cfg hob
  have hc1 : ns1.cfg = s.cfg := (State.replied_cfg h1).trans hc0
  have hc2 : ns2.cfg = s.cfg := (State.track_cfg h2).trans hc1
  wpx
  wp_apply wp_node e ev n $$ [He]
  · iframe He; ipureintro; exact hn
  wpx
  wp_apply wp_replied p s q ns0 e ev ns1 $$ [Hs Hq He] as %q1 Hq1
  · iframe Hs Hq He; ipureintro; exact ⟨Hbf, hc0, h1⟩
  wpx
  wp_apply wp_track p s q1 ns1 n e ev ns2 $$ [Hs Hq1 He] as %q2 Hq2
  · iframe Hs Hq1 He; ipureintro; exact ⟨Hbf, hc1, h2⟩
  wpx
  wp_apply wp_e e ev x0 $$ [He]
  · iframe He; ipureintro; exact hx0
  wpx
  -- tn'
  wp_join iprop(stateOwn q2 { ns2 with tn := tn } ∗ s_ptr ↦ p ∗ ev_ptr ↦ e ∗ ns_ptr ↦ q2 ∗ n_ptr ↦ n ∗
      e_ptr ↦ x0) at next with [Hq2 s ev ns n e] as ⟨Hq2, s, ev, ns, n, e⟩
  · unfold State.stepTn at htn
    obtain ⟨c1, hc1, htn⟩ := bind_ok htn
    wp_if_destruct
    · -- rpc.recv
      simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc1
      obtain ⟨kd, hkd, hc1⟩ := bind_ok hc1
      have hc1' := WOps.pure_ok_eq hc1
      subst hc1'
      wpx
      wp_apply wp_kind e ev kd $$ [He]
      · iframe He; ipureintro; exact hkd
      wpx
      wp_if_destruct
      · simp only [beq_self_eq_true, ite_true] at htn
        have htn' := WOps.pure_ok_eq htn
        subst htn'
        wpx
        wp_apply wp_setAdd g.Tn' s.tn n $$ [HTn] as %u #Hu
        · iframe HTn; ipureintro; have := hW.tn; omega
        wpx
        wp_apply wp_set_tn q2 ns2 u _ $$ [Hq2 Hu] as Hq2
        · iframe Hq2 Hu
        wpx
        wp_join_done
      · have hk1 := Hif
        simp only [stp_beq_false hk1, Bool.false_eq_true, ite_false, stp_recv_role, stp_recv_reply,
          stp_recv_boot, pure_ok, andM_ok_false, ok_bind] at htn
        wpx
        have htn' := WOps.pure_ok_eq htn
        subst htn'
        wpx
        wp_apply wp_set_tn q2 ns2 g.Tn' _ $$ [Hq2 HTn] as Hq2
        · iframe Hq2 HTn
        wpx
        wp_join_done
    · have hx1 := Hif
      simp only [stp_beq_false hx1, pure_ok, andM_ok_false, Except.ok.injEq] at hc1
      subst hc1
      simp only [Bool.false_eq_true, ite_false] at htn
      obtain ⟨c2, hc2, htn⟩ := bind_ok htn
      wpx
      wp_if_destruct
      · -- role
        simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc2
        obtain ⟨rd, hrd, hc2⟩ := bind_ok hc2
        have hc2' := WOps.pure_ok_eq hc2
        subst hc2'
        wpx
        wp_apply wp_role e ev rd $$ [He]
        · iframe He; ipureintro; exact hrd
        wpx
        wp_if_destruct
        · simp only [beq_self_eq_true, ite_true] at htn
          have htn' := WOps.pure_ok_eq htn
          subst htn'
          wpx
          wp_apply wp_setRemove g.Tn' s.tn n $$ [HTn] as %u #Hu
          · iframe HTn; ipureintro; have := hW.tn; omega
          wpx
          wp_apply wp_set_tn q2 ns2 u _ $$ [Hq2 Hu] as Hq2
          · iframe Hq2 Hu
          wpx
          wp_join_done
        · have hr1 := Hif
          simp only [stp_beq_false hr1, Bool.false_eq_true, ite_false, stp_role_reply,
            stp_role_boot, pure_ok, andM_ok_false, ok_bind] at htn
          wpx
          have htn' := WOps.pure_ok_eq htn
          subst htn'
          wpx
          wp_apply wp_set_tn q2 ns2 g.Tn' _ $$ [Hq2 HTn] as Hq2
          · iframe Hq2 HTn
          wpx
          wp_join_done
      · have hx2 := Hif
        simp only [stp_beq_false hx2, pure_ok, andM_ok_false, Except.ok.injEq] at hc2
        subst hc2
        simp only [Bool.false_eq_true, ite_false] at htn
        obtain ⟨c3, hc3, htn⟩ := bind_ok htn
        wpx
        wp_if_destruct
        · -- rpc.reply
          simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc3
          obtain ⟨kd, hkd, hc3⟩ := bind_ok hc3
          have hc3' := WOps.pure_ok_eq hc3
          subst hc3'
          wpx
          wp_apply wp_kind e ev kd $$ [He]
          · iframe He; ipureintro; exact hkd
          wpx
          wp_if_destruct
          · simp only [beq_self_eq_true, ite_true] at htn
            have htn' := WOps.pure_ok_eq htn
            subst htn'
            wpx
            wp_apply wp_setRemove g.Tn' s.tn n $$ [HTn] as %u #Hu
            · iframe HTn; ipureintro; have := hW.tn; omega
            wpx
            wp_apply wp_set_tn q2 ns2 u _ $$ [Hq2 Hu] as Hq2
            · iframe Hq2 Hu
            wpx
            wp_join_done
          · have hk1 := Hif
            simp only [stp_beq_false hk1, Bool.false_eq_true, ite_false, stp_reply_boot] at htn
            wpx
            have htn' := WOps.pure_ok_eq htn
            subst htn'
            wpx
            wp_apply wp_set_tn q2 ns2 g.Tn' _ $$ [Hq2 HTn] as Hq2
            · iframe Hq2 HTn
            wpx
            wp_join_done
        · have hx3 := Hif
          simp only [stp_beq_false hx3, pure_ok, andM_ok_false, Except.ok.injEq] at hc3
          subst hc3
          simp only [Bool.false_eq_true, ite_false] at htn
          wpx
          wp_if_destruct
          · simp only [beq_self_eq_true, ite_true] at htn
            have htn' := WOps.pure_ok_eq htn
            subst htn'
            wpx
            wp_apply wp_setRemove g.Tn' s.tn n $$ [HTn] as %u #Hu
            · iframe HTn; ipureintro; have := hW.tn; omega
            wpx
            wp_apply wp_set_tn q2 ns2 u _ $$ [Hq2 Hu] as Hq2
            · iframe Hq2 Hu
            wpx
            wp_join_done
          · have hx4 := Hif
            simp only [stp_beq_false hx4, Bool.false_eq_true, ite_false] at htn
            have htn' := WOps.pure_ok_eq htn
            subst htn'
            wpx
            wp_apply wp_set_tn q2 ns2 g.Tn' _ $$ [Hq2 HTn] as Hq2
            · iframe Hq2 HTn
            wpx
            wp_join_done
  have hjl : s.junk.length = ns2.cfg.server.length := by rw [hc2]; exact HWf.len_junk
  wpx
  wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
  · iframe Hs; ipureintro; exact hk
  have Hk0 : 0 ≤ sint.Z w := by omega
  have hkn : sint.nat w = k := by have := sint_nat_cast Hk0; omega
  have Hk1 : sint.Z w < s.cfg.server.length := by rw [Hw]; exact_mod_cast Hwk
  have hkw : ((k : Nat) : Int) = sint.Z w := by omega
  subst hkn
  icases intsRO_at g.Junk' s.junk w ⟨Hk0, by rw [HWf.len_junk]; exact Hk1⟩ $$ HJunk with ⟨%wj, #Hwj, %Hwjv⟩
  have hjb : bigOk (s.junk[sint.nat w]!) :=
    numIn.lt hbb (WOps.getElem!_P (P := numIn bb) _ hW.junk (WOps.numIn_zero bb))
  wpx
  -- junk'
  wp_join iprop(stateOwn q2 { { ns2 with tn := tn } with junk := junk } ∗ s_ptr ↦ p ∗ ev_ptr ↦ e ∗
      ns_ptr ↦ q2 ∗ n_ptr ↦ n ∗ e_ptr ↦ x0 ∗ k_ptr ↦ w) at next with [Hq2 s ev ns n e k]
      as ⟨Hq2, s, ev, ns, n, e, k⟩
  · unfold State.stepJunk at hjunk
    obtain ⟨c1, hc1, hjunk⟩ := bind_ok hjunk
    obtain ⟨rb, hrb, hc1⟩ := trl_andM hc1
    wp_apply wp_replaces p s n e ev rb $$ [Hs He]
    · iframe Hs He; ipureintro; exact ⟨Hbf.bounded, hrb⟩
    icases logsRO_at g.Log' s.log w ⟨Hk0, by rw [HWf.len_log]; exact Hk1⟩ $$ HLog with ⟨%lv, #Hlv, #Hll0⟩
    ihave %Hll := logRO_len _ _ $$ Hll0
    rcases hc1 with ⟨hrb0, hc1⟩ | ⟨hrb1, hc1⟩
    · subst hrb0
      subst hc1
      simp only [Bool.false_eq_true, ite_false] at hjunk
      wpx
      wp_if_destruct
      · -- log.delete
        obtain ⟨c2, hc2, hjunk⟩ := bind_ok hjunk
        simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc2
        wp_apply wp_load_at g.Junk' w wj Hk0 $$ [Hwj]
        · iexact Hwj
        wpx
        by_cases hpos : s.junk[sint.nat w]! > 0
        · rw [decide_eq_true (show sint.Z (W64 0) < sint.Z wj by rw [show sint.Z (W64 0) = 0 from rfl, Hwjv]; exact hpos)]
          simp only [decide_eq_true hpos, andM_ok_true] at hc2
          obtain ⟨tt, htt, hc2⟩ := bind_ok hc2
          have hc2' := WOps.pure_ok_eq hc2
          subst hc2'
          wpx
          wp_apply wp_to e ev tt $$ [He] as %wt %Hwt
          · iframe He; ipureintro; exact htt
          wpx
          wp_apply wp_load_at g.Junk' w wj Hk0 $$ [Hwj]
          · iexact Hwj
          wpx
          rw [stp_w64_eq Hwt Hwjv]
          cases hc : (tt == s.junk[sint.nat w]!)
          · simp only [hc, Bool.false_eq_true, ite_false, stp_del_boot] at hjunk
            wpx
            have hj' := WOps.pure_ok_eq hjunk
            subst hj'
            wpx
            wp_apply wp_set_junk q2 { ns2 with tn := tn } g.Junk' _ hjl $$ [Hq2 HJunk] as Hq2
            · iframe Hq2 HJunk
            wpx
            wp_join_done
          · simp only [hc, ite_true] at hjunk
            have hj' := WOps.pure_ok_eq hjunk
            subst hj'
            wpx
            wp_apply wp_load_at g.Junk' w wj Hk0 $$ [Hwj]
            · iexact Hwj
            wpx
            wp_apply wp_setInt g.Junk' s.junk w (W64 0 - wj) $$ [HJunk] as %ju #Hju
            · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
            wpx
            wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z (W64 0 - wj)))
              (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
            · iframe Hq2 Hju
            have hneg : sint.Z (W64 0 - wj) = 0 - s.junk[sint.nat w]! := by
              unfold bigOk at hjb; rw [← Hwjv] at hjb ⊢; word
            rw [hneg, hkw]
            wpx
            wp_join_done
        · rw [decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z wj by rw [show sint.Z (W64 0) = 0 from rfl, Hwjv]; exact hpos)]
          simp only [decide_eq_false hpos, andM_ok_false, Except.ok.injEq] at hc2
          subst hc2
          simp only [Bool.false_eq_true, ite_false, stp_del_boot] at hjunk
          wpx
          have hj' := WOps.pure_ok_eq hjunk
          subst hj'
          wpx
          wp_apply wp_set_junk q2 { ns2 with tn := tn } g.Junk' _ hjl $$ [Hq2 HJunk] as Hq2
          · iframe Hq2 HJunk
          wpx
          wp_join_done
      · have hxd := Hif
        obtain ⟨c2, hc2, hjunk⟩ := bind_ok hjunk
        simp only [stp_beq_false hxd, pure_ok, andM_ok_false, Except.ok.injEq] at hc2
        subst hc2
        simp only [Bool.false_eq_true, ite_false] at hjunk
        wpx
        wp_if_destruct
        · -- boot
          simp only [beq_self_eq_true, ite_true] at hjunk
          obtain ⟨cb, hcb, hjunk⟩ := bind_ok hjunk
          obtain ⟨jj, hjj, hjunk⟩ := bind_ok hjunk
          have hj' := WOps.pure_ok_eq hjunk
          subst hj'
          wpx
          wp_apply wp_load_at g.Junk' w wj Hk0 $$ [Hwj]
          · iexact Hwj
          wpx
          by_cases hz : s.junk[sint.nat w]! = 0
          · rw [decide_eq_true (show wj = W64 0 from (sint_eq_iff _ _).2 (by rw [Hwjv, hz]; rfl))]
            simp only [hz, bne_self_eq_false, pure_ok, andM_ok_false, Except.ok.injEq] at hcb
            subst hcb
            wpx
            simp only [Bool.false_eq_true, ite_false, pure_ok, Except.ok.injEq] at hjj
            subst hjj
            wpx
            wp_apply wp_setInt g.Junk' s.junk w (W64 0) $$ [HJunk] as %ju #Hju
            · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
            wpx
            wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z (W64 0)))
              (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
            · iframe Hq2 Hju
            rw [show sint.Z (W64 0) = 0 from rfl, hkw]
            wpx
            wp_join_done
          · rw [decide_eq_false (show ¬ wj = W64 0 from fun h => hz (by rw [← Hwjv, h]; rfl))]
            simp only [stp_bne_true hz, pure_ok, andM_ok_true] at hcb
            obtain ⟨x2, hx2, hcb⟩ := trl_andM hcb
            obtain ⟨bi, hbi, hx2⟩ := bind_ok hx2
            have hx2' := WOps.pure_ok_eq hx2
            subst hx2'
            wpx
            wp_apply wp_bsi e ev bi $$ [He] as %wb %Hwb
            · iframe He; ipureintro; exact hbi
            icases logsRO_at g.Snap' s.snap w ⟨Hk0, by rw [HWf.len_snap]; exact Hk1⟩ $$ HSnap with ⟨%sv, #Hsv, #Hsl0⟩
            ihave %Hsl := logRO_len _ _ $$ Hsl0
            wpx
            wp_apply wp_load_at g.Snap' w sv Hk0 $$ [Hsv]
            · iexact Hsv
            wpx
            rw [stp_w64_eq Hwb Hsl]
            rcases hcb with ⟨hb0, hcb⟩ | ⟨hb1, hcb⟩
            · rw [hb0]
              subst hcb
              wpx
              simp only [Bool.false_eq_true, ite_false, pure_ok, Except.ok.injEq] at hjj
              subst hjj
              wpx
              wp_apply wp_setInt g.Junk' s.junk w (W64 0) $$ [HJunk] as %ju #Hju
              · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
              wpx
              wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z (W64 0)))
                (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
              · iframe Hq2 Hju
              rw [show sint.Z (W64 0) = 0 from rfl, hkw]
              wpx
              wp_join_done
            · rw [hb1]
              obtain ⟨li, hli, hcb⟩ := bind_ok hcb
              have hcb' := WOps.pure_ok_eq hcb
              subst hcb'
              wpx
              wp_apply wp_lastIndex e ev li $$ [He] as %wl %Hwl
              · iframe He; ipureintro; exact hli
              wpx
              wp_apply wp_junkAt p s w $$ [Hs] as %wja %Hwja
              · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, hjb⟩
              wpx
              rw [stp_w64_eq Hwl Hwja]
              cases hl : (li == s.junkAt (sint.nat w)) <;> rw [hl] at hjj
              · wpx
                simp only [Bool.false_eq_true, ite_false, pure_ok, Except.ok.injEq] at hjj
                subst hjj
                wpx
                wp_apply wp_setInt g.Junk' s.junk w (W64 0) $$ [HJunk] as %ju #Hju
                · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
                wpx
                wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z (W64 0)))
                  (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
                · iframe Hq2 Hju
                rw [show sint.Z (W64 0) = 0 from rfl, hkw]
                wpx
                wp_join_done
              · simp only [ite_true, pure_ok, Except.ok.injEq] at hjj
                subst hjj
                wpx
                wp_apply wp_junkAt p s w $$ [Hs] as %wja2 %Hwja2
                · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, hjb⟩
                wpx
                wp_apply wp_setInt g.Junk' s.junk w wja2 $$ [HJunk] as %ju #Hju
                · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
                wpx
                wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z wja2))
                  (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
                · iframe Hq2 Hju
                rw [Hwja2, hkw]
                wpx
                wp_join_done
        · have hxb := Hif
          simp only [stp_beq_false hxb, Bool.false_eq_true, ite_false] at hjunk
          have hj' := WOps.pure_ok_eq hjunk
          subst hj'
          wpx
          wp_apply wp_set_junk q2 { ns2 with tn := tn } g.Junk' _ hjl $$ [Hq2 HJunk] as Hq2
          · iframe Hq2 HJunk
          wpx
          wp_join_done
    · subst hrb1
      obtain ⟨ix, hix, hc1⟩ := bind_ok hc1
      have hc1' := WOps.pure_ok_eq hc1
      subst hc1'
      wpx
      wp_apply wp_load_at g.Log' w lv Hk0 $$ [Hlv]
      · iexact Hlv
      wpx
      wp_apply wp_index e ev ix $$ [He] as %wi %Hwi
      · iframe He; ipureintro; exact hix
      wpx
      by_cases hge : ((s.log[sint.nat w]!).length : Int) ≥ ix
      · rw [decide_eq_true (show sint.Z lv.len ≥ sint.Z wi by rw [Hll, Hwi]; exact hge)]
        simp only [decide_eq_true hge, ite_true] at hjunk
        -- ns.Junk = setInt(s.Junk, k, len(s.Log[k]))
        have hj' := WOps.pure_ok_eq hjunk
        subst hj'
        wpx
        wp_apply wp_load_at g.Log' w lv Hk0 $$ [Hlv]
        · iexact Hlv
        wpx
        wp_apply wp_setInt g.Junk' s.junk w lv.len $$ [HJunk] as %ju #Hju
        · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
        wpx
        wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z lv.len))
          (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
        · iframe Hq2 Hju
        rw [Hll, hkw]
        wpx
        wp_join_done
      · rw [decide_eq_false (show ¬ sint.Z lv.len ≥ sint.Z wi by rw [Hll, Hwi]; exact hge)]
        simp only [decide_eq_false hge, Bool.false_eq_true, ite_false] at hjunk
        wpx
        wp_if_destruct
        · -- log.delete
          obtain ⟨c2, hc2, hjunk⟩ := bind_ok hjunk
          simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc2
          wp_apply wp_load_at g.Junk' w wj Hk0 $$ [Hwj]
          · iexact Hwj
          wpx
          by_cases hpos : s.junk[sint.nat w]! > 0
          · rw [decide_eq_true (show sint.Z (W64 0) < sint.Z wj by rw [show sint.Z (W64 0) = 0 from rfl, Hwjv]; exact hpos)]
            simp only [decide_eq_true hpos, andM_ok_true] at hc2
            obtain ⟨tt, htt, hc2⟩ := bind_ok hc2
            have hc2' := WOps.pure_ok_eq hc2
            subst hc2'
            wpx
            wp_apply wp_to e ev tt $$ [He] as %wt %Hwt
            · iframe He; ipureintro; exact htt
            wpx
            wp_apply wp_load_at g.Junk' w wj Hk0 $$ [Hwj]
            · iexact Hwj
            wpx
            rw [stp_w64_eq Hwt Hwjv]
            cases hc : (tt == s.junk[sint.nat w]!)
            · simp only [hc, Bool.false_eq_true, ite_false, stp_del_boot] at hjunk
              wpx
              have hj' := WOps.pure_ok_eq hjunk
              subst hj'
              wpx
              wp_apply wp_set_junk q2 { ns2 with tn := tn } g.Junk' _ hjl $$ [Hq2 HJunk] as Hq2
              · iframe Hq2 HJunk
              wpx
              wp_join_done
            · simp only [hc, ite_true] at hjunk
              have hj' := WOps.pure_ok_eq hjunk
              subst hj'
              wpx
              wp_apply wp_load_at g.Junk' w wj Hk0 $$ [Hwj]
              · iexact Hwj
              wpx
              wp_apply wp_setInt g.Junk' s.junk w (W64 0 - wj) $$ [HJunk] as %ju #Hju
              · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
              wpx
              wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z (W64 0 - wj)))
                (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
              · iframe Hq2 Hju
              have hneg : sint.Z (W64 0 - wj) = 0 - s.junk[sint.nat w]! := by
                unfold bigOk at hjb; rw [← Hwjv] at hjb ⊢; word
              rw [hneg, hkw]
              wpx
              wp_join_done
          · rw [decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z wj by rw [show sint.Z (W64 0) = 0 from rfl, Hwjv]; exact hpos)]
            simp only [decide_eq_false hpos, andM_ok_false, Except.ok.injEq] at hc2
            subst hc2
            simp only [Bool.false_eq_true, ite_false, stp_del_boot] at hjunk
            wpx
            have hj' := WOps.pure_ok_eq hjunk
            subst hj'
            wpx
            wp_apply wp_set_junk q2 { ns2 with tn := tn } g.Junk' _ hjl $$ [Hq2 HJunk] as Hq2
            · iframe Hq2 HJunk
            wpx
            wp_join_done
        · have hxd := Hif
          obtain ⟨c2, hc2, hjunk⟩ := bind_ok hjunk
          simp only [stp_beq_false hxd, pure_ok, andM_ok_false, Except.ok.injEq] at hc2
          subst hc2
          simp only [Bool.false_eq_true, ite_false] at hjunk
          wpx
          wp_if_destruct
          · -- boot
            simp only [beq_self_eq_true, ite_true] at hjunk
            obtain ⟨cb, hcb, hjunk⟩ := bind_ok hjunk
            obtain ⟨jj, hjj, hjunk⟩ := bind_ok hjunk
            have hj' := WOps.pure_ok_eq hjunk
            subst hj'
            wpx
            wp_apply wp_load_at g.Junk' w wj Hk0 $$ [Hwj]
            · iexact Hwj
            wpx
            by_cases hz : s.junk[sint.nat w]! = 0
            · rw [decide_eq_true (show wj = W64 0 from (sint_eq_iff _ _).2 (by rw [Hwjv, hz]; rfl))]
              simp only [hz, bne_self_eq_false, pure_ok, andM_ok_false, Except.ok.injEq] at hcb
              subst hcb
              wpx
              simp only [Bool.false_eq_true, ite_false, pure_ok, Except.ok.injEq] at hjj
              subst hjj
              wpx
              wp_apply wp_setInt g.Junk' s.junk w (W64 0) $$ [HJunk] as %ju #Hju
              · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
              wpx
              wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z (W64 0)))
                (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
              · iframe Hq2 Hju
              rw [show sint.Z (W64 0) = 0 from rfl, hkw]
              wpx
              wp_join_done
            · rw [decide_eq_false (show ¬ wj = W64 0 from fun h => hz (by rw [← Hwjv, h]; rfl))]
              simp only [stp_bne_true hz, pure_ok, andM_ok_true] at hcb
              obtain ⟨x2, hx2, hcb⟩ := trl_andM hcb
              obtain ⟨bi, hbi, hx2⟩ := bind_ok hx2
              have hx2' := WOps.pure_ok_eq hx2
              subst hx2'
              wpx
              wp_apply wp_bsi e ev bi $$ [He] as %wb %Hwb
              · iframe He; ipureintro; exact hbi
              icases logsRO_at g.Snap' s.snap w ⟨Hk0, by rw [HWf.len_snap]; exact Hk1⟩ $$ HSnap with ⟨%sv, #Hsv, #Hsl0⟩
              ihave %Hsl := logRO_len _ _ $$ Hsl0
              wpx
              wp_apply wp_load_at g.Snap' w sv Hk0 $$ [Hsv]
              · iexact Hsv
              wpx
              rw [stp_w64_eq Hwb Hsl]
              rcases hcb with ⟨hb0, hcb⟩ | ⟨hb1, hcb⟩
              · rw [hb0]
                subst hcb
                wpx
                simp only [Bool.false_eq_true, ite_false, pure_ok, Except.ok.injEq] at hjj
                subst hjj
                wpx
                wp_apply wp_setInt g.Junk' s.junk w (W64 0) $$ [HJunk] as %ju #Hju
                · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
                wpx
                wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z (W64 0)))
                  (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
                · iframe Hq2 Hju
                rw [show sint.Z (W64 0) = 0 from rfl, hkw]
                wpx
                wp_join_done
              · rw [hb1]
                obtain ⟨li, hli, hcb⟩ := bind_ok hcb
                have hcb' := WOps.pure_ok_eq hcb
                subst hcb'
                wpx
                wp_apply wp_lastIndex e ev li $$ [He] as %wl %Hwl
                · iframe He; ipureintro; exact hli
                wpx
                wp_apply wp_junkAt p s w $$ [Hs] as %wja %Hwja
                · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, hjb⟩
                wpx
                rw [stp_w64_eq Hwl Hwja]
                cases hl : (li == s.junkAt (sint.nat w)) <;> rw [hl] at hjj
                · wpx
                  simp only [Bool.false_eq_true, ite_false, pure_ok, Except.ok.injEq] at hjj
                  subst hjj
                  wpx
                  wp_apply wp_setInt g.Junk' s.junk w (W64 0) $$ [HJunk] as %ju #Hju
                  · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
                  wpx
                  wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z (W64 0)))
                    (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
                  · iframe Hq2 Hju
                  rw [show sint.Z (W64 0) = 0 from rfl, hkw]
                  wpx
                  wp_join_done
                · simp only [ite_true, pure_ok, Except.ok.injEq] at hjj
                  subst hjj
                  wpx
                  wp_apply wp_junkAt p s w $$ [Hs] as %wja2 %Hwja2
                  · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, hjb⟩
                  wpx
                  wp_apply wp_setInt g.Junk' s.junk w wja2 $$ [HJunk] as %ju #Hju
                  · iframe HJunk; ipureintro; rw [HWf.len_junk]; exact Hk1
                  wpx
                  wp_apply wp_set_junk q2 { ns2 with tn := tn } ju (setInt s.junk (sint.Z w) (sint.Z wja2))
                    (by rw [stp_setInt_len]; exact hjl) $$ [Hq2 Hju] as Hq2
                  · iframe Hq2 Hju
                  rw [Hwja2, hkw]
                  wpx
                  wp_join_done
          · have hxb := Hif
            simp only [stp_beq_false hxb, Bool.false_eq_true, ite_false] at hjunk
            have hj' := WOps.pure_ok_eq hjunk
            subst hj'
            wpx
            wp_apply wp_set_junk q2 { ns2 with tn := tn } g.Junk' _ hjl $$ [Hq2 HJunk] as Hq2
            · iframe Hq2 HJunk
            wpx
            wp_join_done
  wp_apply wp_notes p s n e ev nt $$ [Hs He] as %nu #Hnu
  · iframe Hs He; ipureintro; exact ⟨Hbf, hnt⟩
  wpx
  iunfold stateOwn at Hq2
  icases Hq2 with ⟨%g2, Hg2, #Hqf⟩
  ihave #Hqf2 := Hqf
  iNamedSuffix Hqf2 "q"
  iNamedSuffix Hfq "q"
  rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Minus_unfold.method_unfold]
  wpx
  wp_apply wp_minus g2.Viol' _ g.Viol' s.viol $$ [HViolq HViol] as %mu #Hmu
  · iframe HViolq HViol
  wpx
  rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Union_unfold.method_unfold]
  wpx
  have hnl := State.notes_length hnt
  have hvl := State.track_viol_length h2
  have hml := SSet.minus_length ns2.viol s.viol
  have hsv := hW.viol
  wp_apply wp_union nu nt mu (ns2.viol.minus s.viol) $$ [Hnu Hmu] as %un #Hun
  · iframe Hnu Hmu; ipureintro; omega
  wpx
  ihave Hq2 : stateOwn q2 { { { ns2 with tn := tn } with junk := junk } with i := sint.Z (g.I' + W64 1) }
      $$ [Hg2 Hqf]
  · iunfold stateOwn
    iexists { g2 with I' := g.I' + W64 1 }
    iframe Hg2
    iapply stateFields_with_i g2 _ (g.I' + W64 1)
    iexact Hqf
  have hi : sint.Z (g.I' + W64 1) = s.i + 1 := by
    have h1 := hW.i_pos; have h2 := hW.i_le; rw [← HI] at h1 h2; word
  iapply HΦ
  rw [← hi]
  isplitr
  · ipureintro; rfl
  iframe Hq2 Hun

end proof

end HraftCheck
end EtcdGrove
end Perennial
