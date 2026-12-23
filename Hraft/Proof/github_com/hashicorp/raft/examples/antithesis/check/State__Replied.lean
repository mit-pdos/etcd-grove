/-
Lean-first (no Rocq counterpart). #68 H1 P4 (2026-11-29): the proof of `State.Replied` (B 580-596):
`done'` (`repliedDone`) and `pending'` (`repliedPending`) set on a copy of the successor, each of
the Go's two `if` chains joined (`wp_join`) at the copy holding the Lean's successor so far.
-/
module

public import Proof.AbstractBullets
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Replied
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__pos
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Over
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SnapReq
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SnapFacts
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__node
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__src
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__peer
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__req
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.setDone
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.setPending
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Bump
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.AppendFact
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.compareAppend
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.OkP
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.TrackLaws
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -13% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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

/-- `Bump`'s premise on `s.done[k]`, `s` within budget. -/
theorem rpl_bump_pre {s : State} {bb : Nat} (hW : s.Within bb) (hbb : (bb : Int) < numBound) (k : Nat) :
    (∀ it ∈ s.done[k]!, bigOk it.c) ∧ ((s.done[k]!).length : Int) + 1 < 2 ^ 63 := by
  have h := WOps.getElem!_P (P := fun d : List DoneItem => d.length ≤ bb ∧ ∀ it ∈ d, it.m.NumsIn bb ∧ numIn bb it.c)
    k hW.done ⟨Nat.zero_le _, fun it hit => by cases hit⟩
  have hN := numBound_eq
  refine ⟨fun it hit => numIn.lt hbb (h.2 it hit).2, ?_⟩
  have := h.1; omega

theorem rpl_setDone_len (xs : List (List DoneItem)) (k : Int) (v : List DoneItem) :
    (setDone xs k v).length = xs.length := WOps.setAt_length xs k v

theorem rpl_setPending_len (xs : List (Option Fact)) (k : Int) (v : Option Fact) :
    (setPending xs k v).length = xs.length := WOps.setAt_length xs k v

theorem rpl_beq_false {a b : Str} (h : ¬ a = b) : (a == b) = false := by simp [h]

/-- A `Replied` leaf that writes nothing: the copy is `ns`. -/
macro "rnone" : tactic => `(tactic| (
  have hdd' := WOps.pure_ok_eq ‹(Pure.pure _ : EvalM _) = Except.ok _›
  subst hdd'
  wpx
  wp_join_done))

theorem rpl_reply_send : ((go!"rpc.reply" : Str) == go!"rpc.send") = false := by decide

theorem rpl_1 : sint.Z (W64 1) = 1 := by decide

theorem rpl_pos_lt (s : State) (n : Str) : s.pos n < s.cfg.server.length := by
  unfold State.pos
  split
  · rename_i k hk
    exact_mod_cast (List.idxOf?_eq_some_iff.1 hk).1
  · omega

theorem rpl_recv_reply : ((go!"rpc.recv" : Str) == go!"rpc.reply") = false := by decide

theorem rpl_m1 : sint.Z (W64 (-1)) = 0 - 1 := by decide

theorem rpl_numOk_m1 : numOk (sint.Z (W64 0 - W64 1)) := by
  unfold numOk numBound; rw [show W64 0 - W64 1 = W64 (-1) by rfl]; decide

theorem rpl_numOk_m1' : numOk (sint.Z (W64 (-1))) := by
  unfold numOk numBound; decide

theorem rpl_numOk_1 : numOk (sint.Z (W64 1)) := by
  unfold numOk numBound; decide

theorem rpl_pos_nat {s : State} {n : Str} {w : w64} (hw : sint.Z w = s.pos n) (h0 : 0 ≤ sint.Z w) :
    sint.nat w = (s.pos n).toNat ∧ sint.Z w < s.cfg.server.length := by
  refine ⟨by rw [show sint.nat w = (sint.Z w).toNat from rfl, hw], ?_⟩
  rw [hw]; rw [hw] at h0
  unfold State.pos at h0 ⊢
  split
  · rename_i k hk
    have := List.idxOf?_eq_some_iff.1 hk
    exact_mod_cast this.1
  · rename_i hk; rw [hk] at h0; simp at h0

theorem rpl_factsRO_head (sl : GoSlice) (f0 : Fact) (rest : List Fact) :
    factsRO (GF := GF) sl (f0 :: rest) ⊢ ∃ g : G.Fact, sliceAt sl (W64 0) g ∗ factRO g f0 := by
  have h := factsRO_at (GF := GF) sl (f0 :: rest) (W64 0)
    ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; simp⟩
  rw [show sint.nat (W64 0) = 0 from rfl, List.getElem!_cons_zero] at h
  exact h

set_option maxHeartbeats 1600000 in
set_option goose.wp.extras false in
theorem State.Replied.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_e : Event.e.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_node : Event.node.spec (GF := GF) (hG := hG))
    (wp_pos : State.pos.spec (GF := GF) (hG := hG))
    (wp_src : Event.src.spec (GF := GF) (hG := hG))
    (wp_req : Event.req.spec (GF := GF) (hG := hG))
    (wp_af : AppendFact.spec (GF := GF) (hG := hG))
    (wp_bump : Bump.spec (GF := GF) (hG := hG))
    (wp_setDone : setDone.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_peer : Event.peer.spec (GF := GF) (hG := hG))
    (wp_over : State.Over.spec (GF := GF) (hG := hG))
    (wp_rt : Req.term.spec (GF := GF) (hG := hG))
    (wp_snapReq : State.SnapReq.spec (GF := GF) (hG := hG))
    (wp_setPending : setPending.spec (GF := GF) (hG := hG))
    (wp_snapFacts : State.SnapFacts.spec (GF := GF) (hG := hG))
    (wp_ca : compareAppend.spec (GF := GF) (hG := hG)) :
    State.Replied.spec (GF := GF) (hG := hG) := by
  intro p s np ns e ev s'
  wp_start as ⟨#Hs, Hns, #He, %Hpre⟩
  obtain ⟨Hbf, Hcfg, Ho⟩ := Hpre
  obtain ⟨bb, hW, hnums, hroom⟩ := Hbf
  imod stateOwn_persist np ns $$ Hns with #Hns
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.replied at Ho
  obtain ⟨x0, hx0, Ho⟩ := bind_ok Ho
  obtain ⟨dd, hdd, Ho⟩ := bind_ok Ho
  obtain ⟨pp, hpp, Ho⟩ := bind_ok Ho
  have hs' := WOps.pure_ok_eq Ho
  subst hs'
  wpx
  wp_apply wp_clone np ns $$ [Hns] as %q Hq
  · iexact Hns
  wpx
  wp_apply wp_e e ev x0 $$ [He]
  · iframe He; ipureintro; exact hx0
  wpx
  have hbb : (bb : Int) < numBound := by have := hroom; omega
  have hdl : s.done.length = ns.cfg.server.length := by rw [Hcfg]; exact HWf.len_done
  wp_join iprop(stateOwn q { ns with done := dd } ∗ s_ptr ↦ p ∗ ev_ptr ↦ e ∗ e_ptr ↦ x0 ∗ out_ptr ↦ q)
    at next with [Hq s ev e out] as ⟨Hq, s, ev, e, out⟩
  · unfold State.repliedDone at hdd
    obtain ⟨c1, hc1, hdd⟩ := bind_ok hdd
    wp_if_destruct
    · -- e = rpc.reply
      simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc1
      obtain ⟨kd, hkd, hc1⟩ := bind_ok hc1
      wpx
      wp_apply wp_kind e ev kd $$ [He]
      · iframe He; ipureintro; exact hkd
      wpx
      wp_if_destruct
      · -- append
        simp only [beq_self_eq_true, pure_ok, Except.ok.injEq] at hc1
        subst hc1
        simp only [ite_true] at hdd
        obtain ⟨n0, hn0, hdd⟩ := bind_ok hdd
        wpx
        wp_apply wp_node e ev n0 $$ [He]
        · iframe He; ipureintro; exact hn0
        wpx
        wp_apply wp_pos p s n0 $$ [Hs] as %w %hw
        · iexact Hs
        wpx
        wp_if_destruct
        · have hk : s.pos n0 ≥ 0 := by rw [← hw]; exact Hif
          simp only [hk, ite_true] at hdd
          obtain ⟨hwn, hwl⟩ := rpl_pos_nat hw Hif
          obtain ⟨src0, hsrc0, hdd⟩ := bind_ok hdd
          obtain ⟨n1, hn1, hdd⟩ := bind_ok hdd
          obtain ⟨r0, hr0, hdd⟩ := bind_ok hdd
          obtain ⟨f0, hf0, hdd⟩ := bind_ok hdd
          have hdd' := WOps.pure_ok_eq hdd
          subst hdd'
          icases doneRO_at g.Done' s.done w ⟨Hif, by rw [HWf.len_done]; exact hwl⟩ $$ HDone with ⟨%dv, #Hdv, #Hdi⟩
          wpx
          wp_apply wp_load_at g.Done' w dv Hif $$ [Hdv]
          · iexact Hdv
          wpx
          wp_apply wp_src e ev src0 $$ [He]
          · iframe He; ipureintro; exact hsrc0
          wpx
          wp_apply wp_node e ev n1 $$ [He]
          · iframe He; ipureintro; exact hn1
          wpx
          wp_apply wp_req e ev r0 $$ [He] as %rp #Hrp
          · iframe He; ipureintro; exact hr0
          wpx
          wp_apply wp_af src0 n1 rp r0 f0 $$ [Hrp] as %gf #Hgf
          · iframe Hrp; ipureintro; exact hf0
          wpx
          wp_apply wp_bump dv _ gf f0 _ $$ [Hdi Hgf] as %bu #Hbu
          · iframe Hdi Hgf; ipureintro
            exact ⟨(rpl_bump_pre hW hbb _).1, rpl_numOk_m1, (rpl_bump_pre hW hbb _).2⟩
          wpx
          wp_apply wp_setDone g.Done' s.done w bu _ $$ [HDone Hbu] as %du #Hdu
          · iframe HDone Hbu; ipureintro; rw [HWf.len_done]; exact hwl
          wpx
          wp_apply wp_set_done q ns du (setDone s.done (sint.Z w) (bump s.done[sint.nat w]! f0 (sint.Z (W64 (-1)))))
            (by rw [rpl_setDone_len]; exact hdl) $$ [Hq Hdu] as Hq
          · iframe Hq Hdu
          wpx
          rw [← hwn, ← hw, ← rpl_m1]
          wp_join_done
        · have hk : ¬ (s.pos n0 ≥ 0) := by rw [← hw]; exact Hif
          simp only [hk, ite_false] at hdd
          rnone
      · have hka := Hif
        simp only [rpl_beq_false hka, pure_ok, Except.ok.injEq] at hc1
        subst hc1
        simp only [Bool.false_eq_true, ite_false] at hdd
        obtain ⟨c2, hc2, hdd⟩ := bind_ok hdd
        simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc2
        obtain ⟨x2, hx2, hc2⟩ := trl_andM hc2
        obtain ⟨kd2, hkd2, hx2⟩ := bind_ok hx2
        rw [hkd] at hkd2; cases hkd2
        wpx
        wp_apply wp_kind e ev kd $$ [He]
        · iframe He; ipureintro; exact hkd
        wpx
        wp_if_destruct
        · -- snapshot
          simp only [beq_self_eq_true, pure_ok, Except.ok.injEq] at hx2
          subst hx2
          rcases hc2 with ⟨h, -⟩ | ⟨-, hc2⟩
          · cases h
          obtain ⟨n0, hn0, hc2⟩ := bind_ok hc2
          obtain ⟨k0, hk0, hc2⟩ := bind_ok hc2
          have hc2' := WOps.pure_ok_eq hc2
          subst hc2'
          wpx
          wp_apply wp_node e ev n0 $$ [He]
          · iframe He; ipureintro; exact hn0
          wpx
          wp_apply wp_idx p s n0 k0 $$ [Hs] as %w ⟨%Hw, %Hwk⟩
          · iframe Hs; ipureintro; exact hk0
          have Hk0 : 0 ≤ sint.Z w := by omega
          have hwn : sint.nat w = k0 := by have := sint_nat_cast Hk0; omega
          have hkr : 0 ≤ sint.Z w ∧ sint.Z w < s.pending.length := by rw [HWf.len_pending]; omega
          icases pendingRO_at _ _ w hkr $$ HPending with ⟨%v, #Hv, #Hpv⟩
          wpx
          wp_apply wp_load_at g.Pending' w v Hk0 $$ [Hv]
          · iexact Hv
          wpx
          irevert Hpv
          rw [hwn]
          cases hpk : s.pending[k0]! with
          | none =>
            iintro #Hpv
            iunfold factPtrRO at Hpv
            icases Hpv with %Hnull
            subst Hnull
            simp only [hpk, Option.isSome_none, Bool.false_eq_true, ite_false, rpl_reply_send, pure_ok,
              andM_ok_false, ok_bind] at hdd
            wpx
            rnone
          | some m =>
            iintro #Hpv
            iunfold factPtrRO at Hpv
            icases Hpv with ⟨%gm, #Hgm, #Hm⟩
            ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hgm
            rw [decide_eq_false Hnn]
            simp only [hpk, Option.isSome_some, ite_true] at hdd
            obtain ⟨n1, hn1, hdd⟩ := bind_ok hdd
            obtain ⟨k1, hk1, hdd⟩ := bind_ok hdd
            rw [hn0] at hn1; cases hn1
            rw [hk0] at hk1; cases hk1
            simp only [hpk] at hdd
            have hdd' := WOps.pure_ok_eq hdd
            subst hdd'
            wpx
            wp_apply wp_node e ev n0 $$ [He]
            · iframe He; ipureintro; exact hn0
            wpx
            wp_apply wp_idx p s n0 k0 $$ [Hs] as %w2 ⟨%Hw2, -⟩
            · iframe Hs; ipureintro; exact hk0
            have hww : w2 = w := (sint_eq_iff _ _).2 (Hw2.trans Hw.symm)
            subst hww
            have hkd' : 0 ≤ sint.Z w2 ∧ sint.Z w2 < s.done.length := by rw [HWf.len_done]; omega
            icases doneRO_at g.Done' s.done w2 hkd' $$ HDone with ⟨%dv, #Hdv, #Hdi⟩
            wpx
            wp_apply wp_load_at g.Done' w2 dv Hk0 $$ [Hdv]
            · iexact Hdv
            wpx
            wp_apply wp_load_at g.Pending' w2 v Hk0 $$ [Hv]
            · iexact Hv
            wpx
            wp_apply wp_bump dv _ gm m _ $$ [Hdi Hm] as %bu #Hbu
            · iframe Hdi Hm; ipureintro
              exact ⟨(rpl_bump_pre hW hbb _).1, rpl_numOk_m1', (rpl_bump_pre hW hbb _).2⟩
            wpx
            wp_apply wp_setDone g.Done' s.done w2 bu _ $$ [HDone Hbu] as %du #Hdu
            · iframe HDone Hbu; ipureintro; exact hkd'.2
            wpx
            wp_apply wp_set_done q ns du (setDone s.done (sint.Z w2) (bump s.done[sint.nat w2]! m (sint.Z (W64 (-1)))))
              (by rw [rpl_setDone_len]; exact hdl) $$ [Hq Hdu] as Hq
            · iframe Hq Hdu
            wpx
            have hk0' : ((k0 : Nat) : Int) = sint.Z w2 := by omega
            rw [← rpl_m1, hk0', ← hwn]
            wp_join_done
        · have hks := Hif
          simp only [rpl_beq_false hks, pure_ok, Except.ok.injEq] at hx2
          subst hx2
          rcases hc2 with ⟨-, hc2⟩ | ⟨h, -⟩
          · subst hc2
            simp only [Bool.false_eq_true, ite_false, rpl_reply_send, pure_ok, andM_ok_false, ok_bind] at hdd
            wpx
            rnone
          · cases h
    · -- e ≠ rpc.reply
      have hxr := Hif
      simp only [rpl_beq_false hxr, pure_ok, andM_ok_false, Except.ok.injEq] at hc1
      subst hc1
      simp only [Bool.false_eq_true, ite_false] at hdd
      obtain ⟨c2, hc2, hdd⟩ := bind_ok hdd
      simp only [rpl_beq_false hxr, pure_ok, andM_ok_false, Except.ok.injEq] at hc2
      subst hc2
      simp only [Bool.false_eq_true, ite_false] at hdd
      obtain ⟨c3, hc3, hdd⟩ := bind_ok hdd
      wpx
      wp_if_destruct
      · exact absurd rfl hxr
      wpx
      wp_if_destruct
      · -- e = rpc.send
        simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc3
        obtain ⟨x3, hx3, h31, h32⟩ := orM_ok hc3
        obtain ⟨kd, hkd, hx3⟩ := bind_ok hx3
        have hx3' := WOps.pure_ok_eq hx3
        subst hx3'
        wpx
        wp_apply wp_kind e ev kd $$ [He]
        · iframe He; ipureintro; exact hkd
        wpx
        wp_if_destruct
        · -- append
          have hc3' := h31 (by simp)
          subst hc3'
          simp only [ite_true] at hdd
          -- k := s.pos(ev.peer()); if k >= 0 { out.Done = setDone(.., Bump(.., AppendFact(node, peer, req), 1)) }
          obtain ⟨pe0, hpe0, hdd⟩ := bind_ok hdd
          wpx
          wp_apply wp_peer e ev pe0 $$ [He]
          · iframe He; ipureintro; exact hpe0
          wpx
          wp_apply wp_pos p s pe0 $$ [Hs] as %w %hw
          · iexact Hs
          wpx
          wp_if_destruct
          · have hk : s.pos pe0 ≥ 0 := by rw [← hw]; exact Hif
            simp only [hk, ite_true] at hdd
            obtain ⟨hwn, hwl⟩ := rpl_pos_nat hw Hif
            obtain ⟨n1, hn1, hdd⟩ := bind_ok hdd
            obtain ⟨pe1, hpe1, hdd⟩ := bind_ok hdd
            obtain ⟨r0, hr0, hdd⟩ := bind_ok hdd
            obtain ⟨f0, hf0, hdd⟩ := bind_ok hdd
            have hdd' := WOps.pure_ok_eq hdd
            subst hdd'
            icases doneRO_at g.Done' s.done w ⟨Hif, by rw [HWf.len_done]; exact hwl⟩ $$ HDone with ⟨%dv, #Hdv, #Hdi⟩
            wpx
            wp_apply wp_load_at g.Done' w dv Hif $$ [Hdv]
            · iexact Hdv
            wpx
            wp_apply wp_node e ev n1 $$ [He]
            · iframe He; ipureintro; exact hn1
            wpx
            wp_apply wp_peer e ev pe1 $$ [He]
            · iframe He; ipureintro; exact hpe1
            wpx
            wp_apply wp_req e ev r0 $$ [He] as %rp #Hrp
            · iframe He; ipureintro; exact hr0
            wpx
            wp_apply wp_af n1 pe1 rp r0 f0 $$ [Hrp] as %gf #Hgf
            · iframe Hrp; ipureintro; exact hf0
            wpx
            wp_apply wp_bump dv _ gf f0 _ $$ [Hdi Hgf] as %bu #Hbu
            · iframe Hdi Hgf; ipureintro
              exact ⟨(rpl_bump_pre hW hbb _).1, rpl_numOk_1, (rpl_bump_pre hW hbb _).2⟩
            wpx
            wp_apply wp_setDone g.Done' s.done w bu _ $$ [HDone Hbu] as %du #Hdu
            · iframe HDone Hbu; ipureintro; rw [HWf.len_done]; exact hwl
            wpx
            wp_apply wp_set_done q ns du (setDone s.done (sint.Z w) (bump s.done[sint.nat w]! f0 (sint.Z (W64 1))))
              (by rw [rpl_setDone_len]; exact hdl) $$ [Hq Hdu] as Hq
            · iframe Hq Hdu
            wpx
            rw [← hwn, ← hw, ← rpl_1]
            wp_join_done
          · have hk : ¬ (s.pos pe0 ≥ 0) := by rw [← hw]; exact Hif
            simp only [hk, ite_false] at hdd
            rnone
        · have hka := Hif
          have hc3' := h32 (rpl_beq_false hka)
          simp only [hkd, ok_bind, pure_ok, Except.ok.injEq] at hc3'
          wpx
          wp_apply wp_kind e ev kd $$ [He]
          · iframe He; ipureintro; exact hkd
          wpx
          wp_if_destruct
          · -- heartbeat
            simp only [beq_self_eq_true] at hc3'
            subst hc3'
            simp only [ite_true] at hdd
            -- k := s.pos(ev.peer()); if k >= 0 { out.Done = setDone(.., Bump(.., AppendFact(node, peer, req), 1)) }
            obtain ⟨pe0, hpe0, hdd⟩ := bind_ok hdd
            wpx
            wp_apply wp_peer e ev pe0 $$ [He]
            · iframe He; ipureintro; exact hpe0
            wpx
            wp_apply wp_pos p s pe0 $$ [Hs] as %w %hw
            · iexact Hs
            wpx
            wp_if_destruct
            · have hk : s.pos pe0 ≥ 0 := by rw [← hw]; exact Hif
              simp only [hk, ite_true] at hdd
              obtain ⟨hwn, hwl⟩ := rpl_pos_nat hw Hif
              obtain ⟨n1, hn1, hdd⟩ := bind_ok hdd
              obtain ⟨pe1, hpe1, hdd⟩ := bind_ok hdd
              obtain ⟨r0, hr0, hdd⟩ := bind_ok hdd
              obtain ⟨f0, hf0, hdd⟩ := bind_ok hdd
              have hdd' := WOps.pure_ok_eq hdd
              subst hdd'
              icases doneRO_at g.Done' s.done w ⟨Hif, by rw [HWf.len_done]; exact hwl⟩ $$ HDone with ⟨%dv, #Hdv, #Hdi⟩
              wpx
              wp_apply wp_load_at g.Done' w dv Hif $$ [Hdv]
              · iexact Hdv
              wpx
              wp_apply wp_node e ev n1 $$ [He]
              · iframe He; ipureintro; exact hn1
              wpx
              wp_apply wp_peer e ev pe1 $$ [He]
              · iframe He; ipureintro; exact hpe1
              wpx
              wp_apply wp_req e ev r0 $$ [He] as %rp #Hrp
              · iframe He; ipureintro; exact hr0
              wpx
              wp_apply wp_af n1 pe1 rp r0 f0 $$ [Hrp] as %gf #Hgf
              · iframe Hrp; ipureintro; exact hf0
              wpx
              wp_apply wp_bump dv _ gf f0 _ $$ [Hdi Hgf] as %bu #Hbu
              · iframe Hdi Hgf; ipureintro
                exact ⟨(rpl_bump_pre hW hbb _).1, rpl_numOk_1, (rpl_bump_pre hW hbb _).2⟩
              wpx
              wp_apply wp_setDone g.Done' s.done w bu _ $$ [HDone Hbu] as %du #Hdu
              · iframe HDone Hbu; ipureintro; rw [HWf.len_done]; exact hwl
              wpx
              wp_apply wp_set_done q ns du (setDone s.done (sint.Z w) (bump s.done[sint.nat w]! f0 (sint.Z (W64 1))))
                (by rw [rpl_setDone_len]; exact hdl) $$ [Hq Hdu] as Hq
              · iframe Hq Hdu
              wpx
              rw [← hwn, ← hw, ← rpl_1]
              wp_join_done
            · have hk : ¬ (s.pos pe0 ≥ 0) := by rw [← hw]; exact Hif
              simp only [hk, ite_false] at hdd
              rnone
          · have hkh := Hif
            simp only [rpl_beq_false hkh] at hc3'
            subst hc3'
            simp only [Bool.false_eq_true, ite_false] at hdd
            obtain ⟨c4, hc4, hdd⟩ := bind_ok hdd
            simp only [beq_self_eq_true, pure_ok, andM_ok_true, hkd, ok_bind] at hc4
            wpx
            wp_apply wp_kind e ev kd $$ [He]
            · iframe He; ipureintro; exact hkd
            wpx
            wp_if_destruct
            · -- snapshot
              simp only [beq_self_eq_true, andM_ok_true] at hc4
              obtain ⟨rq, hrq, hc4⟩ := bind_ok hc4
              obtain ⟨t, ht, hc4⟩ := bind_ok hc4
              have hc4' := WOps.pure_ok_eq hc4
              subst hc4'
              wpx
              wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
              · iframe He; ipureintro; exact hrq
              wpx
              wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
              · iframe Hrp; ipureintro; exact ht
              wpx
              wp_apply wp_over p s wt $$ [Hs]
              · iexact Hs
              rw [Hwt]
              wpx
              cases hov : s.over t
              · simp only [hov, Bool.not_false, ite_true] at hdd
                obtain ⟨pe0, hpe0, hdd⟩ := bind_ok hdd
                wpx
                wp_apply wp_peer e ev pe0 $$ [He]
                · iframe He; ipureintro; exact hpe0
                wpx
                wp_apply wp_pos p s pe0 $$ [Hs] as %w %hw
                · iexact Hs
                wpx
                wp_if_destruct
                · have hk : s.pos pe0 ≥ 0 := by rw [← hw]; exact Hif
                  simp only [hk, ite_true] at hdd
                  obtain ⟨hwn, hwl⟩ := rpl_pos_nat hw Hif
                  obtain ⟨n1, hn1, hdd⟩ := bind_ok hdd
                  obtain ⟨pe1, hpe1, hdd⟩ := bind_ok hdd
                  obtain ⟨r1, hr1, hdd⟩ := bind_ok hdd
                  obtain ⟨r0, hr0, hdd⟩ := bind_ok hdd
                  obtain ⟨f0, hf0, hdd⟩ := bind_ok hdd
                  have hdd' := WOps.pure_ok_eq hdd
                  subst hdd'
                  icases doneRO_at g.Done' s.done w ⟨Hif, by rw [HWf.len_done]; exact hwl⟩ $$ HDone with ⟨%dv, #Hdv, #Hdi⟩
                  wpx
                  wp_apply wp_load_at g.Done' w dv Hif $$ [Hdv]
                  · iexact Hdv
                  wpx
                  wp_apply wp_node e ev n1 $$ [He]
                  · iframe He; ipureintro; exact hn1
                  wpx
                  wp_apply wp_peer e ev pe1 $$ [He]
                  · iframe He; ipureintro; exact hpe1
                  wpx
                  wp_apply wp_req e ev r1 $$ [He] as %rp #Hrp
                  · iframe He; ipureintro; exact hr1
                  wpx
                  wp_apply wp_snapReq p s rp r1 r0 $$ [Hs Hrp] as %rr Hrr
                  · iframe Hs Hrp; ipureintro; exact hr0
                  ihave Hrr2 := reqPtrOwn_persist rr r0 $$ Hrr
                  imod Hrr2 with #Hrr2
                  wpx
                  wp_apply wp_af n1 pe1 rr r0 f0 $$ [Hrr2] as %gf #Hgf
                  · iframe Hrr2; ipureintro; exact hf0
                  wpx
                  wp_apply wp_bump dv _ gf f0 _ $$ [Hdi Hgf] as %bu #Hbu
                  · iframe Hdi Hgf; ipureintro
                    exact ⟨(rpl_bump_pre hW hbb _).1, rpl_numOk_1, (rpl_bump_pre hW hbb _).2⟩
                  wpx
                  wp_apply wp_setDone g.Done' s.done w bu _ $$ [HDone Hbu] as %du #Hdu
                  · iframe HDone Hbu; ipureintro; rw [HWf.len_done]; exact hwl
                  wpx
                  wp_apply wp_set_done q ns du (setDone s.done (sint.Z w) (bump s.done[sint.nat w]! f0 (sint.Z (W64 1))))
                    (by rw [rpl_setDone_len]; exact hdl) $$ [Hq Hdu] as Hq
                  · iframe Hq Hdu
                  wpx
                  rw [← hwn, ← hw, ← rpl_1]
                  wp_join_done
                · have hk : ¬ (s.pos pe0 ≥ 0) := by rw [← hw]; exact Hif
                  simp only [hk, ite_false] at hdd
                  rnone
              · simp only [hov, Bool.not_true, Bool.false_eq_true, ite_false] at hdd
                wpx
                rnone
            · have hks := Hif
              simp only [rpl_beq_false hks, andM_ok_false, Except.ok.injEq] at hc4
              subst hc4
              simp only [Bool.false_eq_true, ite_false] at hdd
              wpx
              rnone
      · have hxs := Hif
        simp only [rpl_beq_false hxs, pure_ok, andM_ok_false, Except.ok.injEq] at hc3
        subst hc3
        simp only [Bool.false_eq_true, ite_false] at hdd
        obtain ⟨c4, hc4, hdd⟩ := bind_ok hdd
        simp only [rpl_beq_false hxs, pure_ok, andM_ok_false, Except.ok.injEq] at hc4
        subst hc4
        simp only [Bool.false_eq_true, ite_false] at hdd
        wpx
        wp_if_destruct
        · exact absurd rfl hxs
        wpx
        rnone
  unfold State.repliedPending at hpp
  have hpl : s.pending.length = ns.cfg.server.length := by rw [Hcfg]; exact HWf.len_pending
  obtain ⟨c1, hc1, hpp⟩ := bind_ok hpp
  wp_if_destruct
  · -- e = rpc.recv
    simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc1
    obtain ⟨kd, hkd, hc1⟩ := bind_ok hc1
    have hc1' := WOps.pure_ok_eq hc1
    subst hc1'
    wpx
    wp_apply wp_kind e ev kd $$ [He]
    · iframe He; ipureintro; exact hkd
    wpx
    wp_if_destruct
    · -- append
      simp only [beq_self_eq_true, ite_true] at hpp
      obtain ⟨n0, hn0, hpp⟩ := bind_ok hpp
      wpx
      wp_apply wp_node e ev n0 $$ [He]
      · iframe He; ipureintro; exact hn0
      wpx
      wp_apply wp_pos p s n0 $$ [Hs] as %w %hw
      · iexact Hs
      wpx
      wp_if_destruct
      · have hk : s.pos n0 ≥ 0 := by rw [← hw]; exact Hif
        simp only [hk, ite_true] at hpp
        obtain ⟨hwn, hwl⟩ := rpl_pos_nat hw Hif
        obtain ⟨src0, hsrc0, hpp⟩ := bind_ok hpp
        obtain ⟨n1, hn1, hpp⟩ := bind_ok hpp
        obtain ⟨r0, hr0, hpp⟩ := bind_ok hpp
        obtain ⟨f0, hf0, hpp⟩ := bind_ok hpp
        have hpp' := WOps.pure_ok_eq hpp
        subst hpp'
        wpx
        wp_apply wp_src e ev src0 $$ [He]
        · iframe He; ipureintro; exact hsrc0
        wpx
        wp_apply wp_node e ev n1 $$ [He]
        · iframe He; ipureintro; exact hn1
        wpx
        wp_apply wp_req e ev r0 $$ [He] as %rp #Hrp
        · iframe He; ipureintro; exact hr0
        wpx
        wp_apply wp_af src0 n1 rp r0 f0 $$ [Hrp] as %gf #Hgf
        · iframe Hrp; ipureintro; exact hf0
        wpx
        ipersist m
        wp_apply wp_setPending g.Pending' s.pending w m_ptr (some f0) $$ [HPending] as %pu #Hpu
        · iframe HPending
          isplitl
          · iunfold factPtrRO; iexists gf; iframe m Hgf
          ipureintro; rw [HWf.len_pending]; exact hwl
        wpx
        wp_apply wp_set_pending q { ns with done := dd } pu (setPending s.pending (sint.Z w) (some f0))
          (by rw [rpl_setPending_len]; exact hpl) $$ [Hq Hpu] as Hq
        · iframe Hq Hpu
        rw [← hw]
        wpx
        iapply HΦ
        iexact Hq
      · have hk : ¬ (s.pos n0 ≥ 0) := by rw [← hw]; exact Hif
        simp only [hk, ite_false] at hpp
        have hpp' := WOps.pure_ok_eq hpp
        subst hpp'
        wpx
        iapply HΦ
        iexact Hq
    · have hka := Hif
      simp only [rpl_beq_false hka, Bool.false_eq_true, ite_false] at hpp
      obtain ⟨c2, hc2, hpp⟩ := bind_ok hpp
      simp only [beq_self_eq_true, pure_ok, andM_ok_true, hkd, ok_bind] at hc2
      have hc2' := WOps.pure_ok_eq hc2
      subst hc2'
      wpx
      wp_apply wp_kind e ev kd $$ [He]
      · iframe He; ipureintro; exact hkd
      wpx
      wp_if_destruct
      · -- snapshot
        simp only [beq_self_eq_true, ite_true] at hpp
        obtain ⟨n0, hn0, hpp⟩ := bind_ok hpp
        wpx
        wp_apply wp_node e ev n0 $$ [He]
        · iframe He; ipureintro; exact hn0
        wpx
        wp_apply wp_pos p s n0 $$ [Hs] as %w %hw
        · iexact Hs
        wpx
        wp_if_destruct
        · have hk : s.pos n0 ≥ 0 := by rw [← hw]; exact Hif
          simp only [hk, ite_true] at hpp
          obtain ⟨hwn, hwl⟩ := rpl_pos_nat hw Hif
          obtain ⟨n1, hn1, hpp⟩ := bind_ok hpp
          obtain ⟨src0, hsrc0, hpp⟩ := bind_ok hpp
          obtain ⟨r0, hr0, hpp⟩ := bind_ok hpp
          obtain ⟨fs0, hfs0, hpp⟩ := bind_ok hpp
          wpx
          wp_apply wp_node e ev n1 $$ [He]
          · iframe He; ipureintro; exact hn1
          wpx
          wp_apply wp_src e ev src0 $$ [He]
          · iframe He; ipureintro; exact hsrc0
          wpx
          wp_apply wp_req e ev r0 $$ [He] as %rp #Hrp
          · iframe He; ipureintro; exact hr0
          wpx
          wp_apply wp_snapFacts p s n1 src0 rp r0 fs0 $$ [Hs Hrp] as %fsl #Hfs
          · iframe Hs Hrp; ipureintro; exact hfs0
          ihave %Hfl := factsRO_len _ _ $$ Hfs
          wpx
          wp_if_destruct
          · -- no snapshot fact
            have hnil : fs0 = [] := by
              apply List.eq_nil_of_length_eq_zero; rw [Hif] at Hfl; simp at Hfl; omega
            subst hnil
            have hpp' := WOps.pure_ok_eq hpp
            subst hpp'
            wpx
            wp_apply wp_setPending g.Pending' s.pending w null none $$ [HPending] as %pu #Hpu
            · iframe HPending
              isplitl
              · iunfold factPtrRO; ipureintro; rfl
              ipureintro; rw [HWf.len_pending]; exact hwl
            wpx
            wp_apply wp_set_pending q { ns with done := dd } pu (setPending s.pending (sint.Z w) none)
              (by rw [rpl_setPending_len]; exact hpl) $$ [Hq Hpu] as Hq
            · iframe Hq Hpu
            rw [← hw]
            wpx
            iapply HΦ
            iexact Hq
          · cases fs0 with
            | nil => exfalso; apply Hif; simp at Hfl; exact (sint_eq_iff _ _).2 (by rw [Hfl]; rfl)
            | cons f0 rest =>
            simp only at hpp
            have hpp' := WOps.pure_ok_eq hpp
            subst hpp'
            simp only [List.length_cons] at Hfl
            icases rpl_factsRO_head fsl f0 rest $$ Hfs with ⟨%g0, #Hg0, #Hf0⟩
            wp_apply wp_load_at fsl (W64 0) g0 (by decide) $$ [Hg0]
            · iexact Hg0
            wpx
            have hsl : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z fsl.len ∧ sint.Z fsl.len ≤ sint.Z fsl.len := by
              refine ⟨by decide, ?_, Int.le_refl _⟩; rw [Hfl]; rw [show sint.Z (W64 1) = 1 from rfl]; omega
            ihave #Hfs' := Hfs
            iunfold factsRO at Hfs'
            icases Hfs' with ⟨%gs, #Hgs, -⟩
            ihave %Hwf := ownSlice_wf $$ Hgs
            rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z fsl.len ∧
              sint.Z fsl.len ≤ sint.Z fsl.cap from ⟨hsl.1, hsl.2.1, Hwf.2⟩))]
            have hsub : subslice (sint.nat (W64 1)) (sint.nat fsl.len) (f0 :: rest) = rest := by
              have : sint.nat fsl.len = rest.length + 1 := by
                rw [show sint.nat fsl.len = (sint.Z fsl.len).toNat from rfl, Hfl]; omega
              rw [this, show sint.nat (W64 1) = 1 from rfl]
              unfold subslice; simp
            ihave #Hrs : factsRO (slice.slice fsl G.Fact (W64 1) fsl.len) rest $$ [Hfs]
            · have h := factsRO_subslice (GF := GF) fsl (f0 :: rest) (W64 1) fsl.len hsl
              rw [hsub] at h
              iapply h; iexact Hfs
            ihave %Hrl := factsRO_len _ _ $$ Hrs
            wpx
            ihave IH : iprop(∃ (n : w64) (gb gfv : G.Fact),
                "i" ∷ i_ptr ↦ n ∗ "best" ∷ best_ptr ↦ gb ∗ "f" ∷ f_ptr ↦ gfv ∗
                "Hgb" ∷ factRO gb ((rest.take (sint.nat n)).foldl
                  (fun best f => if compareAppend f best < 0 then f else best) f0) ∗
                "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ rest.length⌝) $$ [i best f]
            · iexists _, _, _
              iframe
              isplitr
              · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.foldl_nil]
                iexact Hf0
              ipureintro; exact ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩
            set_option goose.wp.extras true in wp_for IH
            icases Hgb with #Hgb
            obtain ⟨hn0, hn1⟩ := Hn
            set_option goose.wp.extras true in wp_if_destruct
            · have hlen1 : sint.Z (fsl.len - W64 1) = rest.length := by
                have := Hfl; rw [show sint.Z (W64 1) = 1 from rfl] at hsl; word
              have Hif' := Hif
              rw [hlen1] at Hif'
              have hlt : sint.nat n < rest.length := by word
              rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z (fsl.len - W64 1) from
                ⟨hn0, by rw [hlen1]; exact Hif'⟩))]
              have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
              have hp1 : sint.Z (n + W64 1) ≤ rest.length := by word
              have hp0 : 0 ≤ sint.Z (n + W64 1) := by word
              obtain ⟨y, hy⟩ : ∃ y, rest[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
              icases factsRO_at _ rest n ⟨hn0, by omega⟩ $$ Hrs with ⟨%gy, #Hgy, #Hfy⟩
              have hyy : rest[sint.nat n]! = y := by simp [hy]
              rw [hyy]
              iunfold sliceAt at Hgy
              icases Hgy with ⟨%xs, #Hxs, %Hx⟩
              wp_apply wp_load_slice_index _ (sint.Z n) xs DFrac.discard gy hn0 $$ [Hxs] as -
              · isplitr
                · iexact Hxs
                ipureintro; exact Hx
              wpx
              wp_apply wp_ca gy y gb _ $$ [Hfy Hgb] as %wc %Hwc
              · iframe Hfy Hgb
              wpx
              have hstep := fold_take_succ (fun best f => if compareAppend f best < 0 then f else best) f0
                rest (sint.nat n) y hy
              wp_if_destruct
              · have hlt0 : compareAppend y ((rest.take (sint.nat n)).foldl
                    (fun best f => if compareAppend f best < 0 then f else best) f0) < 0 := by rw [← Hwc]; exact Hif
                wpx
                wp_for_post
                iframe
                iexists _, _, _
                iframe
                isplitr
                · rw [hn1', hstep]; simp only [hlt0, ite_true]; iexact Hfy
                ipureintro; exact ⟨hp0, hp1⟩
              · have hlt0 : ¬ compareAppend y ((rest.take (sint.nat n)).foldl
                    (fun best f => if compareAppend f best < 0 then f else best) f0) < 0 := by rw [← Hwc]; exact Hif
                wpx
                wp_for_post
                iframe
                iexists _, _, _
                iframe
                isplitr
                · rw [hn1', hstep]; simp only [hlt0, ite_false]; iexact Hgb
                ipureintro; exact ⟨hp0, hp1⟩
            · have hlen1 : sint.Z (fsl.len - W64 1) = rest.length := by
                have := Hfl; rw [show sint.Z (W64 1) = 1 from rfl] at hsl; word
              have Hif' := Hif
              rw [hlen1] at Hif'
              have hnx : sint.nat n = rest.length := by word
              rw [hnx, List.take_length]
              icases Hgb with #Hgb
              ipersist best
              wp_apply wp_setPending g.Pending' s.pending w best_ptr
                  (some (rest.foldl (fun best f => if compareAppend f best < 0 then f else best) f0))
                  $$ [HPending] as %pu #Hpu
              · iframe HPending
                isplitl
                · iunfold factPtrRO; iexists gb; iframe best Hgb
                ipureintro; rw [HWf.len_pending]; exact hwl
              wpx
              wp_apply wp_set_pending q { ns with done := dd } pu
                (setPending s.pending (sint.Z w) (some (rest.foldl (fun best f => if compareAppend f best < 0 then f else best) f0)))
                (by rw [rpl_setPending_len]; exact hpl) $$ [Hq Hpu] as Hq
              · iframe Hq Hpu
              rw [← hw]
              wpx
              iapply HΦ
              iexact Hq
        · have hk : ¬ (s.pos n0 ≥ 0) := by rw [← hw]; exact Hif
          simp only [hk, ite_false] at hpp
          have hpp' := WOps.pure_ok_eq hpp
          subst hpp'
          wpx
          iapply HΦ
          iexact Hq
      · have hks := Hif
        simp only [rpl_beq_false hks, Bool.false_eq_true, ite_false, rpl_recv_reply, pure_ok, andM_ok_false,
          ok_bind] at hpp
        have hpp' := WOps.pure_ok_eq hpp
        subst hpp'
        wpx
        iapply HΦ
        iexact Hq
  · have hxr := Hif
    simp only [rpl_beq_false hxr, pure_ok, andM_ok_false, Except.ok.injEq] at hc1
    subst hc1
    simp only [Bool.false_eq_true, ite_false] at hpp
    obtain ⟨c2, hc2, hpp⟩ := bind_ok hpp
    simp only [rpl_beq_false hxr, pure_ok, andM_ok_false, Except.ok.injEq] at hc2
    subst hc2
    simp only [Bool.false_eq_true, ite_false] at hpp
    obtain ⟨c3, hc3, hpp⟩ := bind_ok hpp
    wpx
    wp_if_destruct
    · exact absurd rfl hxr
    wpx
    wp_if_destruct
    · -- e = rpc.reply
      simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hc3
      obtain ⟨x3, hx3, h31, h32⟩ := orM_ok hc3
      obtain ⟨kd, hkd, hx3⟩ := bind_ok hx3
      have hx3' := WOps.pure_ok_eq hx3
      subst hx3'
      wpx
      wp_apply wp_kind e ev kd $$ [He]
      · iframe He; ipureintro; exact hkd
      wpx
      wp_if_destruct
      · have hc3' := h31 (by simp)
        subst hc3'
        simp only [ite_true] at hpp
        -- out.Pending = setPending(s.Pending, s.pos(ev.node()), nil)
        obtain ⟨n0, hn0, hpp⟩ := bind_ok hpp
        have hpp' := WOps.pure_ok_eq hpp
        subst hpp'
        wpx
        wp_apply wp_node e ev n0 $$ [He]
        · iframe He; ipureintro; exact hn0
        wpx
        wp_apply wp_pos p s n0 $$ [Hs] as %w %hw
        · iexact Hs
        wpx
        wp_apply wp_setPending g.Pending' s.pending w null none $$ [HPending] as %pu #Hpu
        · iframe HPending
          isplitl
          · iunfold factPtrRO; ipureintro; rfl
          ipureintro; rw [HWf.len_pending, hw]; exact rpl_pos_lt s n0
        wpx
        wp_apply wp_set_pending q { ns with done := dd } pu (setPending s.pending (sint.Z w) none)
          (by rw [rpl_setPending_len]; exact hpl) $$ [Hq Hpu] as Hq
        · iframe Hq Hpu
        rw [← hw]
        wpx
        iapply HΦ
        iexact Hq
      · have hka := Hif
        have hc3' := h32 (rpl_beq_false hka)
        simp only [hkd, ok_bind, pure_ok, Except.ok.injEq] at hc3'
        wpx
        wp_apply wp_kind e ev kd $$ [He]
        · iframe He; ipureintro; exact hkd
        wpx
        wp_if_destruct
        · simp only [beq_self_eq_true] at hc3'
          subst hc3'
          simp only [ite_true] at hpp
          -- out.Pending = setPending(s.Pending, s.pos(ev.node()), nil)
          obtain ⟨n0, hn0, hpp⟩ := bind_ok hpp
          have hpp' := WOps.pure_ok_eq hpp
          subst hpp'
          wpx
          wp_apply wp_node e ev n0 $$ [He]
          · iframe He; ipureintro; exact hn0
          wpx
          wp_apply wp_pos p s n0 $$ [Hs] as %w %hw
          · iexact Hs
          wpx
          wp_apply wp_setPending g.Pending' s.pending w null none $$ [HPending] as %pu #Hpu
          · iframe HPending
            isplitl
            · iunfold factPtrRO; ipureintro; rfl
            ipureintro; rw [HWf.len_pending, hw]; exact rpl_pos_lt s n0
          wpx
          wp_apply wp_set_pending q { ns with done := dd } pu (setPending s.pending (sint.Z w) none)
            (by rw [rpl_setPending_len]; exact hpl) $$ [Hq Hpu] as Hq
          · iframe Hq Hpu
          rw [← hw]
          wpx
          iapply HΦ
          iexact Hq
        · have hks := Hif
          simp only [rpl_beq_false hks] at hc3'
          subst hc3'
          simp only [Bool.false_eq_true, ite_false, rpl_beq_false (show ¬ (go!"rpc.reply" : Str) = go!"boot" by decide)] at hpp
          have hpp' := WOps.pure_ok_eq hpp
          subst hpp'
          wpx
          wpx
          iapply HΦ
          iexact Hq
    · have hxp := Hif
      simp only [rpl_beq_false hxp, pure_ok, andM_ok_false, Except.ok.injEq] at hc3
      subst hc3
      simp only [Bool.false_eq_true, ite_false] at hpp
      wpx
      wp_if_destruct
      · -- boot
        simp only [beq_self_eq_true, ite_true] at hpp
        -- out.Pending = setPending(s.Pending, s.pos(ev.node()), nil)
        obtain ⟨n0, hn0, hpp⟩ := bind_ok hpp
        have hpp' := WOps.pure_ok_eq hpp
        subst hpp'
        wpx
        wp_apply wp_node e ev n0 $$ [He]
        · iframe He; ipureintro; exact hn0
        wpx
        wp_apply wp_pos p s n0 $$ [Hs] as %w %hw
        · iexact Hs
        wpx
        wp_apply wp_setPending g.Pending' s.pending w null none $$ [HPending] as %pu #Hpu
        · iframe HPending
          isplitl
          · iunfold factPtrRO; ipureintro; rfl
          ipureintro; rw [HWf.len_pending, hw]; exact rpl_pos_lt s n0
        wpx
        wp_apply wp_set_pending q { ns with done := dd } pu (setPending s.pending (sint.Z w) none)
          (by rw [rpl_setPending_len]; exact hpl) $$ [Hq Hpu] as Hq
        · iframe Hq Hpu
        rw [← hw]
        wpx
        iapply HΦ
        iexact Hq
      · have hxb := Hif
        simp only [rpl_beq_false hxb, Bool.false_eq_true, ite_false] at hpp
        have hpp' := WOps.pure_ok_eq hpp
        subst hpp'
        wpx
        iapply HΦ
        iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial
