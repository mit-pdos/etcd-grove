/-
Lean-first (no Rocq counterpart).

# #68 H2b: an append's failure reply whose commit moved (helper hm, 2026-12-01;
`notes/hraft-antithesis-h2-refinement.md` §12.6, row R9)

The binding's `Reply` for an append's failure (B 388-390) is the refused vote's arm: the response's term at most the
node's, then `IF moved THEN LateCommit(n, ev.commit)`; and `Replied` (B 580-596) clears the node's pending request.
So the proof is `C.sim_replyVoteMoved`'s refused case (`LedCommit` from the leader commit's acks, `Track`'s commit)
with `C.sim_replyAppendFail`'s `Replied` (`sim_pend` on the replied state gives the nodes at the cleared flight).
`RxRep.lean`'s `sim_replyAppendFailMoved.law` is this statement. Defs tier.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Commit

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-- **rpc.reply, an append's failure whose commit moved** (B 388-390, `LateCommit`; then `Replied`): as
`sim_replyAppendFail.law`, the reported commit `cm` above the node's, within its durable prefix, a leader commit of a
term at most the node's (R4's leader `cidxProv`). -/
theorem sim_replyAppendFailMoved_ok :
    ∀ (cfg : HraftCheck.Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
      (T prev pt : Nat) (ents : RLog) (lci rt cm k : Nat),
      Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → S.cfg.server[k]? = some (nameOf i) →
      rt ≤ (V i).cur.term → S.commitIndex[k]! < cm → cm ≤ (σ.srv i).dur.1 →
      (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' cm) →
      ∃ S', Takes S (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
          (aeRespOf rt false) cm)) S' ∧
        Sim cfg S' σ (upd V i { V i with flight := none }) := by
  intro cfg S σ V i src T prev pt ents lci rt cm k0 hS hP hi hready hk00 hrt hmv hcd hwhy
  refine takes_of_step (fun S' => Sim cfg S' σ (upd V i { V i with flight := none })) hS hP ?_
  intro S₁ hstar _
  obtain ⟨hS1, htok1, ⟨l0, ms0, d0, hfr⟩, -⟩ := gc_reach hS hP hstar
  have hC1 := hS1.com
  obtain ⟨k, hk0, hk, hsnap, hbase, hnode⟩ := node_snap hS1 hi
  have hkk : k = k0 := by
    have h1 : S₁.cfg.server[k0]? = some (nameOf i) := by rw [hfr]; exact hk00
    have := (idx_node hS1 h1).symm.trans hk
    exact (Except.ok.inj this).symm
  subst hkk
  have hmv1 : S₁.commitIndex[k]! < (cm : Int) := by
    have : S₁.commitIndex = S.commitIndex := by rw [hfr]
    rw [this]; exact hmv
  let ev := atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) (aeRespOf rt false) cm)
  have he : ev.e_ = .ok go!"rpc.reply" := Event.e_of _ rfl (by simp only [ev]; bits)
  have hn : ev.node_ = .ok (nameOf i) := Event.node_of _ rfl (by simp only [ev]; bits)
  have hkd : ev.kind_ = .ok go!"append" := Event.kind_of _ rfl (by simp only [ev]; bits)
  have hsr : ev.src_ = .ok (nameOf src) := Event.src_of _ rfl (by simp only [ev]; bits)
  have hrq : ev.req_ = .ok (aeReqOf T prev pt ents lci) := Event.req_of _ rfl (by simp only [ev]; bits)
  have hrs : ev.resp_ = .ok (aeRespOf rt false) := Event.resp_of _ rfl (by simp only [ev]; bits)
  have hcmt : ev.commit_ = .ok (cm : Int) := Event.commit_of _ rfl (by simp only [ev]; bits)
  have hrt' : (aeReqOf T prev pt ents lci).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrp : (aeReqOf T prev pt ents lci).prevLogIndex_ = .ok (prev : Int) := Req.prevLogIndex_of _ rfl (by bits)
  have hrpt : (aeReqOf T prev pt ents lci).prevLogTerm_ = .ok (pt : Int) := Req.prevLogTerm_of _ rfl (by bits)
  have hre : (aeReqOf T prev pt ents lci).entries_ = .ok (logOf ents) := Req.entries_of _ rfl (by bits)
  have hrc : (aeReqOf T prev pt ents lci).commit_ = .ok (lci : Int) := Req.commit_of _ rfl (by bits)
  have hsu : (aeRespOf rt false).success_ = .ok false := Resp.success_of _ rfl (by bits)
  have hrsT : (aeRespOf rt false).term_ = .ok (rt : Int) := Resp.term_of _ rfl (by bits)
  have hrd := readyHas hS hP hstar hready
  have hpos : S₁.pos (nameOf i) = k := pos_of_getElem? (server_nodup hS1) hk0
  have hmvD : S₁.moved k ev = .ok true := by
    unfold State.moved; rw [hcmt]; simp only [ev_ok_bind, ev_pure, decide_eq_true hmv1]
  have hct := getElem!_of_simNode_ct hnode
  have hle : decide ((rt : Int) ≤ S₁.currentTerm[k]!) = true := by rw [hct]; simp; omega
  have hlog : S₁.log[k]! = logOf (V i).cur.log := get!_of hnode.2.2.2.2.2.1
  obtain ⟨c0, hc0, hc0ch, hc0d⟩ := hC1.commitOk i hi k hk0
  have hci0 : S₁.commitIndex[k]! = (c0 : Int) := get!_of hc0
  have hc0' : 0 < cm := by rw [hci0] at hmv1; omega
  -- `LedCommit`
  obtain ⟨T', hT', hl1, hl2, hl3, ⟨kc, pc, hkc', hcomc⟩, hack⟩ := hwhy
  obtain ⟨hcL, hcC, hLC⟩ := cur_take_C hP hi (hS1.log i hi) (hC1.curDur' hP hi (hS1.log i hi)) hcd
  have hterm := termAt_C_led hP hl2 hl3 hkc' hcomc
  have hacks : AckIn S₁ σ i T' cm := ackIn_of (hack.mono htok1) (fun m' hm' hge _ => by
    rw [posN_of_idx hk, hci0] at hge; rw [hci0] at hmv1; omega)
  obtain ⟨hlc', e', hae_, het⟩ := ledCommit_true hS1 hP hnode hc0' hcL hLC (by rw [hfr]; exact hl1) hterm hacks
  -- the binding: `LateCommit`, nothing else
  have hb : S₁.bind ev = .ok (some { S₁ with commitIndex := setInt S₁.commitIndex k cm }) := by
    simp +decide only [State.bind, State.reply, State.commitMove, State.lateCommit, he, hkd, hn, hk, hrd,
      hrs, hcmt, hsu, hrsT, hle, hmvD, hlc', bind, Except.bind, pure, Except.pure, ↓reduceIte,
      Bool.not_true, Bool.false_eq_true]
  -- `Replied`: the pending request cleared
  have hr : ∃ D, S₁.replied { S₁ with commitIndex := setInt S₁.commitIndex k cm } ev =
      .ok { S₁ with commitIndex := setInt S₁.commitIndex k cm, done := D,
                    pending := setPending S₁.pending k none } := by
    simp +decide only [State.replied, State.repliedDone, State.repliedPending, appendFact, he, hkd, hn,
      hsr, hrq, hrt', hrp, hrpt, hre, hrc, hpos, HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure,
      Except.pure, ↓reduceIte, Int.natCast_nonneg]
    exact ⟨_, rfl⟩
  obtain ⟨D, hr⟩ := hr
  have hrec : S₁.commitRecOf (nameOf i) ev = .ok { c := cm, t := (T' : Int), follower := false } := by
    have hnle : ¬ ((cm : Int) ≤ S₁.commitIndex[k]!) := by omega
    simp +decide only [State.commitRecOf, State.ledRec, he, hkd, hrd, hcmt, hk, hrs, hsu, hnle, hae_, het,
      HraftCheck.andM, HraftCheck.orM, bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.not_true]
  have htn : S₁.stepTn (nameOf i) go!"rpc.reply" ev = .ok S₁.tn := by
    simp +decide only [State.stepTn, hkd, HraftCheck.andM, bind, Except.bind, pure, Except.pure,
      ↓reduceIte]
  have hj : S₁.stepJunk (nameOf i) go!"rpc.reply" k ev = .ok S₁.junk := by
    simp +decide only [State.stepJunk, State.replaces, he, HraftCheck.andM, bind, Except.bind, pure,
      Except.pure, ↓reduceIte]
  have hno : ∃ notes, S₁.notes (nameOf i) ev = .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, he, hkd, hrs, hsu, hrd, hk,
      hrq, hrt', hrp, hrpt, hsnap, List.length_nil, replaces_false he (by decide), str_beq, ev_ok_bind, ev_pure,
      andM_false, andM_true, ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok,
      notM_ok, Bool.not_false, bne_self_eq_false]
    exact ⟨_, rfl⟩
  obtain ⟨notes, hno⟩ := hno
  -- the replied state alone (the commit not yet set) keeps `Sim` at the cleared flight: its nodes
  have hlt : k < S₁.pending.length := (List.getElem?_eq_some_iff.mp hnode.2.2.2.2.2.2.2.2.2.2.2).1
  obtain ⟨-, hY⟩ := sim_pend hS1 hi hnode (f := none)
    (X := { S₁ with done := D, pending := setPending S₁.pending k none })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (setAt_get_self S₁.pending k _ hlt) (fun k' h => setAt_get_ne _ _ _ _ h) rfl rfl rfl rfl rfl rfl rfl
    (fun m h => by cases h)
  -- `Track`'s commit
  have hs1 : subSeq (S₁.log[k]!) 1 cm = .ok (logOf (σ.C.take cm)) := by
    rw [hlog, subSeq_logOf hc0' hcL, hLC]
  obtain ⟨L0, hch0, hpre0⟩ := hS1.chain
  have hcp := cep_ok hS1 hC1 hP hi hnode hcd
  have hviol1 : violated S₁ = [] := violated_nil hS1
  obtain ⟨old, ht, hold1, hold0, hold2⟩ := track_commit (s := S₁)
    (ns := { S₁ with commitIndex := setInt S₁.commitIndex k cm, done := D,
                     pending := setPending S₁.pending k none })
    (newC := logOf (σ.C.take cm)) he (by decide) hrec hk (show ((cm : Nat) : Int) > 0 by omega) hs1
    (by rw [hch0]; exact comparable_of_prefix (X := logOf σ.C) (hpre0.map _) ((List.take_prefix _ _).map _))
    (fun X _ => smsBad_off he (by decide) X)
    (fun j' hj' hr' hlt' => lc_ok hS1 hC1 hP (CommitW.of_commits hP hcomc) hkc' (Int.le_refl _) j' hj' hr' hlt')
    rfl rfl (by show (do isPrefix (← subSeq _ 1 _) (S₁.log[k]!)) = _; rw [hlog]; exact hcp.2) hcp.1
    (Int.lt_irrefl _) (fun h => by cases h) hsnap hsnap hbase (Int.lt_irrefl _)
  have hst := step_eq he (by decide) hb hn hr ht htn hk hj hno
  refine ⟨_, _, hst, ?_⟩
  have key : ∀ X : State, X.transfer = S₁.transfer → X.cfg = S₁.cfg → X.chain = chainNext S₁ (logOf (σ.C.take cm)) →
      X.termLen = S₁.termLen.with (T' : Int) (imax old (logOf (σ.C.take cm)).length) →
      X.srvLen = setInt S₁.srvLen k (imax (S₁.srvLen[k]!) (logOf (σ.C.take cm)).length) →
      X.leaders = S₁.leaders → X.votes = S₁.votes → X.ledLog = S₁.ledLog → X.viol = S₁.viol → X.tn = S₁.tn →
      X.currentTerm = S₁.currentTerm → X.msgs = S₁.msgs → X.commitIndex = setInt S₁.commitIndex k cm →
      X.confirmed = S₁.confirmed → (∀ x ∈ σ.srvs, ∃ k, SimNode X k x (upd V i { V i with flight := none } x)) →
      violated X = [] ∧ Sim cfg X σ (upd V i { V i with flight := none }) := by
    intro X htrX hcfg hch htl hsl hl hv hll hvi htn' hctX hm hci hcf hnodes
    have hpost := commit_post (X := X) (V' := upd V i { V i with flight := none })
      (hown := hS1.own.keep hcfg htrX htn' (upd_xt V i _ rfl rfl))
      (hVf := fun j m h => by
        by_cases hj : j = i
        · subst hj; rw [upd_eq] at h; cases h
        · rw [upd_neq _ _ _ _ hj] at h; exact h)
      (hfind := hold2) (hctk := by show ((_ : Nat) : Int) ≤ _; exact_mod_cast hT') hS1 hC1 hP hi hnode hc0' hcd hold1 hold0
      ⟨T', kc, pc, Int.le_refl _, hkc', CommitW.of_commits hP hcomc⟩ hcfg hch htl hsl hl hv hll hvi htn' hctX
      (by rw [hm]; exact fun m hm => Or.inl hm) (by rw [hm]; exact fun m hm => hm)
      (fun j => updFlight_dur V i none j) hnodes
      ⟨cm, by rw [hci]; exact setInt_get?_self hc0, Or.inl (Nat.le_refl _)⟩
      (fun k' hk' => by rw [hci]; exact setInt_get?_ne _ _ hk') (by rw [hcf])
    exact ⟨violated_keep hviol1 hl hv hvi, hpost.1⟩
  exact (key _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx => hY.nodes x hx))

end HraftSim
end EtcdGrove
end Perennial
