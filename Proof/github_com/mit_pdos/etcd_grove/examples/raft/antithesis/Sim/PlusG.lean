/-
Lean-first (no Rocq counterpart).

# Parity B2: raft's facts with the nodes' disk votes (`plusG`, #33 parity B2, Sim round 28)

`GlobalOkV` (`StmtsB2.lean`) exempts each node's vote as its view's disk holds it (`diskVote`): the
binding records a `Ready`'s vote at its `ready`, raft certifies it only at the `Ready`'s enter. The
steps' proofs are over `GlobalOk`: `plusG V G` is `G` with each node's disk vote added and the raft
votes that disagree with one dropped (so that one vote per term stays a law, `plusG_laws`). Under
`VotesCur` (a node's recorded votes at its term are its vote) and the views' disks being the binding's
(`DiskIs`), `GlobalOkV` at `G` gives `GlobalOk` at `plusG V G` (`globalOk_plus`), and back, for views
with the same disk votes (`globalOkV_of_plus`). So a step proved over `SimPreG`/`SimStepG` (`GlobalOk`)
at `plusG V G` is one over `SimPreD`/`SimStepD` at `G` (`simPreG_plus`, `simStepD_of_G`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.StmtsB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.GC

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3 AntCheck

section plusG
variable [GooseExts] {R : RunCfg}

/-- A raft vote of node `j` at its disk's term, for another than its disk's (nonzero) vote. -/
def clashes (V : Fin R.N → NodeView) (x : w64 × w64 × w64) : Bool :=
  (List.finRange R.N).any (fun j => decide (x.1 = nodeId j ∧ x.2.1 = (V j).dur.term ∧
    (V j).dur.vote ≠ W64 0 ∧ x.2.2 ≠ (V j).dur.vote))

/-- The nodes' (nonzero) disk votes, as raft's votes. -/
def diskTriples (V : Fin R.N → NodeView) : List (w64 × w64 × w64) :=
  ((List.finRange R.N).filter (fun j => decide ((V j).dur.vote ≠ W64 0))).map
    (fun j => (nodeId j, (V j).dur.term, (V j).dur.vote))

/-- **Raft's facts with the nodes' disk votes**: the disk votes added, the votes that clash with one
dropped. -/
def plusG (V : Fin R.N → NodeView) (G : RaftFacts) : RaftFacts :=
  { G with votes := G.votes.filter (fun x => !clashes V x) ++ diskTriples V }

theorem mem_diskTriples {V : Fin R.N → NodeView} {x : w64 × w64 × w64} :
    x ∈ diskTriples V ↔ ∃ j : Fin R.N, (V j).dur.vote ≠ W64 0 ∧
      x = (nodeId j, (V j).dur.term, (V j).dur.vote) := by
  unfold diskTriples
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem clashes_false {V : Fin R.N → NodeView} {x : w64 × w64 × w64} :
    clashes V x = false ↔ ∀ j : Fin R.N, x.1 = nodeId j → x.2.1 = (V j).dur.term →
      (V j).dur.vote ≠ W64 0 → x.2.2 = (V j).dur.vote := by
  unfold clashes
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  constructor
  · intro h j h1 h2 h3
    refine Classical.byContradiction fun h4 => ?_
    exact h ⟨j, List.mem_finRange j, decide_eq_true ⟨h1, h2, h3, h4⟩⟩
  · rintro h ⟨j, -, hj⟩
    obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true hj
    exact h4 (h j h1 h2 h3)

theorem plusG_votes {V : Fin R.N → NodeView} {G : RaftFacts} {x : w64 × w64 × w64} :
    x ∈ (plusG V G).votes ↔ (x ∈ G.votes ∧ clashes V x = false) ∨ x ∈ diskTriples V := by
  show x ∈ G.votes.filter (fun x => !clashes V x) ++ diskTriples V ↔ _
  rw [List.mem_append, List.mem_filter, Bool.not_eq_true']

/-- One vote per term stays a law. -/
theorem plusG_laws {V : Fin R.N → NodeView} {G : RaftFacts} (hl : RaftLaws G) : RaftLaws (plusG V G) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hl
  refine ⟨l1, fun a ha b hb h1 h2 => ?_, l3, l4, l5, l6, l7⟩
  rcases plusG_votes.mp ha with ⟨ha, hca⟩ | ha <;> rcases plusG_votes.mp hb with ⟨hb, hcb⟩ | hb
  · exact l2 a ha b hb h1 h2
  · obtain ⟨j, hj, rfl⟩ := mem_diskTriples.mp hb
    exact clashes_false.mp hca j h1 h2 hj
  · obtain ⟨j, hj, rfl⟩ := mem_diskTriples.mp ha
    exact (clashes_false.mp hcb j h1.symm h2.symm hj).symm
  · obtain ⟨j, hj, rfl⟩ := mem_diskTriples.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_diskTriples.mp hb
    obtain rfl : j = k := nodeId_inj h1
    rfl

theorem diskVoteOf_iff {V : Fin R.N → NodeView} {v : VoteRec} :
    diskVoteOf V v = true ↔ ∃ j : Fin R.N, v = diskVote V j := by
  unfold diskVoteOf
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, -, hj⟩; exact ⟨j, of_decide_eq_true hj⟩
  · rintro ⟨j, hj⟩; exact ⟨j, List.mem_finRange j, decide_eq_true hj⟩

theorem certPart_votes {V : Fin R.N → NodeView} {S : State} {v : VoteRec} :
    v ∈ (certPart V S).votes ↔ v ∈ S.votes ∧ diskVoteOf V v = false := by
  show v ∈ S.votes.filter (fun v => !diskVoteOf V v) ↔ _
  rw [List.mem_filter, Bool.not_eq_true']

/-- **`GlobalOk` at `plusG`** from `GlobalOkV`: a disk vote recorded is added; a raft vote certifying a
recorded vote clashes with no disk vote (at its voter's term the recorded vote is its vote, `VotesCur`,
which is its disk's, `DiskIs`). -/
theorem globalOk_plus {S : State} {V : Fin R.N → NodeView} {net : List Msg} {G : RaftFacts}
    (hgo : GlobalOkV R S V net G)
    (hd : ∀ j : Fin R.N, S.currentTerm[j.val]! = uint.Z (V j).dur.term ∧ S.vote j.val = nameOf (V j).dur.vote)
    (hvc : VotesCur R.N S) : GlobalOk R S net (plusG V G) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgo
  refine ⟨g1, fun v hv => ?_, g3, g4, g5, g6, g7, g8⟩
  cases hdv : diskVoteOf V v
  · obtain ⟨a, t, c, hx, h1, h2, h3⟩ := g2 v (certPart_votes.mpr ⟨hv, hdv⟩)
    refine ⟨a, t, c, plusG_votes.mpr (.inl ⟨hx, clashes_false.mpr fun j e1 e2 _ => ?_⟩), h1, h2, h3⟩
    simp only at e1 e2
    subst e1 e2
    obtain ⟨c1, c2⟩ := hvc j v hv h1
    have ht : v.term = S.currentTerm[j.val]! := by rw [h2, (hd j).1]
    have := (c2 ht).2
    rw [h3, (hd j).2] at this
    exact nameOf_inj this
  · obtain ⟨j, rfl⟩ := diskVoteOf_iff.mp hdv
    by_cases h0 : (V j).dur.vote = W64 0
    · exfalso
      have ht : (diskVote V j).term = S.currentTerm[j.val]! := (hd j).1.symm
      have := ((hvc j _ hv rfl).2 ht).1
      rw [(hd j).2, h0] at this
      exact this (by unfold nameOf; simp)
    · exact ⟨nodeId j, (V j).dur.term, (V j).dur.vote,
        plusG_votes.mpr (.inr (mem_diskTriples.mpr ⟨j, h0, rfl⟩)), rfl, rfl, rfl⟩

/-- **`GlobalOkV` from `GlobalOk` at `plusG`**, for views with the same disk votes. -/
theorem globalOkV_of_plus {S : State} {V V' : Fin R.N → NodeView} {net : List Msg} {G : RaftFacts}
    (hgo : GlobalOk R S net (plusG V G)) (hV : ∀ j, diskVote V' j = diskVote V j) :
    GlobalOkV R S V' net G := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgo
  refine ⟨g1, fun v hv => ?_, g3, g4, g5, g6, g7, g8⟩
  obtain ⟨hv, hdv⟩ := certPart_votes.mp hv
  obtain ⟨a, t, c, hx, h1, h2, h3⟩ := g2 v hv
  rcases plusG_votes.mp hx with ⟨hx, -⟩ | hx
  · exact ⟨a, t, c, hx, h1, h2, h3⟩
  · exfalso
    obtain ⟨j, -, e⟩ := mem_diskTriples.mp hx
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have : v = diskVote V' j := by
      rw [hV j]; cases v; simp only at h1 h2 h3; rw [h1, h2, h3]; rfl
    rw [diskVoteOf_iff.mpr ⟨j, this⟩] at hdv
    cases hdv

/-- **`GlobalOkV` from `GlobalOk` at `plusG`**, for views `V'` exempting every recorded disk vote of
`V`. -/
theorem globalOkV_of_plusW {S : State} {V V' : Fin R.N → NodeView} {net : List Msg} {G : RaftFacts}
    (hgo : GlobalOk R S net (plusG V G))
    (hV : ∀ j, diskVote V j ∈ S.votes → diskVoteOf V' (diskVote V j) = true) :
    GlobalOkV R S V' net G := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgo
  refine ⟨g1, fun v hv => ?_, g3, g4, g5, g6, g7, g8⟩
  obtain ⟨hv, hdv⟩ := certPart_votes.mp hv
  obtain ⟨a, t, c, hx, h1, h2, h3⟩ := g2 v hv
  rcases plusG_votes.mp hx with ⟨hx, -⟩ | hx
  · exact ⟨a, t, c, hx, h1, h2, h3⟩
  · exfalso
    obtain ⟨j, -, e⟩ := mem_diskTriples.mp hx
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have : v = diskVote V j := by
      cases v; simp only at h1 h2 h3; rw [h1, h2, h3]; rfl
    subst this
    rw [hV j hv] at hdv
    cases hdv

/-- `GlobalOkV` reads the views only through their disk votes. -/
theorem globalOkV_congr {S : State} {V V' : Fin R.N → NodeView} {net : List Msg} {G : RaftFacts}
    (h : GlobalOkV R S V net G) (hV : ∀ j, diskVote V' j = diskVote V j) : GlobalOkV R S V' net G := by
  have e : certPart V' S = certPart V S := by unfold certPart diskVoteOf; simp only [hV]
  unfold GlobalOkV; rw [e]; exact h

/-- The disk facts `globalOk_plus` reads, from the relation. -/
theorem AntSimD.diskVotes {dec : CCDec} {S : State} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} (hs : AntSimD R dec S V net xnet) (j : Fin R.N) :
    S.currentTerm[j.val]! = uint.Z (V j).dur.term ∧ S.vote j.val = nameOf (V j).dur.vote :=
  ⟨(hs.2.2.2.2 j).1.1, (hs.2.2.2.2 j).1.2.1⟩

theorem AntSimD.votesCur {dec : CCDec} {S : State} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} (hs : AntSimD R dec S V net xnet) : VotesCur R.N S :=
  hs.2.1.2.2.2.2.2.2.2

/-- **`SimPreG` at `plusG`** from `SimPreD`. -/
theorem simPreG_plus {dec : CCDec} {S : State} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} {evs : List Event} {G : RaftFacts}
    (h : SimPreD R dec S V net xnet evs G) : SimPreG R dec S V net xnet evs (plusG V G) :=
  ⟨h.1, h.2.1, plusG_laws h.2.2.1, globalOk_plus h.2.2.2 h.2.1.diskVotes h.2.1.votesCur⟩

/-- **`SimStepD`** from `SimStepG` at `plusG`, for views with the same disk votes. -/
theorem simStepD_of_G {dec : CCDec} {evs : List Event} {G : RaftFacts} {ev : Event}
    {V V' : Fin R.N → NodeView} {net' : List Msg} {xnet' : List XMsg}
    (h : SimStepG R dec evs (plusG V G) ev V' net' xnet') (hV : ∀ j, diskVote V' j = diskVote V j) :
    SimStepD R dec evs G ev V' net' xnet' := by
  obtain ⟨S', h1, h2, h3⟩ := h
  exact ⟨S', h1, h2, globalOkV_of_plus h3 hV⟩

/-- **A step proved over `GlobalOk`** is one over `GlobalOkV`: at `plusG V G`, for a step that keeps
the views' disk votes. -/
theorem simStepD_adapt {dec : CCDec} {S : State} {V V' : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} {evs : List Event} {G : RaftFacts} {ev : Event} {net' : List Msg}
    {xnet' : List XMsg} (hpre : SimPreD R dec S V net xnet evs G) (hV : ∀ j, diskVote V' j = diskVote V j)
    (k : SimPreG R dec S V net xnet evs (plusG V G) → SimStepG R dec evs (plusG V G) ev V' net' xnet') :
    SimStepD R dec evs G ev V' net' xnet' :=
  simStepD_of_G (k (simPreG_plus hpre)) hV

/-- The reportless form: `GlobalOk` at `plusG` and its laws. -/
theorem globalOkV_plus {dec : CCDec} {S : State} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} {G : RaftFacts} (hs : AntSimD R dec S V net xnet) (hl : RaftLaws G)
    (hgo : GlobalOkV R S V net G) : RaftLaws (plusG V G) ∧ GlobalOk R S net (plusG V G) :=
  ⟨plusG_laws hl, globalOk_plus hgo hs.diskVotes hs.votesCur⟩

/-- A raft vote that clashes with no disk vote is kept. -/
theorem plusG_mem {V : Fin R.N → NodeView} {G : RaftFacts} {x : w64 × w64 × w64} (hx : x ∈ G.votes)
    (hc : clashes V x = false) : x ∈ (plusG V G).votes :=
  plusG_votes.mpr (.inl ⟨hx, hc⟩)

/-- A node's disk vote is a vote of `plusG`. -/
theorem plusG_disk {V : Fin R.N → NodeView} {G : RaftFacts} (j : Fin R.N) (h : (V j).dur.vote ≠ W64 0) :
    (nodeId j, (V j).dur.term, (V j).dur.vote) ∈ (plusG V G).votes :=
  plusG_votes.mpr (.inr (mem_diskTriples.mpr ⟨j, h, rfl⟩))

/-- A node's vote at its disk's term, its disk's vote, clashes with no disk vote. -/
theorem clashes_disk {V : Fin R.N → NodeView} {j : Fin R.N} {t c : w64} (ht : t = (V j).dur.term)
    (hc : c = (V j).dur.vote) : clashes V (nodeId j, t, c) = false :=
  clashes_false.mpr fun k e1 e2 _ => by
    obtain rfl : j = k := nodeId_inj e1
    exact hc

theorem readyFacts_plus {V : Fin R.N → NodeView} {G : RaftFacts} {id : w64} {r : RState}
    (h : ReadyFacts G id r) (hc : r.p.vote ≠ W64 0 → clashes V (id, r.p.term, r.p.vote) = false) :
    ReadyFacts (plusG V G) id r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hv => plusG_mem (h.2.2.2.2.2 hv) (hc hv)⟩

theorem msgFacts_plus {V : Fin R.N → NodeView} {G : RaftFacts} {q : Msg} (h : MsgFacts G q)
    (hc : (q.ty = .voteResp ∧ q.reject = false) → clashes V (q.src, q.term, q.dst) = false) :
    MsgFacts (plusG V G) q :=
  ⟨h.1, fun hq => plusG_mem (h.2 hq) (hc hq)⟩

/-- A view replaced by one with the same disk vote keeps the disk votes. -/
theorem diskVote_setV {V : Fin R.N → NodeView} {n : Fin R.N} {w : NodeView} (ht : w.dur.term = (V n).dur.term)
    (hv : w.dur.vote = (V n).dur.vote) (j : Fin R.N) : diskVote (setV V n w) j = diskVote V j := by
  unfold diskVote setV
  by_cases h : j = n
  · subst h; simp [ht, hv]
  · simp [h]

/-- `GlobalOkV` is kept by larger facts (the votes grown, the rest the same: the enter of a write). -/
theorem globalOkV_mono {S : State} {V : Fin R.N → NodeView} {net : List Msg} {G G' : RaftFacts}
    (hgo : GlobalOkV R S V net G) (hv : ∀ x ∈ G.votes, x ∈ G'.votes) (hL : G'.leaders = G.leaders)
    (hLg : G'.logs = G.logs) (hC : G'.camps = G.camps) (hP : G'.committed = G.committed)
    (hCs : G'.commits = G.commits) : GlobalOkV R S V net G' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgo
  unfold GlobalOkV GlobalOk BootFacts
  rw [hL, hLg, hC, hP, hCs]
  exact ⟨g1, fun v h => by obtain ⟨a, t, c, h0, h1⟩ := g2 v h; exact ⟨a, t, c, hv _ h0, h1⟩, g3, g4, g5, g6, g7, g8⟩

end plusG

/-- **`antSim_enterD_in`**: raft's facts grown by its certified votes keep `SimPreD`. -/
theorem antSim_enterD_in [GooseExts] : antSim_enterD_in.stmt := by
  intro _ _ R dec S V net xnet evs G G' hpre hv hL hLg hC hP hCs hl'
  exact ⟨hpre.1, hpre.2.1, hl', globalOkV_mono hpre.2.2.2 hv hL hLg hC hP hCs⟩

end AntSim
end EtcdGrove
end Perennial
