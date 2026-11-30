/-
Lean-first (no Rocq counterpart).

# #68 H2: the refinement's laws, bundled (helper se, 2026-11-30)

`simLaws`: the bundle `SimLaws` (`Proto/Defs.lean`) the report protocol takes, from the laws proved in
`Sim/` (each field names its theorem). Defs tier (pure). No hypothesis left (helper sf).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Mono

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open HraftSim HraftCheck
open github_com.hashicorp.raft.proto

/-- **The refinement's laws hold** (helper sf, 2026-11-30: with the tokens' stability, `Sim/Mono.lean`'s
`tok_stable_holds`). -/
theorem simLaws : SimLaws where
  tokStable := tok_stable_holds
  sync := sim_sync
  madeH := sim_madeH
  gc := sim_gc
  boot := sim_boot
  stableSetAdopt := sim_stableSetAdopt
  stableSetSame := sim_stableSetSame
  stableSetElect := sim_stableSetElect
  stableSetVoteCand := sim_stableSetVoteCand
  stableSetVoteTerm := sim_stableSetVoteTerm
  logStoreLeader := sim_logStoreLeader
  logStoreFollower := sim_logStoreFollower
  logDelete := sim_logDelete
  roleLeader := sim_roleLeader
  roleOther := sim_roleOther
  noStep := sim_noStep
  returnVote := sim_returnVote
  returnAppend := sim_returnAppend
  returnFree := sim_returnFree
  sendVote := sim_sendVote
  sendPrevote := sim_sendPrevote
  sendTimeoutNow := sim_sendTimeoutNow
  recvAppend := sim_recvAppend
  replyTimeoutNow := sim_replyTimeoutNow
  replyVote := sim_replyVote
  sendAppend := sim_sendAppend
  replyAppendOk := sim_replyAppendOk
  fsmApply := sim_fsmApply
  replyVoteMoved := sim_replyVoteMoved
  replyAppendFail := sim_replyAppendFail
  replyPrevote := sim_replyPrevote


/-! ## Acceptance of the committing reports, from the commit tokens (helper sf, 2026-11-30)

`Tok.cidx n c` (node `n`'s commit index at least `c`) discharges the laws' `c ≤ S.commitIndex[k]!`;
`Tok.recd T c` (`sendAppend`'s `RecOk`, or the term over) is what a send mints and the next send of the
same commit takes. -/

/-- The commit token at the node's position. -/
theorem cidx_of_tok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) {k : Nat} (hk : S.cfg.server[k]? = some (nameOf i)) {c : Nat}
    (ht : TokOk S (.cidx (nameOf i) c)) : (c : Int) ≤ S.commitIndex[k]! := by
  obtain ⟨k', hk', -, -, hpos⟩ := hS.node hi
  have hkk : k' = k := by
    have := (idx_of hS.nodup hk'.1).symm.trans (idx_of hS.nodup hk)
    exact Except.ok.inj this
  subst hkk
  have : S.commitIndex[posN S (nameOf i)]! ≥ c := ht
  rw [hpos] at this; exact this

/-- `RecOk` as the recorded commit of `RecI`. -/
theorem RecOk.recI {S : State} {T c : Nat} (h : RecOk S T c) : RecI S T c := by
  rcases h with h | ⟨h1, p, hp, h2, h3⟩
  · left; omega
  · right; exact ⟨by omega, p, hp, h2, h3⟩

/-- **rpc.reply, a vote, the commit not moved** (`sim_replyVote.law`): the node's commit token
(`Tok.cidx`), and for a grant its vote (`Tok.vote`); the grant's token minted. -/
theorem accOk_replyVote (h : sim_replyVote.law) (cfg : Config) (i c : SID) (v : NodeV) (T li lt rt cm : Nat)
    (g : Bool) (hg : g = false → v.ann = none ∧ rt ≤ v.dur.term) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      (.ready (nameOf i) :: .cidx (nameOf i) cm :: .vote (nameOf i) T (nameOf c) :: [])
      (if g then [.fact (grantFactOf i c T)] else [])
      (fun σ => g = true → ∃ L b, σ.votes i T = some (c, L, b)) := by
  intro S σ V hS hP hi hV htok hA
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨S', hT, hS', hg'⟩ := h cfg S σ V i c T li lt rt cm k g hS hP hi (htok (.ready (nameOf i)) (by simp)) hk.1
    (cidx_of_tok hS hi hk.1 (htok (.cidx (nameOf i) cm) (by simp))) (fun e => ⟨htok (.vote (nameOf i) T (nameOf c)) (by simp), hA e⟩) hg
  refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
  intro t ht
  cases g
  · simp at ht
  · simp only [if_true, List.mem_singleton] at ht; subst ht; exact hg' rfl

/-- **rpc.reply, an append's failure, the commit not moved** (`sim_replyAppendFail.law`). -/
theorem accOk_replyAppendFail (h : sim_replyAppendFail.law) (cfg : Config) (i src : SID) (v : NodeV)
    (T prev pt : Nat) (ents : RLog) (lci rt cm : Nat) (hrt : rt ≤ v.cur.term) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf rt false) cm)) { v with flight := none }
      [.ready (nameOf i), .cidx (nameOf i) cm] [] (fun _ => True) := by
  intro S σ V hS hP hi hV htok _
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i src T prev pt ents lci rt cm k hS hP hi (htok (.ready (nameOf i)) (by simp)) hk.1 hrt
    (cidx_of_tok hS hi hk.1 (htok (.cidx (nameOf i) cm) (by simp)))
  exact ⟨S', hT, hS', by simp⟩

/-- **rpc.reply, a pre-vote, the commit not moved** (`sim_replyPrevote.law`): the pre-grant's token is
minted given the request's (`PvTok`), which the caller holds when the request is a fact. -/
theorem accOk_replyPrevote (h : sim_replyPrevote.law) (cfg : Config) (i c : SID) (v : NodeV)
    (T li lt rt cm : Nat) (g : Bool)
    (hg : g = true → c ≠ i ∧ v.cur.term ≤ T ∧ upToDate li lt v.cur.log) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      [.ready (nameOf i), .cidx (nameOf i) cm] [] (fun σ => c ∈ σ.srvs) := by
  intro S σ V hS hP hi hV htok hc
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨S', hT, hS', -⟩ := h cfg S σ V i c T li lt rt cm k g hS hP hi (htok (.ready (nameOf i)) (by simp)) hc hk.1
    (cidx_of_tok hS hi hk.1 (htok (.cidx (nameOf i) cm) (by simp))) hg
  exact ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', by simp⟩

/-- **rpc.send, an append or heartbeat, its commit recorded** (`sim_sendAppend.law`): the node's
leadership (`Tok.leader`) and the commit's record (`Tok.recd`, minted by the previous send of it, or the
term over); the send's own `Tok.recd` minted. (A leader commit not yet recorded, `LedOk`, is the law's
third case: its acceptance takes the ack tokens of a quorum, not stated here.) -/
theorem accOk_sendAppend (h : sim_sendAppend.law) (cfg : Config) (i j : SID) (v : NodeV) (kind : Str)
    (T prev pt : Nat) (ents : RLog) (lci : Nat) (hji : j ≠ i)
    (hk : kind = go!"append" ∨ kind = go!"heartbeat") :
    AccOk cfg i v (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) v
      [.ready (nameOf i), .leader (nameOf i) T, .recd T lci] [.recd T lci]
      (fun σ => j ∈ σ.srvs ∧ σ.leader T = some i ∧ AEok σ T prev pt ents lci ∧ lci ≤ (σ.srv i).dur.1) := by
  intro S σ V hS hP hi hV htok hA
  subst hV
  obtain ⟨hj, hl, hae, hcd⟩ := hA
  have hrec : S.over T = true ∨ RecI S T lci := htok (.recd T lci) (by simp)
  have hwhy : S.over T = true ∨ RecOk S T lci ∨ ∃ T', T' ≤ T ∧ LedOk S σ i T' lci := by
    rcases hrec with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (RecI.recOk h1))
  obtain ⟨S', hT, hS', hpost⟩ := h cfg S σ V i j kind T prev pt ents lci hS hP hi (htok (.ready (nameOf i)) (by simp)) hj hji hk
    (htok (.leader (nameOf i) T) (by simp)) hl hae hcd hwhy
  refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  rcases hpost with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (RecOk.recI h1)

/-! ## Acceptance of the reports whose commit may move (helper sg, 2026-11-30)

A reported commit `c` is acceptable for one of three reasons (R4's `cidxProv`, `cidxWhy`): the node's
commit index is already at it (`seen`: its `Tok.cidx`), it is a follower commit of the request in flight
(`follower`: pure facts of the flight), or it is a leader commit of a term `T` (`leader T Q`: the node's
`Tok.leader`, and the ack tokens of a quorum `Q`, each with the index it acknowledged). The case is a
parameter of the acceptance lemmas; each mints the node's `Tok.cidx` (the law's conclusion). -/

/-- Why a reported commit is acceptable (the acceptance lemmas' case parameter). -/
inductive CommitWhy where
  | seen
  | follower
  | leader (T : Nat) (Q : List (SID × Nat))

/-- The tokens a leader commit's case takes: the leadership of `T`, the quorum's acks. -/
def ledToks (i : SID) (T : Nat) (Q : List (SID × Nat)) : List Tok :=
  .leader (nameOf i) T :: Q.map (fun jm => .fact (ackFactOf jm.1 i T jm.2))

/-- The protocol premise of a leader commit's case (R4's leader `cidxProv`: raft's leader of `T`, the
commit past the election-time log, recorded; the quorum distinct servers other than the leader, each
acknowledging at least `c`, with the leader a majority). -/
def LedA (i : SID) (T c : Nat) (Q : List (SID × Nat)) (σ : PState) : Prop :=
  σ.leader T = some i ∧ σ.len0 T < c ∧ (∃ k p, c ≤ k ∧ σ.commits T k p) ∧ (Q.map Prod.fst).Nodup ∧
    (∀ jm ∈ Q, jm.1 ∈ σ.srvs ∧ jm.1 ≠ i ∧ c ≤ jm.2) ∧ σ.srvs.length < 2 * (Q.length + 1)

/-- The tokens of a case. -/
def CommitWhy.toks (i : SID) (c : Nat) : CommitWhy → List Tok
  | .seen => [.cidx (nameOf i) c]
  | .follower => []
  | .leader T Q => ledToks i T Q

/-- The protocol premise of a case. -/
def CommitWhy.A (i : SID) (c : Nat) : CommitWhy → PState → Prop
  | .leader T Q => LedA i T c Q
  | _ => fun _ => True

/-- `LedOk` from the leader case's tokens and premise. -/
theorem ledOk_of {S : State} {σ : PState} {i : SID} {T c : Nat} {Q : List (SID × Nat)}
    (ht : ∀ t ∈ ledToks i T Q, TokOk S t) (hA : LedA i T c Q σ) : LedOk S σ i T c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA
  refine ⟨ht _ List.mem_cons_self, h1, h2, h3, Q.map Prod.fst, h4, ?_, by rw [List.length_map]; exact h6⟩
  intro j hj
  obtain ⟨jm, hjm, rfl⟩ := List.mem_map.mp hj
  obtain ⟨a, b, c'⟩ := h5 jm hjm
  exact ⟨a, b, jm.2, c', ht _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨jm, hjm, rfl⟩))⟩

/-- `LedA` survives the history's growth. -/
theorem LedA.growsH {σ σ' : PState} {i : SID} {T c : Nat} {Q : List (SID × Nat)} (h : LedA i T c Q σ)
    (hg : GrowsH σ σ') : LedA i T c Q σ' := by
  obtain ⟨hs, _, hl, hll, _, _, _, hcm, _⟩ := hg
  obtain ⟨h1, h2, ⟨k, p, hk, hc⟩, h4, h5, h6⟩ := h
  refine ⟨hl _ _ h1, ?_, ⟨k, p, hk, hcm _ _ _ hc⟩, h4, fun jm hjm => ?_, by rw [hs]; exact h6⟩
  · rw [(hll T).2 (Or.inl (by rw [h1]; simp))]; exact h2
  · obtain ⟨a, b, c'⟩ := h5 jm hjm; exact ⟨by rw [hs]; exact a, b, c'⟩

theorem CommitWhy.A_growsH {σ σ' : PState} {i : SID} {c : Nat} (w : CommitWhy) (h : w.A i c σ)
    (hg : GrowsH σ σ') : w.A i c σ' := by
  cases w with
  | seen => trivial
  | follower => trivial
  | leader T Q => exact LedA.growsH h hg

/-- The three cases, in the checker's state: the commit seen, the follower case, or `LedOk`. -/
theorem CommitWhy.why {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) {k : Nat} (hk : S.cfg.server[k]? = some (nameOf i)) {c : Nat} (w : CommitWhy)
    (ht : ∀ t ∈ w.toks i c, TokOk S t) (hA : w.A i c σ) :
    (c : Int) ≤ S.commitIndex[k]! ∨ w = .follower ∨ ∃ T Q, w = .leader T Q ∧ LedOk S σ i T c := by
  cases w with
  | seen => exact Or.inl (cidx_of_tok hS hi hk (ht _ (by simp [CommitWhy.toks])))
  | follower => exact Or.inr (Or.inl rfl)
  | leader T Q => exact Or.inr (Or.inr ⟨T, Q, rfl, ledOk_of ht hA⟩)

/-- The protocol premise of an append's success reply (`sim_replyAppendOk.law`'s premises on `σ`). -/
def ReplyOkA (i src : SID) (v : NodeV) (prev pt : Nat) (ents : RLog) (lci c : Nat) (w : CommitWhy)
    (σ : PState) : Prop :=
  i ∈ σ.srvs ∧ σ.leader v.dur.term = some src ∧ σ.acked i v.dur.term (prev + ents.length) ∧
    AEok σ v.dur.term prev pt ents lci ∧ agree v.dur.log (σ.llog v.dur.term) (prev + ents.length) ∧
    c ≤ (σ.srv i).dur.1 ∧ w.A i c σ

/-- **rpc.reply, an append's success** (`sim_replyAppendOk.law`): the node's readiness, the request's
sender's leadership (`Tok.leader`, carried by the request's annotation), and the commit's case; the ack's
token and the node's `Tok.cidx` minted. The follower case's `c ≤ lci`, `c ≤ prev + |ents|` (R4's follower
`cidxProv`), the leader case's `lci < c` (sd's finding 2) and `T ≤` the node's term are the caller's. -/
theorem accOk_replyAppendOk (h : sim_replyAppendOk.law) (cfg : Config) (i src : SID) (v : NodeV)
    (prev pt : Nat) (ents : RLog) (lci c : Nat) (w : CommitWhy) (hann : v.ann = none)
    (hfl : v.flight = some (aeFact src i v.dur.term prev pt ents lci))
    (hwF : w = .follower → c ≤ lci ∧ c ≤ prev + ents.length)
    (hwL : ∀ T Q, w = .leader T Q → lci < c ∧ T ≤ v.dur.term) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf v.dur.term prev pt ents lci)
        (aeRespOf v.dur.term true) c)) { v with flight := none }
      (.ready (nameOf i) :: .leader (nameOf src) v.dur.term :: w.toks i c)
      [.fact (ackFactOf i src v.dur.term (prev + ents.length)), .cidx (nameOf i) c]
      (ReplyOkA i src v prev pt ents lci c w) := by
  intro S σ V hS hP hi hV htok hA
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨-, hl, hack, hae, hag, hcd, hwA⟩ := hA
  have hwhy : (c : Int) ≤ S.commitIndex[k]! ∨ (c ≤ lci ∧ c ≤ prev + ents.length) ∨
      (lci < c ∧ ∃ T', T' ≤ (V i).dur.term ∧ LedOk S σ i T' c) := by
    rcases CommitWhy.why hS hi hk.1 w (fun t ht => htok t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      hwA with h1 | h1 | ⟨T, Q, rfl, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hwF h1))
    · obtain ⟨a, b⟩ := hwL T Q rfl
      exact Or.inr (Or.inr ⟨a, T, b, h1⟩)
  obtain ⟨S', hT, hS', ht1, ht2⟩ := h cfg S σ V i src prev pt ents lci c k hS hP hi
    (htok _ List.mem_cons_self) hann hk.1 hfl (htok _ (List.mem_cons_of_mem _ List.mem_cons_self))
    hl hack hae hag hcd hwhy
  refine ⟨S', hT, hS', ?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ht1
  · exact ht2

theorem aStable_replyOk (i src : SID) (v : NodeV) (prev pt : Nat) (ents : RLog) (lci c : Nat) (w : CommitWhy) :
    AStableT i v (ReplyOkA i src v prev pt ents lci c w) := by
  intro σ σ' h hg _ _
  obtain ⟨hi, hl, hack, hae, hag, hcd, hwA⟩ := h
  have hg' := hg
  obtain ⟨hs, _, hlg, hll, _, _, hackg, _, _, _, hdur, _⟩ := hg
  exact ⟨by rw [hs]; exact hi, hlg _ _ hl, hackg _ _ _ hack, AEok_growsH hg' hae,
    agree_prefix_right hag (hll _).1, Nat.le_trans hcd (hdur i hi), w.A_growsH hwA hg'⟩

/-- The protocol premise of an apply (`sim_fsmApply.law`'s premises on `σ`; the follower case's flight
facts, for the flight `src prev pt ents lci`). -/
def ApplyA (i : SID) (v : NodeV) (c : Nat) (w : CommitWhy) (src : SID) (prev pt : Nat) (ents : RLog)
    (lci : Nat) (σ : PState) : Prop :=
  i ∈ σ.srvs ∧ c ≤ (σ.srv i).dur.1 ∧ w.A i c σ ∧
    (w = .follower → σ.leader v.cur.term = some src ∧ σ.acked i v.cur.term (prev + ents.length) ∧
      AEok σ v.cur.term prev pt ents lci ∧ agree v.cur.log (σ.llog v.cur.term) (prev + ents.length))

/-- **fsm.apply** (`sim_fsmApply.law`): the entry `idx` is the next command (raft's `isFSM.Apply`), within
the commit `c` read, for one of the three cases; the node's `Tok.cidx` minted. The follower case (the
flight `src prev pt ents lci`) also needs the binding's `LedCommit` false at the node (`hLC`, sd's
finding 3: the fixed-configuration invariant, `notes/hraft-antithesis-h2-refinement.md` §8, helper sg). -/
theorem accOk_fsmApply (h : sim_fsmApply.law) (cfg : Config) (i : SID) (v : NodeV) (idx c : Nat) (e : PEntry)
    (w : CommitWhy) (src : SID) (prev pt : Nat) (ents : RLog) (lci : Nat)
    (hap : v.applied < idx) (hic : idx ≤ c) (hent : ent v.cur.log idx = some e) (hcmd : e.kind = kCommand)
    (hnc : ∀ q, v.applied < q → q < idx → ∀ e', ent v.cur.log q = some e' → e'.kind ≠ kCommand)
    (hwF : w = .follower → v.flight = some (aeFact src i v.cur.term prev pt ents lci) ∧ c ≤ lci ∧
      c ≤ prev + ents.length)
    (hLC : w = .follower → ∀ (S : State) (σ : PState) (V : SID → NodeV) (k : Nat), Sim cfg S σ V → PInv σ →
      V i = v → S.cfg.server[k]? = some (nameOf i) → S.ledCommit k c = .ok false)
    (hwL : ∀ T Q, w = .leader T Q → T ≤ v.cur.term) :
    AccOk cfg i v (atNode (nameOf i) (evApply idx e c)) { v with applied := idx }
      (.ready (nameOf i) :: w.toks i c) [.cidx (nameOf i) c] (ApplyA i v c w src prev pt ents lci) := by
  intro S σ V hS hP hi hV htok hA
  obtain ⟨k, hk⟩ := hS.nodes i hi
  have hLC' := fun hw => hLC hw S σ V k hS hP hV hk.1
  subst hV
  obtain ⟨-, hcd, hwA, hfA⟩ := hA
  have hwhy : (c : Int) ≤ S.commitIndex[k]! ∨ (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' c) ∨
      (S.ledCommit k c = .ok false ∧ ∃ src prev pt ents lci,
        (V i).flight = some (aeFact src i (V i).cur.term prev pt ents lci) ∧ c ≤ lci ∧ c ≤ prev + ents.length ∧
        σ.leader (V i).cur.term = some src ∧ σ.acked i (V i).cur.term (prev + ents.length) ∧
        AEok σ (V i).cur.term prev pt ents lci ∧
        agree (V i).cur.log (σ.llog (V i).cur.term) (prev + ents.length)) := by
    rcases CommitWhy.why hS hi hk.1 w (fun t ht => htok t (List.mem_cons_of_mem _ ht)) hwA with
      h1 | h1 | ⟨T, Q, rfl, h1⟩
    · exact Or.inl h1
    · obtain ⟨f1, f2, f3⟩ := hwF h1
      obtain ⟨g1, g2, g3, g4⟩ := hfA h1
      exact Or.inr (Or.inr ⟨hLC' h1, src, prev, pt, ents, lci, f1, f2, f3, g1, g2, g3, g4⟩)
    · exact Or.inr (Or.inl ⟨T, hwL T Q rfl, h1⟩)
  obtain ⟨S', hT, hS', ht⟩ := h cfg S σ V i idx c k e hS hP hi (htok _ List.mem_cons_self) hk.1 hap hic hent
    hcmd hnc hcd hwhy
  refine ⟨S', hT, hS', ?_⟩
  intro t ht'
  rw [List.mem_singleton] at ht'
  subst ht'
  exact ht

theorem aStable_apply (i : SID) (v : NodeV) (c : Nat) (w : CommitWhy) (src : SID) (prev pt : Nat) (ents : RLog)
    (lci : Nat) : AStableT i v (ApplyA i v c w src prev pt ents lci) := by
  intro σ σ' h hg _ _
  obtain ⟨hi, hcd, hwA, hfA⟩ := h
  have hg' := hg
  obtain ⟨hs, _, hlg, hll, _, _, hackg, _, _, _, hdur, _⟩ := hg
  refine ⟨by rw [hs]; exact hi, Nat.le_trans hcd (hdur i hi), w.A_growsH hwA hg', fun hw => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hfA hw
  exact ⟨hlg _ _ g1, hackg _ _ _ g2, AEok_growsH hg' g3, agree_prefix_right g4 (hll _).1⟩

/-- The protocol premise of a vote or pre-vote reply with a leader commit (`sim_replyVoteMoved.law`'s,
and the unmoved laws', premises on `σ`). -/
def ReplyLedA (i c : SID) (T : Nat) (g : Bool) (kind : Str) (cm T' : Nat) (Q : List (SID × Nat))
    (σ : PState) : Prop :=
  i ∈ σ.srvs ∧ c ∈ σ.srvs ∧ cm ≤ (σ.srv i).dur.1 ∧ LedA i T' cm Q σ ∧
    (g = true → kind = go!"vote" → ∃ L b, σ.votes i T = some (c, L, b))

theorem aStable_replyLed (i c : SID) (v : NodeV) (T : Nat) (g : Bool) (kind : Str) (cm T' : Nat)
    (Q : List (SID × Nat)) : AStableT i v (ReplyLedA i c T g kind cm T' Q) := by
  intro σ σ' h hg _ _
  obtain ⟨hi, hc, hcd, hL, hv⟩ := h
  have hg' := hg
  obtain ⟨hs, _, _, _, _, hvg, _, _, _, _, hdur, _⟩ := hg
  refine ⟨by rw [hs]; exact hi, by rw [hs]; exact hc, Nat.le_trans hcd (hdur i hi), hL.growsH hg', fun h1 h2 => ?_⟩
  obtain ⟨L, b, hvb⟩ := hv h1 h2
  exact ⟨L, b, hvg _ _ _ hvb⟩

/-- The checker's step of a reply is not a boot. -/
theorem reply_not_boot (kind src : Str) (req : Req) (resp : Resp) (cm : Nat) (n : Str) :
    (atNode n (evReply kind src req resp cm)).e ≠ go!"boot" := by
  show go!"rpc.reply" ≠ go!"boot"; decide

/-- **rpc.reply, a vote, with a leader commit** (`sim_replyVoteMoved.law` when the commit moves,
`sim_replyVote.law` when the node's commit index is already at it: the proof splits): the node's own vote
token for a grant, the leader case's tokens; the grant's token (granted) and the node's `Tok.cidx`
minted. -/
theorem accOk_replyVoteLed (hm : sim_replyVoteMoved.law) (hu : sim_replyVote.law) (cfg : Config) (i c : SID)
    (v : NodeV) (T li lt rt cm T' : Nat) (Q : List (SID × Nat)) (g : Bool)
    (hg : g = false → v.ann = none ∧ rt ≤ v.dur.term) (hT' : T' ≤ v.cur.term) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      (.ready (nameOf i) :: .vote (nameOf i) T (nameOf c) :: ledToks i T' Q)
      ((if g then [.fact (grantFactOf i c T)] else []) ++ [.cidx (nameOf i) cm])
      (ReplyLedA i c T g go!"vote" cm T' Q) := by
  intro S σ V hS hP hi hV htok hA
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨-, hc, hcd, hL, hv⟩ := hA
  have hrd := htok _ List.mem_cons_self
  have hvt : TokOk S (.vote (nameOf i) T (nameOf c)) := htok _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hled : LedOk S σ i T' cm :=
    ledOk_of (fun t ht => htok t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) hL
  by_cases hmv : S.commitIndex[k]! < (cm : Int)
  · obtain ⟨S', hT, hS', hg1, -, hci⟩ := hm cfg S σ V i c go!"vote" T li lt rt cm k g hS hP hi hrd hc hk.1
      (Or.inl rfl) (fun e _ => ⟨hvt, hv e rfl⟩) (fun _ h => absurd h (by decide))
      (fun e _ => by obtain ⟨a, b⟩ := hg e; rw [NodeV.cur_none a]; exact b) hmv hcd ⟨T', hT', hled⟩
    refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · cases g
      · simp at ht
      · simp only [if_true, List.mem_singleton] at ht; subst ht; exact hg1 rfl rfl
    · rw [List.mem_singleton] at ht; subst ht; exact hci
  · have hle : (cm : Int) ≤ S.commitIndex[k]! := by omega
    obtain ⟨S', hT, hS', hg'⟩ := hu cfg S σ V i c T li lt rt cm k g hS hP hi hrd hk.1 hle
      (fun e => ⟨hvt, hv e rfl⟩) hg
    refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · cases g
      · simp at ht
      · simp only [if_true, List.mem_singleton] at ht; subst ht; exact hg' rfl
    · rw [List.mem_singleton] at ht; subst ht
      have hc0 : TokOk S (.cidx (nameOf i) cm) := by
        show S.commitIndex[posN S (nameOf i)]! ≥ cm
        rw [posN_of_idx (idx_node hS hk.1)]; exact hle
      exact tok_stable_holds cfg S σ V _ S' _ hS hP (reply_not_boot _ _ _ _ _ _) hT hc0

/-- **rpc.reply, a pre-vote, with a leader commit** (`sim_replyVoteMoved.law` when the commit moves,
`sim_replyPrevote.law` otherwise): the node's `Tok.cidx` minted. -/
theorem accOk_replyPrevoteLed (hm : sim_replyVoteMoved.law) (hu : sim_replyPrevote.law) (cfg : Config)
    (i c : SID) (v : NodeV) (T li lt rt cm T' : Nat) (Q : List (SID × Nat)) (g : Bool)
    (hg : g = true → c ≠ i ∧ v.cur.term ≤ T ∧ upToDate li lt v.cur.log) (hT' : T' ≤ v.cur.term) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      (.ready (nameOf i) :: ledToks i T' Q) [.cidx (nameOf i) cm] (ReplyLedA i c T g go!"prevote" cm T' Q) := by
  intro S σ V hS hP hi hV htok hA
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨-, hc, hcd, hL, -⟩ := hA
  have hrd := htok _ List.mem_cons_self
  have hled : LedOk S σ i T' cm := ledOk_of (fun t ht => htok t (List.mem_cons_of_mem _ ht)) hL
  by_cases hmv : S.commitIndex[k]! < (cm : Int)
  · obtain ⟨S', hT, hS', -, -, hci⟩ := hm cfg S σ V i c go!"prevote" T li lt rt cm k g hS hP hi hrd hc hk.1
      (Or.inr rfl) (fun _ h => absurd h (by decide)) (fun e _ => hg e) (fun _ h => absurd h (by decide)) hmv hcd
      ⟨T', hT', hled⟩
    refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
    intro t ht; rw [List.mem_singleton] at ht; subst ht; exact hci
  · have hle : (cm : Int) ≤ S.commitIndex[k]! := by omega
    obtain ⟨S', hT, hS', -⟩ := hu cfg S σ V i c T li lt rt cm k g hS hP hi hrd hc hk.1 hle hg
    refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
    intro t ht; rw [List.mem_singleton] at ht; subst ht
    have hc0 : TokOk S (.cidx (nameOf i) cm) := by
      show S.commitIndex[posN S (nameOf i)]! ≥ cm
      rw [posN_of_idx (idx_node hS hk.1)]; exact hle
    exact tok_stable_holds cfg S σ V _ S' _ hS hP (reply_not_boot _ _ _ _ _ _) hT hc0

/-! ## The TimeoutNow reports, with the view's TimeoutNow state (helper sg, 2026-11-30)

`NodeV.xfer`/`tnIn` (`Sim.own`): the tracer knows the binding's `transfer` and `tn` membership of its node,
which only its own reports change. -/

/-- **stable.set CurrentTerm, an election** (`sim_stableSetElect.law`): pre-vote off, or the node's
`transfer` (`v.xfer`, its TimeoutNow), or the pre-grant tokens of a quorum `Q`; the election's vote request
token minted. -/
theorem accOk_stableSetElect (h : sim_stableSetElect.law) (cfg : Config) (i : SID) (v : NodeV) (Q : List SID)
    (hann : v.ann = none) (hrole : v.role = candidate) (hQ : Q.Nodup) (hQi : ∀ j ∈ Q, j ≠ i) :
    AccOk cfg i v (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (v.dur.term + 1)))
      { v with ann := some (.term (v.dur.term + 1)), xfer := false }
      (.ready (nameOf i) :: Q.map (fun j => .fact (preGrantFactOf j i (v.dur.term + 1))))
      [.fact (voteFactOf i (v.dur.term + 1) v.dur.log.length (github_com.hashicorp.raft.proto.lastTerm v.dur.log))]
      (fun σ => cfg.preVote = false ∨ v.xfer = true ∨
        ((∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * (Q.length + 1))) := by
  intro S σ V hS hP hi hV htok hA
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  have hmay : cfg.preVote = false ∨ (V i).xfer = true ∨
      ∃ Q : List SID, Q.Nodup ∧ (∀ j ∈ Q, j ∈ σ.srvs ∧ j ≠ i ∧
          TokOk S (.fact (preGrantFactOf j i ((V i).dur.term + 1)))) ∧
        σ.srvs.length < 2 * (Q.length + 1) := by
    rcases hA with h1 | h1 | ⟨h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨Q, hQ, fun j hj => ⟨h2 j hj, hQi j hj,
        htok _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, hj, rfl⟩))⟩, h3⟩)
  obtain ⟨S', hT, hS', ht⟩ := h cfg S σ V i k hS hP hi (htok _ List.mem_cons_self) hann hrole hk.1 hmay
  refine ⟨S', hT, hS', ?_⟩
  intro t ht'
  rw [List.mem_singleton] at ht'
  subst ht'
  exact ht

theorem aStable_elect (i : SID) (v : NodeV) (cfg : Config) (Q : List SID) :
    AStableT i v (fun σ => cfg.preVote = false ∨ v.xfer = true ∨
      ((∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * (Q.length + 1))) := by
  intro σ σ' h hg _ _
  obtain ⟨hs, _⟩ := hg
  rcases h with h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨fun j hj => by rw [hs]; exact h1 j hj, by rw [hs]; exact h2⟩)

/-- **rpc.recv, a TimeoutNow** (`sim_noStep.law`): the request's token (the TimeoutNow fact); the node's
view records its membership in `tn`. -/
theorem accOk_recvTimeoutNow (h : sim_noStep.law) (cfg : Config) (i j : SID) (v : NodeV) :
    AccOk cfg i v (atNode (nameOf i) (evRecv go!"timeoutnow" (nameOf j) {})) { v with tnIn := true }
      [.fact { type := go!"timeoutnow", src := nameOf j, dst := nameOf i }] [] (fun _ => True) := by
  intro S σ V hS hP hi hV htok _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i (evRecv go!"timeoutnow" (nameOf j) {}) hS hP hi
    (Or.inr ⟨rfl, rfl, htok _ List.mem_cons_self⟩) (by simp only [evRecv]; decide) rfl
    (by simp only [evRecv]; decide)
  rw [if_pos (show (evRecv go!"timeoutnow" (nameOf j) {}).e = go!"rpc.recv" from rfl)] at hS'
  exact ⟨S', hT, hS', by simp⟩

/-- **rpc.reply, a TimeoutNow** (`sim_replyTimeoutNow.law`): a node in `tn` (`v.tnIn`) replies as a
candidate; the reply's `TimeoutNow` step sets its `transfer`, and it leaves `tn`. -/
theorem accOk_replyTimeoutNow (h : sim_replyTimeoutNow.law) (cfg : Config) (i : SID) (v : NodeV) (src : Str)
    (hc : v.tnIn = true → v.role = candidate) :
    AccOk cfg i v (atNode (nameOf i) (evReplyTN src)) { v with xfer := v.xfer || v.tnIn, tnIn := false }
      [.ready (nameOf i)] [] (fun _ => True) := by
  intro S σ V hS hP hi hV htok _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i src hS hP hi (htok _ List.mem_cons_self) hc
  exact ⟨S', hT, hS', by simp⟩

/-! ## The copy count, its pure part (helper sg, 2026-11-30; design note §4, item 4)

An append request's copies in flight are exclusive **tickets** `(j, m, id)` of a ghost map `Cm` in the
collector's invariant (one per reported `rpc.send` of `m` to `j`, handed to the receiver with the request,
returned at its `rpc.reply`). `CopyOk S Cm`: the tickets of `m` to `j` are at most `Count(done[j], m)` with
`m` a fact, or `j` has left `m`'s term. A ticket held gives `sim_recvAppend.law`'s premise (`copy_hcp`), so the
receive's acceptance (`accOkC_recvAppend`) takes the ticket instead of `accOk_recvAppend`'s `hcp`. What the
Iris part still needs: the invariant's `Cm` with `CopyOk` (beside `Sim`), deposits carrying a ticket (the
receive's shown, the reply's surrendered) and the send's answer minting one, and the step law `cp_step.law`
(stated below, not proved) at every take. -/

/-- The number of tickets of `m` to `j`. -/
def cpN (Cm : GMap (SID × Fact × Nat) Unit) (j : SID) (m : Fact) : Nat :=
  (Cm.domList.filter (fun x => decide (x.1 = j ∧ x.2.1 = m))).length

/-- **The copy count's invariant**: every ticket of `m` to `j` is a counted copy of a fact, or `j` has left
`m`'s term. -/
def CopyOk (S : State) (Cm : GMap (SID × Fact × Nat) Unit) : Prop :=
  ∀ j m, 0 < cpN Cm j m →
    (((cpN Cm j m : Nat) : Int) ≤ count (S.done[posN S (nameOf j)]!) m ∧ m ∈ S.msgs) ∨
      S.currentTerm[posN S (nameOf j)]! > m.term

theorem cpN_pos {Cm : GMap (SID × Fact × Nat) Unit} {j : SID} {m : Fact} {id : Nat}
    (h : Cm.lookup (j, m, id) = some ()) : 0 < cpN Cm j m := by
  unfold cpN
  apply List.length_pos_of_mem (a := (j, m, id))
  rw [List.mem_filter]
  refine ⟨(GMap.mem_dom_list Cm _).mpr (by show (Cm.lookup _).isSome; rw [h]; rfl), by simp⟩

/-- **A ticket gives the receive's premise** (`sim_recvAppend.law`'s): the request is a fact with a copy
counted, or of a term the node has left. -/
theorem copy_hcp {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {Cm : GMap (SID × Fact × Nat) Unit} (hC : CopyOk S Cm) {j src : SID} (hj : j ∈ σ.srvs)
    {T prev pt : Nat} {ents : RLog} {lci id : Nat}
    (h : Cm.lookup (j, aeFact src j T prev pt ents lci, id) = some ()) :
    (T : Int) < (V j).cur.term ∨ (aeFact src j T prev pt ents lci ∈ S.msgs ∧
      0 < count (S.done[posN S (nameOf j)]!) (aeFact src j T prev pt ents lci)) := by
  have hp := cpN_pos h
  rcases hC j _ hp with ⟨h1, h2⟩ | h1
  · right; exact ⟨h2, by omega⟩
  · left
    obtain ⟨k, hk⟩ := hS.nodes j hj
    rw [posN_of_idx (idx_node hS hk.1), get!_of hk.2.2.1] at h1
    have : (aeFact src j T prev pt ents lci).term = (T : Int) := rfl
    rw [this] at h1
    exact h1

/-- **rpc.recv, an append request, with its ticket** (`sim_recvAppend.law`): the acceptance in every checker
state where the copy count holds and the reporter holds a ticket of the request (`C`), which the invariant
and the deposit give at the take. -/
theorem accOkC_recvAppend (h : sim_recvAppend.law) (cfg : Config) (i src : SID) (v : NodeV)
    (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    ∀ (S : State) (σ : PState) (V : SID → NodeV), Sim cfg S σ V → PInv σ → i ∈ σ.srvs → V i = v →
      (∃ (Cm : GMap (SID × Fact × Nat) Unit) (id : Nat), CopyOk S Cm ∧
        Cm.lookup (i, aeFact src i T prev pt ents lci, id) = some ()) →
      ∃ S', Takes S (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))) S' ∧
        Sim cfg S' σ (upd V i { v with flight := some (aeFact src i T prev pt ents lci) }) := by
  intro S σ V hS hP hi hV ⟨Cm, id, hC, hl⟩
  subst hV
  exact h cfg S σ V i src T prev pt ents lci hS hP hi (copy_hcp hS hC hi hl)

/-- `ev` sends the append request `m` to `j` (a reported `rpc.send` of an append or heartbeat, B 583-588's
`done` bump). -/
def SendsAE (ev : Event) (j : SID) (m : Fact) : Prop :=
  ev.e = go!"rpc.send" ∧ (ev.kind = go!"append" ∨ ev.kind = go!"heartbeat") ∧ ev.peer = nameOf j ∧
    appendFact ev.node ev.peer ev.req = .ok m

/-- `ev` is node `j`'s reply to the append request `m` (B 583-584's `done` decrement). -/
def RepliesAE (ev : Event) (j : SID) (m : Fact) : Prop :=
  ev.e = go!"rpc.reply" ∧ ev.kind = go!"append" ∧ ev.node = nameOf j ∧ appendFact ev.src ev.node ev.req = .ok m

open Classical in
/-- **The copy count's step law** (not proved; design note §4's `cp_step`): a take (no boot, no snapshot)
keeps `CopyOk` for tickets that only grow by the send's one and shrink by the reply's one. What it rests on:
`done` is written only by `Replied` (the send's bump, the reply's decrement) and `GC` (which drops a counted
copy only of a term its node has left, `gc_keeps_counted`), and terms only rise (`StepMono`). -/
abbrev cp_step.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (ev : Event) (S' : State)
    (Cm Cm' : GMap (SID × Fact × Nat) Unit),
    Sim cfg S σ V → PInv σ → ev.e ≠ go!"boot" → ev.kind ≠ go!"snapshot" → Takes S ev S' → CopyOk S Cm →
    (∀ j m, cpN Cm' j m + (if RepliesAE ev j m then 1 else 0) ≤
      cpN Cm j m + (if SendsAE ev j m then 1 else 0)) →
    (∀ j m, RepliesAE ev j m → 0 < cpN Cm j m) →
    CopyOk S' Cm'

end HraftAnt
end EtcdGrove
end Perennial
