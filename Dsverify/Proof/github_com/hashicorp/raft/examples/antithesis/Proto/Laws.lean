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
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Copy

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open HraftSim HraftCheck
open github_com.hashicorp.raft.proto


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

/-- (helper fo) **A node's commit token gives its record at the node's term** (`Sim`'s `cidxRec`: a node's commit
index is recorded at a term within its term, here the view's). -/
theorem reci_of_cidx {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) {c : Nat} (ht : TokOk S (.cidx (nameOf i) c)) :
    TokOk S (.reci ((V i).cur.term : Int) c) := by
  obtain ⟨k, hk, -, -, hpos⟩ := hS.node hi
  have h1 : S.commitIndex[posN S (nameOf i)]! ≥ c := ht
  rw [hpos] at h1
  have ht' : S.currentTerm[k]! = ((V i).cur.term : Int) := by
    rw [List.getElem!_eq_getElem?_getD, hk.2.2.1]; rfl
  have h2 := hS.com.cidxRec k
  rw [ht'] at h2
  exact h2.mono_c h1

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
  intro S σ V hS hP hR hi hV htok hA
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
  intro S σ V hS hP hR hi hV htok _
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
  intro S σ V hS hP hR hi hV htok hc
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
  intro S σ V hS hP hR hi hV htok hA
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
      [.fact (ackFactOf i src v.dur.term (prev + ents.length)), .cidx (nameOf i) c, .reci v.dur.term c]
      (ReplyOkA i src v prev pt ents lci c w) := by
  intro S σ V hS hP hR hi hV htok hA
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
  rcases ht with rfl | rfl | rfl
  · exact ht1
  · exact ht2
  · -- (helper fo) the follower's record at its term: the view's, nothing announced
    have h3 := reci_of_cidx hS' hi ht2
    rw [HraftSim.upd_self] at h3
    have hc : ({ V i with flight := none } : NodeV).cur.term = (V i).dur.term := by
      unfold NodeV.cur; rw [show ({ V i with flight := none } : NodeV).ann = none from hann]; rfl
    rw [hc] at h3
    exact h3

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
the commit `c` read, for one of the three cases; the node's `Tok.cidx` minted. (Helper fx: the follower
case no longer needs the binding's `LedCommit` false, sd's finding 3: `AccOk`'s `RunInv`.) -/
theorem accOk_fsmApply (h : sim_fsmApply.law) (cfg : Config) (i : SID) (v : NodeV) (idx c : Nat) (e : PEntry)
    (w : CommitWhy) (src : SID) (prev pt : Nat) (ents : RLog) (lci : Nat)
    (hap : v.applied < idx) (hic : idx ≤ c) (hent : ent v.cur.log idx = some e) (hcmd : e.kind = kCommand)
    (hnc : ∀ q, v.applied < q → q < idx → ∀ e', ent v.cur.log q = some e' → e'.kind ≠ kCommand)
    (hwF : w = .follower → v.flight = some (aeFact src i v.cur.term prev pt ents lci) ∧ c ≤ lci ∧
      c ≤ prev + ents.length)
    (hwL : ∀ T Q, w = .leader T Q → T ≤ v.cur.term) :
    AccOk cfg i v (atNode (nameOf i) (evApply idx e c)) { v with applied := idx }
      (.ready (nameOf i) :: w.toks i c) [.cidx (nameOf i) c] (ApplyA i v c w src prev pt ents lci) := by
  intro S σ V hS hP hR hi hV htok hA
  obtain ⟨k, hk⟩ := hS.nodes i hi
  subst hV
  obtain ⟨-, hcd, hwA, hfA⟩ := hA
  have hwhy : (c : Int) ≤ S.commitIndex[k]! ∨ (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' c) ∨
      (∃ src prev pt ents lci,
        (V i).flight = some (aeFact src i (V i).cur.term prev pt ents lci) ∧ c ≤ lci ∧ c ≤ prev + ents.length ∧
        σ.leader (V i).cur.term = some src ∧ σ.acked i (V i).cur.term (prev + ents.length) ∧
        AEok σ (V i).cur.term prev pt ents lci ∧
        agree (V i).cur.log (σ.llog (V i).cur.term) (prev + ents.length)) := by
    rcases CommitWhy.why hS hi hk.1 w (fun t ht => htok t (List.mem_cons_of_mem _ ht)) hwA with
      h1 | h1 | ⟨T, Q, rfl, h1⟩
    · exact Or.inl h1
    · obtain ⟨f1, f2, f3⟩ := hwF h1
      obtain ⟨g1, g2, g3, g4⟩ := hfA h1
      exact Or.inr (Or.inr ⟨src, prev, pt, ents, lci, f1, f2, f3, g1, g2, g3, g4⟩)
    · exact Or.inr (Or.inl ⟨T, hwL T Q rfl, h1⟩)
  obtain ⟨S', hT, hS', ht⟩ := h cfg S σ V i idx c k e hS hP hR hi (htok _ List.mem_cons_self) hk.1 hap hic hent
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
  intro S σ V hS hP hR hi hV htok hA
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
      exact tok_stable_holds cfg S σ V _ S' _ hS hP (Or.inl (reply_not_boot _ _ _ _ _ _)) hT hc0

/-- **rpc.reply, a pre-vote, with a leader commit** (`sim_replyVoteMoved.law` when the commit moves,
`sim_replyPrevote.law` otherwise): the node's `Tok.cidx` minted. -/
theorem accOk_replyPrevoteLed (hm : sim_replyVoteMoved.law) (hu : sim_replyPrevote.law) (cfg : Config)
    (i c : SID) (v : NodeV) (T li lt rt cm T' : Nat) (Q : List (SID × Nat)) (g : Bool)
    (hg : g = true → c ≠ i ∧ v.cur.term ≤ T ∧ upToDate li lt v.cur.log) (hT' : T' ≤ v.cur.term) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      (.ready (nameOf i) :: ledToks i T' Q) [.cidx (nameOf i) cm] (ReplyLedA i c T g go!"prevote" cm T' Q) := by
  intro S σ V hS hP hR hi hV htok hA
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
    exact tok_stable_holds cfg S σ V _ S' _ hS hP (Or.inl (reply_not_boot _ _ _ _ _ _)) hT hc0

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
  intro S σ V hS hP hR hi hV htok hA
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
  intro S σ V hS hP hR hi hV htok _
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
  intro S σ V hS hP hR hi hV htok _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i src hS hP hi (htok _ List.mem_cons_self) hc
  exact ⟨S', hT, hS', by simp⟩

/-! ## The copy count (helper sg, 2026-11-30: the interface; helper cp, 2026-11-30: the step law)

The tickets, `CopyOk`, `SendsAE`/`RepliesAE` and `cp_step.law` are stated in `Proto/Defs.lean`. A ticket held gives `sim_recvAppend.law`'s premise (`copy_hcp`), so the receive's
acceptance (`accOkC_recvAppend`) takes the ticket instead of `accOk_recvAppend`'s `hcp`. The step law
`cp_step.law` is proved (`cp_step_holds`): `GC` keeps `CopyOk` (`gc_copyOk`), and so does a step that
adds the send's ticket and spends the reply's (`step_copyOk`). -/

/-- A name's position, when it is a server's. -/
theorem pos_spec {S : State} {n : Str} (h : 0 ≤ S.pos n) :
    ∃ k : Nat, S.pos n = k ∧ ∃ hk : k < S.cfg.server.length, S.cfg.server[k] = n := by
  unfold State.pos at h ⊢
  cases hk : S.cfg.server.idxOf? n with
  | none => rw [hk] at h; simp at h
  | some k =>
    obtain ⟨hlt, hkn, -⟩ := List.idxOf?_eq_some_iff.mp hk
    exact ⟨k, rfl, hlt, hkn⟩

theorem pos_inj {S : State} {a b : Str} (ha : 0 ≤ S.pos a) (h : S.pos a = S.pos b) : a = b := by
  obtain ⟨k, hk, hlt, hka⟩ := pos_spec ha
  obtain ⟨k', hk', hlt', hkb⟩ := pos_spec (h ▸ ha)
  have : k = k' := by omega
  subst this
  exact hka.symm.trans hkb

theorem idx_of_pos {S : State} {n : Str} (h : 0 ≤ S.pos n) : S.idx n = .ok (posN S n) := by
  unfold State.idx posN
  simp only
  rw [if_neg (by omega)]
  rfl

theorem pos_congr {S S' : State} (h : S'.cfg = S.cfg) (n : Str) : S'.pos n = S.pos n := by
  unfold State.pos; rw [h]

theorem posN_congr {S S' : State} (h : S'.cfg = S.cfg) (n : Str) : posN S' n = posN S n := by
  unfold posN; rw [pos_congr h]

/-- **A ticket gives the receive's premise** (`sim_recvAppend.law`'s): the request is a fact with a copy
counted, or of a term the node has left. -/
theorem copy_hcp {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {Cm : GMap (SID × Fact × Nat) Unit} (hC : CopyOk S Cm) {j src : SID} (hj : j ∈ σ.srvs)
    {T prev pt : Nat} {ents : RLog} {lci id : Nat}
    (h : Cm.lookup (j, aeFact src j T prev pt ents lci, id) = some ()) :
    (T : Int) < (V j).cur.term ∨ (aeFact src j T prev pt ents lci ∈ S.msgs ∧
      0 < count (S.done[posN S (nameOf j)]!) (aeFact src j T prev pt ents lci)) := by
  have hp := cpN_pos h
  obtain ⟨k, hk⟩ := hS.nodes j hj
  have hidx := idx_node hS hk.1
  have hpk : posN S (nameOf j) = k := posN_of_idx hidx
  have hpos : 0 ≤ S.pos (nameOf j) := by
    unfold State.idx at hidx; simp only at hidx; split at hidx
    · cases hidx
    · omega
  rcases hC.2.2 j _ with h1 | h1 | ⟨h1, h2⟩
  · omega
  · left
    rw [hpk, get!_of hk.2.2.1] at h1
    have : (aeFact src j T prev pt ents lci).term = (T : Int) := rfl
    rw [this] at h1
    exact h1
  · right; exact ⟨(h2 hp).1, by omega⟩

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

/-- **rpc.recv, an append request, with its ticket**, as a deposit's acceptance (`AccOkC`): the receive
deposits the ticket `(i, m, id)` of its request and gets it back (its `CpIO` is
`(some (i, m, id), true, none)`, `cpOk_recv`), to spend at its reply. -/
theorem accOkC_recvAppendDep (h : sim_recvAppend.law) (cfg : Config) (i src : SID) (v : NodeV)
    (T prev pt : Nat) (ents : RLog) (lci id : Nat) :
    AccOkC cfg i v (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci)))
      { v with flight := some (aeFact src i T prev pt ents lci) } [] [] (fun _ => True)
      (some (i, aeFact src i T prev pt ents lci, id)) := by
  intro S σ V Cm hS hP _ hi hV _ _ hC hin
  obtain ⟨S', hT, hS'⟩ :=
    accOkC_recvAppend h cfg i src v T prev pt ents lci S σ V hS hP hi hV ⟨Cm, id, hC, hin _ rfl⟩
  exact ⟨S', hT, hS', by simp⟩

/-- The receive's tickets fit it: no send, no reply. -/
theorem cpOk_recv (n src : Str) (T prev pt : Nat) (ents : RLog) (lci : Nat) (x : CpT) :
    CpOk (atNode n (evRecv go!"append" src (aeReqOf T prev pt ents lci))) (some x, true, none) := by
  refine ⟨by show go!"append" ≠ go!"snapshot"; decide,
    fun j m => ⟨fun h => absurd h.1 (by show go!"rpc.recv" ≠ go!"rpc.send"; decide), fun h => by cases h⟩,
    fun j m h => absurd h.1 (by show go!"rpc.recv" ≠ go!"rpc.reply"; decide)⟩

/-- The tickets of `j`'s reply to the append request `m` fit it: the request's ticket, spent. -/
theorem cpOk_reply {ev : Event} {j : SID} {m : Fact} (id : Nat) (hr : RepliesAE ev j m) :
    CpOk ev (some (j, m, id), false, none) := by
  refine ⟨by rw [hr.2.1]; decide, fun j' m' => ⟨fun h => absurd (h.1.symm.trans hr.1) (by decide),
    fun h => by cases h⟩, fun j' m' h => ⟨rfl, id, ?_⟩⟩
  have e1 : j' = j := nameOf_inj (h.2.2.1.symm.trans hr.2.2.1)
  subst e1
  have e2 : m' = m := by
    have := h.2.2.2; rw [hr.2.2.2] at this; cases this; rfl
  subst e2; rfl

/-- The tickets of a send of the append request `m` to `j`: one minted. -/
theorem cpOk_send {ev : Event} {j : SID} {m : Fact} (hs : SendsAE ev j m) :
    CpOk ev (none, true, some (j, m)) := by
  refine ⟨by rcases hs.2.1 with h | h <;> (rw [h]; decide), fun j' m' => ⟨fun h => ?_, fun h => ?_⟩,
    fun j' m' h => absurd (h.1.symm.trans hs.1) (by decide)⟩
  · have e1 : j' = j := nameOf_inj (h.2.2.1.symm.trans hs.2.2.1)
    subst e1
    have := h.2.2.2; rw [hs.2.2.2] at this; cases this; rfl
  · cases h; exact hs

/-- An append request's fact, as the binding reads a reported request (`aeReqOf`). -/
theorem appendFact_aeReq (i j : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    appendFact (nameOf i) (nameOf j) (aeReqOf T prev pt ents lci) = .ok (aeFact i j T prev pt ents lci) := by
  have hrt : (aeReqOf T prev pt ents lci).term_ = .ok (T : Int) := Req.term_of _ rfl (by bits)
  have hrp : (aeReqOf T prev pt ents lci).prevLogIndex_ = .ok (prev : Int) := Req.prevLogIndex_of _ rfl (by bits)
  have hrpt : (aeReqOf T prev pt ents lci).prevLogTerm_ = .ok (pt : Int) := Req.prevLogTerm_of _ rfl (by bits)
  have hre : (aeReqOf T prev pt ents lci).entries_ = .ok (logOf ents) := Req.entries_of _ rfl (by bits)
  have hrc : (aeReqOf T prev pt ents lci).commit_ = .ok (lci : Int) := Req.commit_of _ rfl (by bits)
  simp only [appendFact, hrt, hrp, hrpt, hre, hrc, ev_ok_bind, ev_pure]; rfl

/-- The tracer's send of an append request (or heartbeat) from `i` to `j` sends its fact. -/
theorem sendsAE_send (i j : SID) (kind : Str) (hk : kind = go!"append" ∨ kind = go!"heartbeat")
    (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    SendsAE (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) j
      (aeFact i j T prev pt ents lci) :=
  ⟨rfl, hk, rfl, appendFact_aeReq i j T prev pt ents lci⟩

/-- The tracer's reply of `i` to the append request of `src` is `i`'s reply to its fact. -/
theorem repliesAE_reply (i src : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (resp : Resp) (c : Nat) :
    RepliesAE (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci) resp c)) i
      (aeFact src i T prev pt ents lci) :=
  ⟨rfl, rfl, rfl, appendFact_aeReq src i T prev pt ents lci⟩

/-! ### `GC` keeps the copy count -/

theorem gc_copyOk {S S' : State} (hgc : S.gc = .ok S') {Cm : GMap (SID × Fact × Nat) Unit}
    (hC : CopyOk S Cm) : CopyOk S' Cm := by
  cases hg : S.garbage with
  | error e => unfold State.gc at hgc; rw [hg] at hgc; cases hgc
  | ok g =>
    have hgc' := gc_eq hg
    rw [hgc] at hgc'
    cases hgc'
    obtain ⟨hl1, hl2, hC⟩ := hC
    have hgc := gc_eq hg
    refine ⟨by simp [gcState, hl1], hl2, ?_⟩
    intro j m
    by_cases hp : S.pos (nameOf j) < 0
    · exact Or.inl hp
    by_cases hT : S.currentTerm[posN S (nameOf j)]! > m.term
    · exact Or.inr (Or.inl hT)
    rcases hC j m with h | h | ⟨hc, hm⟩
    · exact absurd h hp
    · exact absurd h hT
    right; right
    show (((cpN Cm j m : Nat) : Int) ≤
        count ((S.done.map (fun d => d.filter (fun p => factsHas (factsMinus S.msgs g) p.m)))[posN S (nameOf j)]!) m) ∧
      (0 < cpN Cm j m → m ∈ factsMinus S.msgs g ∧ m.type = go!"append" ∧ m.dst = nameOf j)
    rw [getElem!_map_list S.done (fun d => d.filter (fun p => factsHas (factsMinus S.msgs g) p.m)) _ rfl]
    by_cases hin : m ∈ factsMinus S.msgs g
    · rw [count_filter_keep _ _ _ ?_]
      · exact ⟨hc, fun h => ⟨hin, (hm h).2⟩⟩
      · intro p _ he
        rw [(Fact.equal_iff _ _).mp he]
        exact (factsHas_iff _ _).mpr hin
    · by_cases hz : cpN Cm j m = 0
      · rw [count_filter_drop _ _ _ ?_]
        · rw [hz]; exact ⟨by simp, fun h => absurd h (by omega)⟩
        · intro p _ he
          rw [he]
          cases e : factsHas (factsMinus S.msgs g) m
          · rfl
          · exact absurd ((factsHas_iff _ _).mp e) hin
      · exfalso
        obtain ⟨hm1, hm2, hm3⟩ := hm (by omega)
        have hidx : S.idx m.dst = .ok (posN S (nameOf j)) := by
          rw [hm3]; exact idx_of_pos (by omega)
        have := (gc_keeps_counted hgc hm2 hidx (by omega) hm1 (by omega)).1
        exact hin this

theorem gcStar_copyOk {S S₁ : State} (h : GcStar S S₁) {Cm : GMap (SID × Fact × Nat) Unit}
    (hC : CopyOk S Cm) : CopyOk S₁ Cm := by
  induction h with
  | refl S => exact hC
  | step S S₁ S₂ hgc _ ih => exact ih (gc_copyOk hgc hC)

/-! ### A step keeps the copy count -/

theorem setDone_get (a : List (List DoneItem)) (k : Int) (v : List DoneItem) (j : Nat) (hk : 0 ≤ k)
    (hlen : k.toNat < a.length) : (setDone a k v)[j]! = if j = k.toNat then v else a[j]! := by
  unfold setDone
  obtain ⟨n, rfl⟩ : ∃ n : Nat, k = (n : Int) := ⟨k.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hlen ⊢
  exact getBang_setAt_of a n v j hlen

/-- `bind` of an `rpc.send` is the binding's `Send`. -/
theorem bind_send {s ns : State} {ev : Event} (he : ev.e = go!"rpc.send")
    (h : s.bind ev = .ok (some ns)) : s.send ev.node ev = .ok (some ns) := by
  unfold State.bind at h
  obtain ⟨e, he', h⟩ := ebind_ok h
  have := e_eq he'; subst this
  rw [he] at h
  simp +decide only [beq_self_eq_true, if_true, if_false, Bool.false_eq_true] at h
  obtain ⟨n, hn, h⟩ := ebind_ok h
  have := node_eq hn; subst this
  first
    | exact h
    | (obtain ⟨o, ho, h⟩ := ebind_ok h
       first | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ho) | (cases h; exact ho))

/-- `Replied` keeps `done`'s length (a report but a snapshot's). -/
theorem repliedDone_len {s ns : State} {ev : Event} {D : List (List DoneItem)}
    (hns : ns.done = s.done) (hsn : ev.kind ≠ go!"snapshot") (hD : s.repliedDone ns ev.e ev = .ok D) :
    D.length = s.done.length := by
  by_cases hR : ev.e = go!"rpc.reply" ∧ ev.kind = go!"append"
  · rcases repliedDone_reply hR.1 hR.2 hD with ⟨-, m0, -, rfl⟩ | ⟨-, rfl⟩
    · unfold setDone; exact setAt_len _ _ _
    · rw [hns]
  by_cases hS : ev.e = go!"rpc.send" ∧ (ev.kind = go!"append" ∨ ev.kind = go!"heartbeat")
  · rcases repliedDone_send hS.1 hS.2 hD with ⟨-, m0, -, rfl⟩ | ⟨-, rfl⟩
    · unfold setDone; exact setAt_len _ _ _
    · rw [hns]
  · rw [repliedDone_other hR hS hsn hD, hns]

/-- **What `Replied` does to the counts** of a report but a snapshot's, at a server `j`: the send of `m`
to `j` adds one, `j`'s reply to `m` removes one, nothing else moves. -/
theorem count_step {s ns : State} {ev : Event} {D : List (List DoneItem)}
    (hns : ns.done = s.done) (hlen : s.done.length = s.cfg.server.length)
    (hsn : ev.kind ≠ go!"snapshot") (hD : s.repliedDone ns ev.e ev = .ok D)
    (j : SID) (m : Fact) (hp : 0 ≤ s.pos (nameOf j)) :
    (SendsAE ev j m → count (D[posN s (nameOf j)]!) m = count (s.done[posN s (nameOf j)]!) m + 1) ∧
    (RepliesAE ev j m → count (D[posN s (nameOf j)]!) m = count (s.done[posN s (nameOf j)]!) m - 1) ∧
    (¬ SendsAE ev j m → ¬ RepliesAE ev j m →
      count (D[posN s (nameOf j)]!) m = count (s.done[posN s (nameOf j)]!) m) := by
  have hrs : go!"rpc.reply" ≠ go!"rpc.send" := by decide
  by_cases hR : ev.e = go!"rpc.reply" ∧ ev.kind = go!"append"
  · have hnS : ∀ j m, ¬ SendsAE ev j m := fun _ _ h => hrs (hR.1.symm.trans h.1)
    rcases repliedDone_reply hR.1 hR.2 hD with ⟨hge, m0, hm0, rfl⟩ | ⟨hlt, rfl⟩
    · obtain ⟨k0, hk0, hk0l, -⟩ := pos_spec hge
      have hl : (s.pos ev.node).toNat < s.done.length := by rw [hlen, hk0]; simpa using hk0l
      refine ⟨fun h => absurd h (hnS j m), ?_, ?_⟩
      · intro hr
        obtain ⟨-, -, hnode, hm⟩ := hr
        rw [hm0] at hm; cases hm
        rw [setDone_get _ _ _ _ hge hl, if_pos (by unfold posN; rw [hnode]), count_bump]
        simp [posN, hnode] <;> omega
      · intro _ hnr
        rw [setDone_get _ _ _ _ hge hl]
        split
        · rename_i hjk
          have hjn : ev.node = nameOf j := by
            apply pos_inj hge; unfold posN at hjk; omega
          rw [count_bump]
          have : m ≠ m0 := fun e => hnr ⟨hR.1, hR.2, hjn, e ▸ hm0⟩
          simp [this, posN, hjn]
        · rfl
    · refine ⟨fun h => absurd h (hnS j m), ?_, fun _ _ => by rw [hns]⟩
      intro hr
      exfalso
      rw [hr.2.2.1] at hlt
      omega
  by_cases hS : ev.e = go!"rpc.send" ∧ (ev.kind = go!"append" ∨ ev.kind = go!"heartbeat")
  · have hnR : ∀ j m, ¬ RepliesAE ev j m := fun _ _ h => hrs (h.1.symm.trans hS.1)
    rcases repliedDone_send hS.1 hS.2 hD with ⟨hge, m0, hm0, rfl⟩ | ⟨hlt, rfl⟩
    · obtain ⟨k0, hk0, hk0l, -⟩ := pos_spec hge
      have hl : (s.pos ev.peer).toNat < s.done.length := by rw [hlen, hk0]; simpa using hk0l
      refine ⟨?_, fun h => absurd h (hnR j m), ?_⟩
      · intro hs
        obtain ⟨-, -, hpeer, hm⟩ := hs
        rw [hm0] at hm; cases hm
        rw [setDone_get _ _ _ _ hge hl, if_pos (by unfold posN; rw [hpeer]), count_bump]
        simp [posN, hpeer] <;> omega
      · intro hns' _
        rw [setDone_get _ _ _ _ hge hl]
        split
        · rename_i hjk
          have hjn : ev.peer = nameOf j := by
            apply pos_inj hge; unfold posN at hjk; omega
          rw [count_bump]
          have : m ≠ m0 := fun e => hns' ⟨hS.1, hS.2, hjn, e ▸ hm0⟩
          simp [this, posN, hjn]
        · rfl
    · refine ⟨?_, fun h => absurd h (hnR j m), fun _ _ => by rw [hns]⟩
      intro hs
      exfalso
      rw [hs.2.2.1] at hlt
      omega
  · have hD' := repliedDone_other hR hS hsn hD
    subst hD'
    refine ⟨fun h => absurd ⟨h.1, h.2.1⟩ hS, fun h => absurd ⟨h.1, h.2.1⟩ hR,
      fun _ _ => by rw [hns]⟩

open Classical in
theorem step_copyOk {S₁ S' : State} {ev : Event} {notes : SSet} {Cm Cm' : GMap (SID × Fact × Nat) Unit}
    (hne : ev.e ≠ go!"boot" ∨ ev.node ∉ S₁.ready) (hsn : ev.kind ≠ go!"snapshot")
    (hst : S₁.step ev = .ok (some (S', notes))) (hC : CopyOk S₁ Cm)
    (hcnt : ∀ j m, cpN Cm' j m + (if RepliesAE ev j m then 1 else 0) ≤
      cpN Cm j m + (if SendsAE ev j m then 1 else 0))
    (hrep : ∀ j m, RepliesAE ev j m → 0 < cpN Cm j m) : CopyOk S' Cm' := by
  unfold State.step at hst
  obtain ⟨e0, _, h⟩ := ebind_ok hst
  split at h
  · cases h
  obtain ⟨ob, hb, h⟩ := ebind_ok h
  split at h
  · cases h
  rename_i ns
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨ns1, hr, h⟩ := ebind_ok h
  obtain ⟨ns2, ht, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have hB := bind_mono hne hb
  obtain ⟨t1, t2, t3, -, -, -, -, -, -⟩ := track_eq ht
  have t0 := track_done ht
  unfold State.replied at hr
  obtain ⟨e1, he1, hr⟩ := ebind_ok hr
  obtain ⟨D, hD, hr⟩ := ebind_ok hr
  obtain ⟨P, _, hr⟩ := ebind_ok hr
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  have he1' := e_eq he1
  subst he1'
  -- the successor's fields
  have hcfg : ns2.cfg = S₁.cfg := t1.trans hB.cfg
  have hdone : ns2.done = D := t0
  have hmsg : ∀ x ∈ S₁.msgs, x ∈ ns2.msgs := fun x hx => by rw [t2]; exact hB.msgs x hx
  have hct : ∀ i : Nat, S₁.currentTerm[i]! ≤ ns2.currentTerm[i]! := fun i => by rw [t3]; exact hB.ct i
  have hctl : ns2.currentTerm.length = S₁.currentTerm.length := by rw [t3]; exact hB.ctLen
  suffices H : CopyOk ns2 Cm' from H
  obtain ⟨hl1, hl2, hC⟩ := hC
  refine ⟨by rw [hdone, repliedDone_len hB.done hsn hD, hl1, hcfg], by rw [hctl, hl2, hcfg], ?_⟩
  intro j m
  rw [pos_congr hcfg, posN_congr hcfg, hdone]
  by_cases hp : S₁.pos (nameOf j) < 0
  · exact Or.inl hp
  have hp' : 0 ≤ S₁.pos (nameOf j) := by omega
  by_cases hT : S₁.currentTerm[posN S₁ (nameOf j)]! > m.term
  · exact Or.inr (Or.inl (Int.lt_of_lt_of_le hT (hct _)))
  rcases hC j m with h | h | ⟨hc, hm⟩
  · exact absurd h hp
  · exact absurd h hT
  obtain ⟨cS, cR, cO⟩ := count_step hB.done hl1 hsn hD j m hp'
  have hc' := hcnt j m
  right; right
  by_cases hS : SendsAE ev j m
  · have hnR : ¬ RepliesAE ev j m := fun hr =>
      (by decide : go!"rpc.reply" ≠ go!"rpc.send") (hr.1.symm.trans hS.1)
    rw [if_pos hS, if_neg hnR] at hc'
    rw [cS hS]
    refine ⟨by omega, fun _ => ?_⟩
    obtain ⟨hse, hsk, hpeer, hm0⟩ := hS
    obtain ⟨-, hty, -, hdst⟩ := appendFact_ok hm0
    refine ⟨?_, hty, hdst.trans hpeer⟩
    rcases send_adds (bind_send hse hb) hsk hm0 with hin | hov
    · rw [t2]; exact hin
    · exfalso
      apply hT
      apply over_get hov
      obtain ⟨k0, hk0, hk0l, -⟩ := pos_spec hp'
      unfold posN; rw [hk0, hl2]; simpa using hk0l
  · rw [if_neg hS] at hc'
    by_cases hR : RepliesAE ev j m
    · rw [if_pos hR] at hc'
      rw [cR hR]
      have := hrep j m hR
      refine ⟨by omega, fun _ => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hm this
      exact ⟨hmsg _ h1, h2, h3⟩
    · rw [if_neg hR] at hc'
      rw [cO hS hR]
      refine ⟨by omega, fun _ => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hm (by omega)
      exact ⟨hmsg _ h1, h2, h3⟩

/-- **`cp_step.law` holds**: `GC` keeps the copy count (`gcStar_copyOk`), and so does the step
(`step_copyOk`). -/
theorem cp_step_holds : cp_step.law := by
  intro cfg S σ V ev S' Cm Cm' hS hP hne hsn hT hC hcnt hrep
  obtain ⟨c, hn, hd, hc⟩ := hT
  obtain ⟨S₁, hg, hstar, -⟩ := gcLoop_ok_of (gcFuel S) S (by unfold gcFuel; omega) (named_of_sim hS hP)
    (violated_nil hS)
  have hC1 := gcStar_copyOk hstar hC
  have hr1 : S₁.ready = S.ready := by
    obtain ⟨l, ms, d, he⟩ := (gcStar_props hstar (named_of_sim hS hP)).2.2.1; rw [he]
  have hne1 : ev.e ≠ go!"boot" ∨ ev.node ∉ S₁.ready := by rw [hr1]; exact hne
  unfold Checker.next at hn
  simp only [hg, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at hn
  cases hs : S₁.step ev with
  | error e => rw [hs] at hn; cases hn
  | ok r =>
    rw [hs] at hn
    rcases r with _ | ⟨ns, notes⟩
    · simp only [Except.ok.injEq] at hn; subst hn; cases hd
    · simp only at hn
      split at hn
      · simp only [Except.ok.injEq] at hn; subst hn; cases hd
      · simp only [Except.ok.injEq] at hn; subst hn
        subst hc
        exact step_copyOk hne1 hsn hs hC1 hcnt hrep

/-- **The refinement's laws hold** (helper sf, 2026-11-30: with the tokens' stability, `Sim/Mono.lean`'s
`tok_stable_holds`). -/
theorem simLaws : SimLaws where
  tokStable := tok_stable_holds
  readyStep := ready_step_holds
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
  cpStep := cp_step_holds

end HraftAnt
end EtcdGrove
end Perennial
