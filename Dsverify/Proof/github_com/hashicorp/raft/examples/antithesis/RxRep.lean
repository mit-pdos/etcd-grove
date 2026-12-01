/-
Lean-first (no Rocq counterpart).

# #68 H2b: the reply reports (`rxRep`) at the deployment's choices (helper hh, 2026-12-01;
`notes/hraft-antithesis-h2-refinement.md` §12.6, over §11 I1/I2, §12.0 D1-D3, FC1, FC2)

The response cases of the reply obligations (`RxLaws.lean`'s `aeRepH`, `rvRepH`), proved at the reply freeze:

* **the frozen image** (`ant_viewImg`): at the reply's report the open answered entry's record `im` agrees with the
  image on `ub`, `log`, `vterm`, `sc` (`SlotOk.frz`), and the image is the view's stores (`ImgD`): the view's `dur` is
  `im`'s, which `respFreshImg` describes;
* **the commit reasons** of the commit `c` read (`cidxProv`): `0`; a follower commit (FC1's `cidxFol` names `done …
  γc`): of this flight (`γc` the cell's), covered by the request, or of an earlier one, whose closed entry's record
  (D3, with FC2's bound `aeLow m ≤ c'`) gives `Tok.cidx c'` (`ant_repRec`); a leader commit (mx's `matchJ_acks`,
  `ledCommit_get`; rb's `lateCommit_or_covered` with the wire's `aePrev`); a boot's is refuted;
* **the report** (`antV_reportLF`: `antV_reportL` with the view's flight pin lent, which gives `v.flight` for
  `accOk_replyAppendOk`), then the flight's end (`ant_endRep`, D3's record).

Left open (§12.6 row R11): the pre-vote replies (`pvRepH`). (Row R7 closed by helper hl, §12.6.1: raft's heartbeat
ack, `NetHooks.hb`; row R9, an append's failure reply with a leader commit not yet reported, is
`sim_replyAppendFailMoved_holds`: helper hm.)
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.RxLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerApply
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.LateCommit
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.FailMoved
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.SendPrevote

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img)

/-! ## Pure: commit tokens, acceptance with stronger tokens -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- A node's commit token at `0` holds in every related checker state (`commitOk`: a commit index is a natural). -/
theorem tok_cidx0 {cfg : HraftCheck.Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) : TokOk S (.cidx (nameOf i) ((0 : Nat) : Int)) := by
  obtain ⟨k, hk, -, -, hpos⟩ := hS.node hi
  show S.commitIndex[posN S (nameOf i)]! ≥ ((0 : Nat) : Int)
  rw [hpos]
  obtain ⟨c, hc, -⟩ := hS.com.commitOk i hi k hk.1
  rw [List.getElem!_eq_getElem?_getD, hc]
  simp

/-- A commit token is one of every lower commit. -/
theorem tok_cidx_mono {S : State} {n : Str} {c c' : Int} (h : c ≤ c') (ht : TokOk S (.cidx n c')) :
    TokOk S (.cidx n c) := by
  have : S.commitIndex[posN S n]! ≥ c' := ht
  show S.commitIndex[posN S n]! ≥ c
  omega

/-- **A report's acceptance from stronger tokens**: tokens `toks'` that give `toks` in every related state. -/
theorem AccOk.toks_imp {cfg : HraftCheck.Config} {i : SID} {v : NodeV} {ev : Event} {v' : NodeV} {toks toks' nt : List Tok}
    {A : PState → Prop} (h : AccOk cfg i v ev v' toks nt A)
    (himp : ∀ S σ V, Sim cfg S σ V → i ∈ σ.srvs → (∀ t ∈ toks', TokOk S t) → ∀ t ∈ toks, TokOk S t) :
    AccOk cfg i v ev v' toks' nt A :=
  fun S σ V hS hP hR hi hV ht hA => h S σ V hS hP hR hi hV (himp S σ V hS hi ht) hA

/-- (helper hh) The follower's log agrees with the leader log of the request's term `T` up to its last index, the
request valid at `T` and its previous entry and entries matched in the follower's log (`ae_agree`, at any term). -/
theorem ae_agreeT (σ : PState) (hP : PInv σ) (i : SID) (hi : i ∈ σ.srvs) (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (hae : AEok σ T prev pt ents lci) (hpm : prevMatch (σ.log i) prev pt)
    (hm : matchedUpTo (σ.log i) prev ents ents.length) :
    agree (σ.log i) (σ.llog T) (prev + ents.length) := by
  have hLo := hP.2.2.1
  have hlen : prev + ents.length ≤ (σ.log i).length := by
    rcases Nat.eq_zero_or_pos ents.length with h0 | h0
    · rcases hpm with hp | ⟨hp, _⟩ <;> omega
    · have := (hm.2 (ents.length - 1) (by omega)).1
      omega
  by_cases hz : prev + ents.length = 0
  · rw [hz]; exact agree_zero _ _
  have hnT : prev + ents.length ≤ (σ.llog T).length := hae.2.1
  apply LMok_agree (hLo.1 i hi).1 (hLo.2.1 _) (by omega) hlen hnT
  rcases Nat.eq_zero_or_pos ents.length with h0 | h0
  · rw [h0]
    rcases hpm with hp | ⟨_, hp⟩
    · omega
    · simp only [Nat.add_zero]
      rw [hp, hae.2.2.2.1 (by omega)]
  · obtain ⟨j', hj'⟩ : ∃ j', ents.length = j' + 1 := ⟨ents.length - 1, by omega⟩
    obtain ⟨_, ht⟩ := hm.2 j' (by omega)
    have e : prev + 1 + j' = prev + (j' + 1) := by omega
    rw [e] at ht
    rw [hj', ht, ae_slice_term hae (by omega) (by omega)]

/-- (helper hh, §12.6 R9) **rpc.reply, an append's failure whose commit moved** (B 406-407, `LateCommit`): as
`sim_replyAppendFail.law`, the reported commit `cm` above the node's, a leader commit of a term at most the node's
(R4's leader `cidxProv`, within its durable prefix). The binding accepts it; `Sim`'s laws state only the unmoved case.
Proved (helper hm): `sim_replyAppendFailMoved_holds`, from `Sim/FailMoved.lean`. -/
abbrev sim_replyAppendFailMoved.law : Prop :=
  ∀ (cfg : HraftCheck.Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (T prev pt : Nat) (ents : RLog) (lci rt cm k : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → S.cfg.server[k]? = some (nameOf i) →
    rt ≤ (V i).cur.term → S.commitIndex[k]! < cm → cm ≤ (σ.srv i).dur.1 →
    (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' cm) →
    ∃ S', Takes S (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf rt false) cm)) S' ∧
      Sim cfg S' σ (upd V i { V i with flight := none })

/-- (helper hm, §12.6 R9) **`sim_replyAppendFailMoved.law` holds** (`HraftSim.sim_replyAppendFailMoved_ok`). -/
theorem sim_replyAppendFailMoved_holds : sim_replyAppendFailMoved.law := HraftSim.sim_replyAppendFailMoved_ok

/-- (helper hh) **Why a reply's commit `c` is not ahead of the node's, or is a leader commit**: `0`; a reported
commit `c' ≥ c` (its `Tok.cidx`); a leader commit of `T` with its quorum's acks. -/
inductive RWhy where
  | zr
  | tok (c' : Nat)
  | led (T : Nat) (Q : List (SID × Nat))

def RWhy.toks (i : SID) : RWhy → List Tok
  | .zr => []
  | .tok c' => [.cidx (nameOf i) c']
  | .led T Q => Q.map (fun jm => .fact (ackFactOf jm.1 i T jm.2))

def RWhy.V (v : NodeV) (c : Nat) : RWhy → Prop
  | .zr => c = 0
  | .tok c' => c ≤ c'
  | .led T Q => Q ≠ [] ∧ T ≤ v.cur.term

def RWhy.A (i : SID) (c : Nat) : RWhy → PState → Prop
  | .led T Q => LedA i T c Q
  | _ => fun _ => True

theorem RWhy.A_growsH {i : SID} {c : Nat} {σ σ' : PState} (w : RWhy) (h : w.A i c σ) (hg : GrowsH σ σ') :
    w.A i c σ' := by
  cases w with
  | zr => trivial
  | tok c' => trivial
  | led T Q => exact LedA.growsH h hg

/-- The cases in the checker's state: the commit not ahead of the node's, or a leader commit (`LedOk`). -/
theorem RWhy.why {cfg : HraftCheck.Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) {k : Nat} (hk : S.cfg.server[k]? = some (nameOf i)) {c : Nat} (w : RWhy)
    (ht : ∀ t ∈ w.toks i, TokOk S t) (hV : w.V (V i) c) (hA : w.A i c σ) :
    (c : Int) ≤ S.commitIndex[k]! ∨ ∃ T, T ≤ (V i).cur.term ∧ LedOk S σ i T c := by
  cases w with
  | zr =>
    left
    have h0 := cidx_of_tok hS hi hk (tok_cidx0 hS hi)
    have hc : c = 0 := hV
    rw [hc]; exact h0
  | tok c' =>
    left
    have h1 := cidx_of_tok hS hi hk (c := c') (ht _ (by simp [RWhy.toks]))
    have hc : c ≤ c' := hV
    omega
  | led T Q =>
    right
    exact ⟨T, hV.2, ledOk_acks (fun jm hjm => ht _ (List.mem_map.mpr ⟨jm, hjm, rfl⟩)) hV.1 hA⟩

/-- (helper hh) **rpc.reply, an append's failure** (`sim_replyAppendFail.law`, and the open
`sim_replyAppendFailMoved.law` for a moved leader commit). -/
theorem accOk_replyAppendFailW (hu : sim_replyAppendFail.law) (hm : sim_replyAppendFailMoved.law)
    (cfg : HraftCheck.Config) (i src : SID) (v : NodeV) (T prev pt : Nat) (ents : RLog) (lci rt c : Nat)
    (w : RWhy) (hrt : rt ≤ v.cur.term) (hV : w.V v c) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf rt false) c)) { v with flight := none }
      (.ready (nameOf i) :: w.toks i) [] (fun σ => i ∈ σ.srvs ∧ c ≤ (σ.srv i).dur.1 ∧ w.A i c σ) := by
  intro S σ V hS hP hR hi hV htok hA
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  have hrd := htok _ List.mem_cons_self
  rcases RWhy.why hS hi hk.1 w (fun t ht => htok t (List.mem_cons_of_mem _ ht)) hV hA.2.2 with h1 | ⟨T', hT', hl⟩
  · obtain ⟨S', hT, hS'⟩ := hu cfg S σ V i src T prev pt ents lci rt c k hS hP hi hrd hk.1 hrt h1
    exact ⟨S', hT, hS', by simp⟩
  · by_cases hmv : S.commitIndex[k]! < (c : Int)
    · obtain ⟨S', hT, hS'⟩ := hm cfg S σ V i src T prev pt ents lci rt c k hS hP hi hrd hk.1 hrt hmv hA.2.1
        ⟨T', hT', hl⟩
      exact ⟨S', hT, hS', by simp⟩
    · obtain ⟨S', hT, hS'⟩ := hu cfg S σ V i src T prev pt ents lci rt c k hS hP hi hrd hk.1 hrt (by omega)
      exact ⟨S', hT, hS', by simp⟩

/-- (helper hh) **Why an append's success reply's commit `c` is accepted**: covered by the request (the follower case),
a reported commit `c' ≥ c`, or a leader commit of `T` past the request's commit index. -/
inductive SWhy where
  | fol
  | tok (c' : Nat)
  | led (T : Nat) (Q : List (SID × Nat))

def SWhy.toks (i : SID) : SWhy → List Tok
  | .fol => []
  | .tok c' => [.cidx (nameOf i) c']
  | .led T Q => Q.map (fun jm => .fact (ackFactOf jm.1 i T jm.2))

def SWhy.cw : SWhy → CommitWhy
  | .fol => .follower
  | .tok _ => .seen
  | .led T Q => .leader T Q

def SWhy.V (v : NodeV) (c lci k : Nat) : SWhy → Prop
  | .fol => c ≤ lci ∧ c ≤ k
  | .tok c' => c ≤ c'
  | .led T Q => Q ≠ [] ∧ lci < c ∧ T ≤ v.dur.term

/-- (helper hh) **rpc.reply, an append's success**, by `SWhy` (`accOk_replyAppendOk` with the tokens held: a
reported commit's `Tok.cidx c'`, a leader commit's acks, whose first gives the leadership). -/
theorem accOk_replyAppendOkW (h : sim_replyAppendOk.law) (cfg : HraftCheck.Config) (i src : SID) (v : NodeV)
    (prev pt : Nat) (ents : RLog) (lci c : Nat) (w : SWhy) (hann : v.ann = none)
    (hfl : v.flight = some (aeFact src i v.dur.term prev pt ents lci)) (hV : w.V v c lci (prev + ents.length)) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf v.dur.term prev pt ents lci)
        (aeRespOf v.dur.term true) c)) { v with flight := none }
      (.ready (nameOf i) :: .leader (nameOf src) v.dur.term :: w.toks i)
      [.fact (ackFactOf i src v.dur.term (prev + ents.length)), .cidx (nameOf i) c, .reci v.dur.term c]
      (ReplyOkA i src v prev pt ents lci c w.cw) := by
  have hwF : w.cw = .follower → c ≤ lci ∧ c ≤ prev + ents.length := by
    cases w with
    | fol => intro _; exact hV
    | tok c' => intro e; cases e
    | led T Q => intro e; cases e
  have hwL : ∀ T Q, w.cw = .leader T Q → lci < c ∧ T ≤ v.dur.term := by
    cases w with
    | fol => intro _ _ e; cases e
    | tok c' => intro _ _ e; cases e
    | led T Q =>
      intro T' Q' e
      simp only [SWhy.cw, CommitWhy.leader.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hV.2.1, hV.2.2⟩
  apply AccOk.toks_imp (accOk_replyAppendOk h cfg i src v prev pt ents lci c w.cw hann hfl hwF hwL)
  intro S σ V _ _ ht t htm
  cases w with
  | fol => exact ht t htm
  | tok c' =>
    simp only [SWhy.cw, CommitWhy.toks, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl | rfl
    · exact ht _ List.mem_cons_self
    · exact ht _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have hc : (c : Int) ≤ (c' : Int) := by have : c ≤ c' := hV; omega
      exact tok_cidx_mono hc (ht _ (by simp [SWhy.toks]))
  | led T Q =>
    simp only [SWhy.cw, CommitWhy.toks, ledToks, List.mem_cons] at htm
    rcases htm with rfl | rfl | rfl | hm
    · exact ht _ List.mem_cons_self
    · exact ht _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · obtain ⟨jm, Q', hQ⟩ := List.exists_cons_of_ne_nil hV.1
      exact ackTok_leader (ht (.fact (ackFactOf jm.1 i T jm.2)) (by simp [SWhy.toks, hQ]))
    · exact ht t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa [SWhy.toks] using hm)))

/-- (helper hh) **rpc.reply, a vote**, by `RWhy` (`sim_replyVote.law`, `sim_replyVoteMoved.law` for a moved leader
commit): the node's own vote token for a grant; the grant's token and the replier's term token minted. -/
theorem accOk_replyVoteW (hm : sim_replyVoteMoved.law) (hu : sim_replyVote.law) (cfg : HraftCheck.Config)
    (i c : SID) (v : NodeV) (T li lt rt cm : Nat) (g : Bool) (w : RWhy) (hann : v.ann = none)
    (hrt : rt ≤ v.dur.term) (hV : w.V v cm) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      (.ready (nameOf i) :: ((if g then [.vote (nameOf i) T (nameOf c)] else []) ++ w.toks i))
      ((if g then [.fact (grantFactOf i c T)] else []) ++ [.term (nameOf i) rt])
      (fun σ => i ∈ σ.srvs ∧ c ∈ σ.srvs ∧ cm ≤ (σ.srv i).dur.1 ∧ w.A i cm σ ∧
        (g = true → ∃ L b, σ.votes i T = some (c, L, b))) := by
  intro S σ V hS hP hR hi hV' htok hA
  subst hV'
  obtain ⟨k, hk⟩ := hS.nodes i hi
  have hrd := htok _ List.mem_cons_self
  have hvt : g = true → TokOk S (.vote (nameOf i) T (nameOf c)) := fun hg => htok _ (by subst hg; simp)
  have hwt : ∀ t ∈ w.toks i, TokOk S t := fun t ht => htok t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
  obtain ⟨-, hc, hcd, hwA, hvo⟩ := hA
  have hcur : (V i).cur = (V i).dur := NodeV.cur_none hann
  have hg' : g = false → (V i).ann = none ∧ rt ≤ (V i).dur.term := fun _ => ⟨hann, hrt⟩
  have key : ∃ S', Takes S (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧
      Sim cfg S' σ V ∧ (g = true → TokOk S' (.fact (grantFactOf i c T))) := by
    have hun : (cm : Int) ≤ S.commitIndex[k]! → ∃ S', Takes S (atNode (nameOf i) (evReply go!"vote" (nameOf c)
        (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧ Sim cfg S' σ V ∧ (g = true → TokOk S' (.fact (grantFactOf i c T))) :=
      fun hle => hu cfg S σ V i c T li lt rt cm k g hS hP hi hrd hk.1 hle (fun e => ⟨hvt e, hvo e⟩) hg'
    rcases RWhy.why hS hi hk.1 w hwt hV hwA with h1 | ⟨T', hT', hl⟩
    · exact hun h1
    · by_cases hmv : S.commitIndex[k]! < (cm : Int)
      · obtain ⟨S', hT, hS', hg1, -, -⟩ := hm cfg S σ V i c go!"vote" T li lt rt cm k g hS hP hi hrd hc hk.1
          (Or.inl rfl) (fun e _ => ⟨hvt e, hvo e⟩) (fun _ h => absurd h (by decide))
          (fun _ _ => by rw [hcur]; exact hrt) hmv hcd ⟨T', hT', hl⟩
        exact ⟨S', hT, hS', fun e => hg1 e rfl⟩
      · exact hun (by omega)
  obtain ⟨S', hT, hS', hgr⟩ := key
  refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · cases g
    · simp at ht
    · simp only [ite_true, List.mem_singleton] at ht; subst ht; exact hgr rfl
  · rw [List.mem_singleton] at ht
    subst ht
    obtain ⟨k', hN, -, -, hposi⟩ := hS'.node hi
    simp only [TokOk]
    rw [hposi, get!_of hN.2.2.1, hcur]
    omega

theorem aStable_failW (i : SID) (v : NodeV) (c : Nat) (w : RWhy) :
    AStableT i v (fun σ => i ∈ σ.srvs ∧ c ≤ (σ.srv i).dur.1 ∧ w.A i c σ) := by
  intro σ σ' h hg _ _
  have hg' := hg
  obtain ⟨hs, _, _, _, _, _, _, _, _, _, hdur, _⟩ := hg
  exact ⟨by rw [hs]; exact h.1, Nat.le_trans h.2.1 (hdur i h.1), w.A_growsH h.2.2 hg'⟩

/-- (helper hu: §12.6.2 W2) **rpc.reply, a pre-vote**, by `RWhy` (`sim_replyPrevote.law`, `sim_replyVoteMoved.law` at
`prevote` for a moved leader commit): a grant's pre-grant token minted from the request's (`tk`: its fact on the
wire; otherwise its epoch closed and no token), the replier's term token when the reply's term is its own (`tm`). -/
theorem accOk_replyPrevoteW (hm : sim_replyVoteMoved.law) (hu : sim_replyPrevote.law) (cfg : HraftCheck.Config)
    (i c : SID) (v : NodeV) (T li lt rt cm : Nat) (g tk tm : Bool) (w : RWhy) (hann : v.ann = none)
    (hgr : g = true → c ≠ i ∧ v.dur.term ≤ T ∧ upToDate li lt v.dur.log) (hrt : tm = true → rt ≤ v.dur.term)
    (hV : w.V v cm) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      (.ready (nameOf i) :: ((if tk then [.fact (pvFactOf c T li lt)] else []) ++ w.toks i))
      ((if g && tk then [.fact (preGrantFactOf i c T)] else []) ++ (if tm then [.term (nameOf i) rt] else []))
      (fun σ => i ∈ σ.srvs ∧ c ∈ σ.srvs ∧ cm ≤ (σ.srv i).dur.1 ∧ w.A i cm σ) := by
  intro S σ V hS hP hR hi hV' htok hA
  subst hV'
  obtain ⟨k, hk⟩ := hS.nodes i hi
  have hrd := htok _ List.mem_cons_self
  have hpt : tk = true → TokOk S (.fact (pvFactOf c T li lt)) := fun ht => htok _ (by subst ht; simp)
  have hwt : ∀ t ∈ w.toks i, TokOk S t := fun t ht => htok t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
  obtain ⟨-, hc, hcd, hwA⟩ := hA
  have hcur : (V i).cur = (V i).dur := NodeV.cur_none hann
  have hgr' : g = true → c ≠ i ∧ (V i).cur.term ≤ T ∧ upToDate li lt (V i).cur.log := by rw [hcur]; exact hgr
  have key : ∃ S', Takes S (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧
      Sim cfg S' σ V ∧ (g = true → PvTok S c T li lt → TokOk S' (.fact (preGrantFactOf i c T))) := by
    have hun : (cm : Int) ≤ S.commitIndex[k]! → ∃ S', Takes S (atNode (nameOf i) (evReply go!"prevote" (nameOf c)
        (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧ Sim cfg S' σ V ∧
        (g = true → PvTok S c T li lt → TokOk S' (.fact (preGrantFactOf i c T))) :=
      fun hle => hu cfg S σ V i c T li lt rt cm k g hS hP hi hrd hc hk.1 hle hgr'
    rcases RWhy.why hS hi hk.1 w hwt hV hwA with h1 | ⟨T', hT', hl⟩
    · exact hun h1
    · by_cases hmv : S.commitIndex[k]! < (cm : Int)
      · obtain ⟨S', hT, hS', -, hg2, -⟩ := hm cfg S σ V i c go!"prevote" T li lt rt cm k g hS hP hi hrd hc hk.1
          (Or.inr rfl) (fun _ h => absurd h (by decide)) (fun e _ => hgr' e)
          (fun _ h => absurd h (by decide)) hmv hcd ⟨T', hT', hl⟩
        exact ⟨S', hT, hS', fun e => hg2 e rfl⟩
      · exact hun (by omega)
  obtain ⟨S', hT, hS', hgr2⟩ := key
  refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · cases g <;> cases tk <;> simp at ht
    subst ht
    exact hgr2 rfl (tokOk_pv.1 (hpt rfl))
  · cases tm
    · simp at ht
    · simp only [ite_true, List.mem_singleton] at ht
      subst ht
      obtain ⟨k', hN, -, -, hposi⟩ := hS'.node hi
      simp only [TokOk]
      rw [hposi, get!_of hN.2.2.1, hcur]
      have := hrt rfl
      omega

theorem aStable_pvW (i c : SID) (v : NodeV) (cm : Nat) (w : RWhy) :
    AStableT i v (fun σ => i ∈ σ.srvs ∧ c ∈ σ.srvs ∧ cm ≤ (σ.srv i).dur.1 ∧ w.A i cm σ) := by
  intro σ σ' h hg _ _
  have hg' := hg
  obtain ⟨hs, _, _, _, _, _, _, _, _, _, hdur, _⟩ := hg
  obtain ⟨hi, hc, hcd, hwA⟩ := h
  exact ⟨by rw [hs]; exact hi, by rw [hs]; exact hc, Nat.le_trans hcd (hdur i hi), w.A_growsH hwA hg'⟩

end pure

/-! ## The frozen image and the closed entries' records -/

section frozen
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

instance repB_persistent (γ : AntNames) (i : SID) (x : RepV) : Persistent (repB (GF := GF) γ i x) := by
  rcases x with ⟨c, _ | T⟩ <;> (unfold repB; infer_instance)

theorem repB_cidx (γ : AntNames) (i : SID) (c T : Nat) :
    repB (GF := GF) γ i (c, some T) ⊢ tokF γ (.cidx (nameOf i) (c : Int)) := by
  unfold repB
  iintro ⟨H, -⟩
  iexact H

/-- (helper hh, rows I1/I2) **The view at the reply's report, frozen**: holding the cell at the open entry `γi` and its
answer's record `y`, the view's stores are the record's image's fields (`SlotOk.frz` and `ImgD`). -/
theorem ant_viewImg (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (v : NodeV) (γi : SpscNames) (y : NetMsg × Bool × Nat × Img) :
    antInv ac ∗ viewH ac.γ i v ∗ cellH ac.γ i (some γi) ∗ γi ↪[ac.γ.fd i]□ y ⊢
    |={⊤}=> viewH ac.γ i v ∗ cellH ac.γ i (some γi) ∗ ⌜v.dur.term = y.2.2.2.ub ∧ v.dur.log = y.2.2.2.log ∧
      v.dur.vterm = y.2.2.2.vterm ∧ v.dur.vcand = y.2.2.2.sc⌝ := by
  iintro ⟨#Hinv, Hv, Hcs, #Hy⟩
  unfold antInv
  imod inv_acc_timeless (show (↑antN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨%M, HM, %hM, Harm⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, Hep, %hn, Hcs'⟩
  unfold viewH
  ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
  ihave ⟨Hsi, Hscl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => srvSlot (GF := GF) ac.γ γa j (M j)) $$ Harm
  iunfold srvSlot at Hsi
  icases Hsi with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γi) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  icombine Hy HFD gives %hy
  have hfz := (hok.frz γi y rfl hy).1
  ihave Hsi : srvSlot ac.γ γa i (M i) $$ [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx]
  · unfold srvSlot
    iexists a, Md, kc, F, FD, EE, some γi
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
    ipureintro; exact hok
  ihave Harm := Hscl $$ %(fun j => srvSlot (GF := GF) ac.γ γa j (M j)) %(fun _ _ => rfl) Hsi
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hep Hcs']
  · unfold nodeAt nodeInv viewH
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hep Hcs'
    ipureintro; exact hn
  ihave #Hf := nodes_frame (GF := GF) ac X X k i hik hp.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl) rfl
  ihave Hnodes := Hrest $$ %(nodeAt (GF := GF) ac X) Hf Hk
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Harm Hnodes] with -
  · iexists X
    iapply (antAt_lk ac γa hlk X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    isplitr; · ipureintro; exact hp
    unfold lkC
    iexists M
    iframe HM Harm
    ipureintro; exact hM
  imodintro
  iframe Hv Hcs
  ipureintro
  have hd := (hM i hi).2
  unfold ImgD durs at hd
  rw [hvv] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨f1, f2, f3, f4⟩ := hfz
  exact ⟨by rw [← d2, f1], by rw [← d1, f2], by rw [← d3, f3], by rw [← d4, f4]⟩

/-- (helper hh, §12.2 F-4, F-10) **A follower commit's record** at a reply's report (the cell at its open entry `γi`):
the answer named by FC1's `done` (an append's success, record `(m0, true, T0, im0)` on `γc`) is this flight's, or its
entry is closed, with D3's record: the commit `c'` that reply reported, at least FC2's bound `aeLow m0`, its token. -/
theorem ant_repRec (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (γi γc : SpscNames) (m0 : NetMsg) (T0 : Nat) (im0 : Img) (ha : aeOk (m0, true, T0, im0)) :
    antInv ac ∗ cellH ac.γ i (some γi) ∗ γc ↪[ac.γ.fd i]□ ((m0, true, T0, im0) : NetMsg × Bool × Nat × Img) ⊢
      |={⊤}=> cellH ac.γ i (some γi) ∗
        (⌜γc = γi⌝ ∨ ∃ c' : Nat, ⌜aeLow m0 ≤ c'⌝ ∗ tokF ac.γ (.cidx (nameOf i) (c' : Int))) := by
  iintro ⟨#Hinv, Hcs, #Hy⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m, Hq, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γi) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  icombine Hy HFD gives %hy
  obtain ⟨e, he, -, hp⟩ := hok.fdm γc _ hy
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvp, Hta, %hx⟩
  cases hcl : e.cl
  · -- open: the cell's entry
    have hγ : γc = γi := by
      have h0 := (hok.opn γc e he).1 hcl
      cases h0; rfl
    imod Hcl $$ Hq [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvp Hta] with -
    · unfold srvSlot
      iexists a, Md, kc, F, FD, EE, some γi
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hfb Hrp Hrpm Hvp Hta]
      · unfold slotX
        iexists f, RP
        iframe Hf Hfb Hrp Hrpm Hvp Hta
        ipureintro; exact hx
      ipureintro; exact hok
    imodintro
    iframe Hcs
    ileft; ipureintro; exact hγ
  · -- closed: its report's record
    obtain ⟨x, hxl⟩ : ∃ x, RP.lookup γc = some x := Option.ne_none_iff_exists'.mp (hx.2.2 γc e he hcl hp)
    obtain ⟨e', y', -, -, hy', hrec⟩ := hx.2.1 γc x hxl
    rw [hy] at hy'
    cases hy'
    obtain ⟨hx2, hlow⟩ := hrec ha
    ihave ⟨#Hb, Hbk⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : SpscNames) x => repB (GF := GF) ac.γ i x)
      ((gmap_get?_eq RP γc).trans hxl)).1 $$ Hrpm
    ihave Hrpm := Hbk $$ Hb
    rcases x with ⟨x1, x2⟩
    simp only at hx2 hlow
    subst hx2
    ihave #Htk := repB_cidx ac.γ i x1 T0 $$ Hb
    imod Hcl $$ Hq [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvp Hta] with -
    · unfold srvSlot
      iexists a, Md, kc, F, FD, EE, some γi
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hfb Hrp Hrpm Hvp Hta]
      · unfold slotX
        iexists f, RP
        iframe Hf Hfb Hrp Hrpm Hvp Hta
        ipureintro; exact hx
      ipureintro; exact hok
    imodintro
    iframe Hcs
    iright
    iexists x1
    iframe Htk
    ipureintro; exact hlow

end frozen

/-! ## Raft's facts at a reply, in one state of the protocol -/

section facts
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- (helper hh) **An append's reply's facts, in a lower bound of raft's state**: the request valid (`AEok`), its
sender the leader of its term (the wire's `leaderIs`), the replier's ack (for a success not heartbeat-shaped), the
commit read within the replier's durable prefix (`durLb`, or `0`) and below `2^62` (the receipts). -/
theorem ae_reply_facts (γ : GNames) (i snd : SID) (hi : i ∈ γ.srvs) (T prev pt : Nat) (ents : RLog)
    (lci kk c : Nat) (hack : Bool) :
    gprot.Inv (GF := GF) γ ∗ gprot.aeValid γ T prev pt ents lci ∗ gprot.leaderIs γ T snd ∗
      (⌜hack = false⌝ ∨ gprot.ackIs γ i T kk) ∗ (⌜c = 0⌝ ∨ gprot.durLb γ i c) ⊢
    |={⊤}=> ∃ σ : PState, ⌜gprot.GInv γ σ ∧ AEok σ T prev pt ents lci ∧ σ.leader T = some snd ∧
      (hack = true → σ.acked i T kk) ∧ c ≤ (σ.srv i).dur.1 ∧ c < 2 ^ 62 ∧ i ∈ σ.srvs⌝ ∗ gprot.psLb γ σ := by
  apply gprot.Inv_read γ ⊤ CoPset.subseteq_top
  intro σ
  iintro ⟨Hb, #Hv, #Hl, #Ha, #Hd⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hae⟩ := gprot.H_AEok γ σ T prev pt ents lci $$ [Hh Hv]
  · iframe Hh Hv
  ihave ⟨Hh, %hl⟩ := gprot.H_leader_lookup γ σ T snd $$ [Hh Hl]
  · iframe Hh Hl
  ihave Hh2 : (gprot.HistG γ σ ∗ ⌜hack = true → σ.acked i T kk⌝) $$ [Hh]
  · icases Ha with (%h | #Ha)
    · iframe Hh; ipureintro; intro h'; rw [h] at h'; cases h'
    · ihave ⟨Hh, %ha⟩ := gprot.H_ack_lookup γ σ i T kk $$ [Hh Ha]
      · iframe Hh Ha
      iframe Hh; ipureintro; exact fun _ => ha
  icases Hh2 with ⟨Hh, %ha⟩
  ihave ⟨Hi, Hcl⟩ := gprot.srvs_peek γ σ i hi $$ Hs
  ihave Hd2 : (gprot.srvG γ i (σ.srv i) ∗ ⌜c ≤ (σ.srv i).dur.1⌝) $$ [Hi]
  · icases Hd with (%h | #Hd)
    · iframe Hi; ipureintro; omega
    · iapply gprot.srvG_dur_lb γ i (σ.srv i) c
      iframe Hi Hd
  icases Hd2 with ⟨Hi, %hd⟩
  ihave Hs := Hcl $$ Hi
  ihave ⟨Hr, %hb⟩ := gprot.receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  have hv : i ∈ σ.srvs := by rw [hg.2.1]; exact hi
  have h1 := proto.dur_le_log σ i hg.1 hv
  have h2 := proto.log_le_maxI σ i hg.1 hv
  exact ⟨hg, hae, hl, ha, hd, by omega, hv⟩

/-- (helper hh) **A commit read's durable facts, in a lower bound of raft's state**: within the replier's durable
prefix (`durLb`, or `0`) and below `2^62`. -/
theorem dur_facts (γ : GNames) (i : SID) (hi : i ∈ γ.srvs) (c : Nat) :
    gprot.Inv (GF := GF) γ ∗ (⌜c = 0⌝ ∨ gprot.durLb γ i c) ⊢
    |={⊤}=> ∃ σ : PState, ⌜gprot.GInv γ σ ∧ c ≤ (σ.srv i).dur.1 ∧ c < 2 ^ 62 ∧ i ∈ σ.srvs⌝ ∗ gprot.psLb γ σ := by
  apply gprot.Inv_read γ ⊤ CoPset.subseteq_top
  intro σ
  iintro ⟨Hb, #Hd⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hi, Hcl⟩ := gprot.srvs_peek γ σ i hi $$ Hs
  ihave Hd2 : (gprot.srvG γ i (σ.srv i) ∗ ⌜c ≤ (σ.srv i).dur.1⌝) $$ [Hi]
  · icases Hd with (%h | #Hd)
    · iframe Hi; ipureintro; omega
    · iapply gprot.srvG_dur_lb γ i (σ.srv i) c
      iframe Hi Hd
  icases Hd2 with ⟨Hi, %hd⟩
  ihave Hs := Hcl $$ Hi
  ihave ⟨Hr, %hb⟩ := gprot.receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  have hv : i ∈ σ.srvs := by rw [hg.2.1]; exact hi
  have h1 := proto.dur_le_log σ i hg.1 hv
  have h2 := proto.log_le_maxI σ i hg.1 hv
  exact ⟨hg, hd, by omega, hv⟩

end facts

/-! ## The commit read's case, at the frozen view -/

section commit
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- (helper hh, §12.6 R1-R6, R8, R10) **The case of a reply's commit `c`** (`cidxProv`), at the view `v` the report
finds (the cell at the open entry `γi` of record `y`): `0`; a commit already reported, `c' ≥ c` (a follower commit of
a closed entry, D3's record with FC2's bound); a leader commit of `T'` (its quorum's acks, `LedA`, `T'` at most `i`'s
term), with its `cidxLead`; or a follower commit of this flight (`y`'s request an append's success covering `c`). A boot's
commit is refuted. With a state `σ` later than `σ0` whose log of `i` is `v`'s. -/
theorem ant_repCommit (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (rc : RCtx GF)
    (hresp : ∀ j m ok rt, rc.hk.net.resp j m ok rt = respTok ac.γ j m ok) (hns : rc.hk.noSnap = true)
    (hboot : ∀ c, rc.hk.commit.boot c ⊢ iprop(False)) (hn : 2 ≤ ac.γg.srvs.length)
    (hdone : rc.hk.net.done = fun j m γc ok rt => iprop(<pers> antDone ac.γ j m γc ok rt))
    (v : NodeV) (γi : SpscNames) (y : NetMsg × Bool × Nat × Img) (c : Nat) (σ0 : PState) :
    antInv ac ∗ gprot.Inv ac.γg ∗ gprot.psLb ac.γg σ0 ∗ cidxProv ac.γg rc i c ∗ viewH ac.γ i v ∗
      cellH ac.γ i (some γi) ∗ γi ↪[ac.γ.fd i]□ y ⊢
    |={⊤}=> viewH ac.γ i v ∗ cellH ac.γ i (some γi) ∗ ∃ σ : PState,
      ⌜gprot.GInv ac.γg σ ∧ GrowsH σ0 σ ∧ v.dur.log = σ.log i ∧ σ.term i ≤ v.dur.term ∧ c ≤ (σ.srv i).dur.1 ∧
        c < 2 ^ 62 ∧ i ∈ σ.srvs⌝ ∗ gprot.psLb ac.γg σ ∗
      (⌜c = 0⌝ ∨ (∃ c' : Nat, ⌜c ≤ c'⌝ ∗ tokF ac.γ (.cidx (nameOf i) (c' : Int))) ∨
       (∃ (T' : Nat) (Q : List (SID × Nat)), ⌜Q ≠ [] ∧ LedA i T' c Q σ ∧ T' ≤ σ.term i⌝ ∗
          tokSet ac.γ (Q.map (fun jm => Tok.fact (ackFactOf jm.1 i T' jm.2))) ∗ cidxLead ac.γg rc i c T') ∨
       ⌜∃ (snd0 : SID) (T0 prev0 pt0 : Nat) (ents0 : RLog) (lci0 : Nat), y.1 = .ae snd0 T0 prev0 pt0 ents0 lci0 ∧
          y.2.1 = true ∧ c ≤ lci0 ∧ c ≤ prev0 + ents0.length⌝) := by
  iintro ⟨#Hinv, #Hg, #H0, #Hc, Hv, Hcs, #Hy⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  have hiγ : i ∈ ac.γg.srvs := by rw [hids]; exact hi
  ihave #Hdc : (⌜c = 0⌝ ∨ gprot.durLb ac.γg i c) $$ []
  · iunfold cidxProv at Hc
    icases Hc with (%h | ⟨#Hd, -⟩)
    · ileft; ipureintro; exact h
    · iright; iexact Hd
  imod dur_facts ac.γg i hiγ c $$ [Hg Hdc] with ⟨%σd, %hσd, #Hd⟩
  · iframe Hg Hdc
  obtain ⟨-, hdd, hc62, hid⟩ := hσd
  iunfold cidxProv at Hc
  icases Hc with (%h0 | ⟨-, #Hw⟩)
  · imod ant_viewNow ac γa hlk hids k i hik v σ0 σd $$ [Hv] with ⟨Hv, %σ, %hσ, #Hlb⟩
    · iframe Hinv Hg Hv H0 Hd
    obtain ⟨hgσ, h0σ, hdσ, hlog, hterm⟩ := hσ
    imodintro
    iframe Hv Hcs
    iexists σ
    iframe Hlb
    isplitr
    · ipureintro
      exact ⟨hgσ, h0σ, hlog, hterm, Nat.le_trans hdd (hdσ.2.2.2.2.2.2.2.2.2.2.1 i hid), hc62,
        by rw [hdσ.1]; exact hid⟩
    ileft; ipureintro; exact h0
  iunfold cidxWhy at Hw
  icases Hw with (⟨%T', #Hld⟩ | #Hf | #Hb)
  · -- a leader commit of `T'`
    ihave #Hld' := Hld
    iunfold cidxLead at Hld
    icases Hld with ⟨%n0, #HlT, #Hn0, %hn0, ⟨%kk, %p, %hkk, #Hcm⟩, #HlC, -⟩
    iunfold ledCommit at HlC
    icases HlC with ⟨%p', %ec, %Q, #Hll, %hQ, #HQ⟩
    ihave ⟨%Q', %hQ', #Hts⟩ := matchJ_acks ac.γ ac.γg rc i T' c hresp hns Q $$ HQ
    imod gprot.ledCommit_get ac.γg ⊤ CoPset.subseteq_top σd i T' c n0 kk p p' ec Q hn0 hQ.1 hQ.2 ac.fixed
      $$ [Hg Hd HlT Hn0 Hcm Hll] with ⟨%σ2, %hσ2, #H2⟩
    · iframe Hg Hd HlT Hn0 Hcm Hll
    obtain ⟨hg2, hgr, hl, hlen0, hcm, hQsrv, hQlen⟩ := hσ2
    have hnd : Q.Nodup := hQ.2.1
    have hsrvs : σ2.srvs = ac.γg.srvs := hg2.2.1
    have hle := length_le_filter_ne Q i hnd
    have hlen' : (Q'.map Prod.fst).length = (Q.filter (fun x => x ≠ i)).length := by rw [hQ'.1]
    rw [List.length_map] at hlen'
    have hQne : Q' ≠ [] := by
      intro e; rw [e, List.length_nil] at hlen'
      rw [hsrvs] at hQlen; omega
    have hA : LedA i T' c Q' σ2 := by
      refine ⟨hl, hlen0, ⟨kk, p, hkk, hcm⟩, ?_, fun jm hjm => ?_, by omega⟩
      · rw [hQ'.1]; exact hnd.filter _
      · have hm : jm.1 ∈ Q.filter (fun x => x ≠ i) := by
          rw [← hQ'.1]; exact List.mem_map_of_mem hjm
        rw [List.mem_filter] at hm
        exact ⟨hQsrv _ hm.1, by simpa using hm.2, hQ'.2 jm hjm⟩
    imod ant_viewNow ac γa hlk hids k i hik v σ0 σ2 $$ [Hv] with ⟨Hv, %σ, %hσ, #Hlb⟩
    · iframe Hinv Hg Hv H0 H2
    obtain ⟨hgσ, h0σ, h2σ, hlog, hterm⟩ := hσ
    have hdσ := GrowsH.trans hgr h2σ
    have hlσ : σ.leader T' = some i := h2σ.2.2.1 T' i hl
    imodintro
    iframe Hv Hcs
    iexists σ
    iframe Hlb
    isplitr
    · ipureintro
      exact ⟨hgσ, h0σ, hlog, hterm, Nat.le_trans hdd (hdσ.2.2.2.2.2.2.2.2.2.2.1 i hid), hc62,
        by rw [hdσ.1]; exact hid⟩
    iright; iright; ileft
    iexists T', Q'
    iframe Hts Hld'
    ipureintro
    exact ⟨hQne, LedA.growsH hA h2σ, leader_le_term hgσ.1 hlσ⟩
  · -- a follower commit: this flight's, or a closed entry's record
    icases Hf with ⟨%T0, %prev0, %pt0, %ents0, %lci0, %snd0, %γc, -, -, -, #Hdn, -, %hcov⟩
    rw [hdone]
    dsimp only
    iunfold antDone at Hdn
    icases Hdn with ⟨%im0, -, #Hy0⟩
    imod ant_repRec ac γa hlk i hi γi γc (.ae snd0 T0 prev0 pt0 ents0 lci0) T0 im0
      ⟨rfl, snd0, T0, prev0, pt0, ents0, lci0, rfl⟩ $$ [Hcs] with ⟨Hcs, Hr⟩
    · iframe Hinv Hcs Hy0
    imod ant_viewNow ac γa hlk hids k i hik v σ0 σd $$ [Hv] with ⟨Hv, %σ, %hσ, #Hlb⟩
    · iframe Hinv Hg Hv H0 Hd
    obtain ⟨hgσ, h0σ, hdσ, hlog, hterm⟩ := hσ
    icases Hr with (%hγ | ⟨%c', %hlow, #Htk⟩)
    · subst γc
      ihave %hyy := ghostMapElem_agree γi (ac.γ.fd i) DFrac.discard DFrac.discard y _ $$ Hy Hy0
      imodintro
      iframe Hv Hcs
      iexists σ
      iframe Hlb
      isplitr
      · ipureintro
        exact ⟨hgσ, h0σ, hlog, hterm, Nat.le_trans hdd (hdσ.2.2.2.2.2.2.2.2.2.2.1 i hid), hc62,
          by rw [hdσ.1]; exact hid⟩
      iright; iright; iright
      ipureintro
      rw [hyy]
      exact ⟨snd0, T0, prev0, pt0, ents0, lci0, rfl, rfl, hcov.1, hcov.2⟩
    · imodintro
      iframe Hv Hcs
      iexists σ
      iframe Hlb
      isplitr
      · ipureintro
        exact ⟨hgσ, h0σ, hlog, hterm, Nat.le_trans hdd (hdσ.2.2.2.2.2.2.2.2.2.2.1 i hid), hc62,
          by rw [hdσ.1]; exact hid⟩
      iright; ileft
      iexists c'
      iframe Htk
      ipureintro
      exact Nat.le_trans (Nat.le_min.mpr hcov) hlow
  · -- restored at boot: none
    iexfalso
    iapply hboot c $$ Hb

end commit

end HraftAnt
end EtcdGrove
end Perennial

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img)

/-! ## The report, with the view's flight pin lent -/

section report
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- (helper hh) **A report's acceptance with the view and its flight pin lent** (`RepAccL` with the report state's
half of the view's `flight`, given back): an append's reply reads the view's `flight` against its quarter. -/
def RepAccLF (ac : AntCtx GF) (γr : SID → GName) (i : SID) (ev : Event) (f : NodeV → NodeV) (P : IProp GF)
    (Post : NodeV → IProp GF) : Prop :=
  ∀ v : NodeV, iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i v) ∗ viewH ac.γ i v ∗
      vfH ac.γ i v.flight ∗ P) ⊢
    |={⊤}=> ∃ (toks nt : List Tok) (A : PState → Prop) (c : CpIO) (σ1 : PState),
      ⌜AccOkC ac.cfg i v (atNode (nameOf i) ev) (f v) toks nt A c.1 ∧ AStableT i v A ∧ A σ1 ∧
        CpOk (atNode (nameOf i) ev) c ∧ (f v).dur = v.dur⌝ ∗
      tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ gprot.psLb ac.γg σ1 ∗ viewH ac.γ i v ∗ vfH ac.γ i v.flight ∗
      (tokSet ac.γ nt -∗ cpOut ac.γ c -∗ Post v)

/-- (helper hh) `antV_reportL` with the view's flight pin lent to the acceptance (`RepAccLF`). -/
theorem antV_reportLF (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (f : NodeV → NodeV) (hboot : ev.e ≠ go!"boot") (P : IProp GF) (Post : NodeV → IProp GF)
    (hC : RepAccLF ac γr i ev f P Post)
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗
      (∀ (r' : Nat) (v : NodeV) (x : RegV), regF ac.γ i r' x -∗ ⌜x.2.1 = f v⌝ -∗ idleTok ac i r' (f v) -∗
        ⧗ r' -∗ armH γa i none -∗ appH ac.γ i v.applied -∗ ⌜1 ≤ (f v).dur.term ∧ (f v).dur.term < 2 ^ 63⌝ -∗
        vfH ac.γ i v.flight -∗ xvH ac.γ i (v.xfer, v.tnIn) -∗ Post v ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iunfold emitStep
  rw [show (antSCV ac γa γr k i).R r = antRV ac γa γr i r from rfl]
  iintro HR Hrc
  iunfold antRV at HR
  icases HR with ⟨%v, Hidle, Hrs, Harm, Hrole, %hann, %ht1, #Hvt, Happ, Hvf, Hxv⟩
  iunfold idleTok at Hidle
  icases Hidle with ⟨Hsl, Hview⟩
  ihave ⟨%hb, Hrs⟩ := receipt_add_one_lt r $$ [Hrc Hrs]
  · iframe Hrc Hrs
  have hle := ReceiptBoundLe.le (GF := GF) (2 ^ 62)
  have hr : r + 1 < 2 ^ 64 := by omega
  imod hC v $$ [Hrole HP Hview Hvf] with ⟨%toks, %nt, %A, %c, %σ1, %hacc, #Hts, Hcin, #Hlb, Hview, Hvf, HPost⟩
  · iframe Hrole Hvt HP Hview Hvf
    ipureintro; exact hann
  ihave Hidle : idleTok ac i r v $$ [Hsl Hview]
  · unfold idleTok; iframe
  obtain ⟨hacc, hst, hA1, hcp, hvd⟩ := hacc
  imod ant_register_syncC ac hs hL ⊤ CoPset.subseteq_top hE' k i r v (atNode (nameOf i) ev) (f v) toks nt A c
    σ1 hik hr hacc hst hboot hvd hcp rfl hA1 $$ [Hinv Hidle Hts Hcin Hg Hlb Hrdy] with ⟨Hw, Hsent⟩
  · iframe Hinv Hidle Hts Hcin Hg Hlb Hrdy
  imodintro
  isplitr
  · ipureintro; exact ⟨hr, hfit⟩
  isplitl [Hsent]
  · simp only [antSCV, antProto]
    have hn : uint.nat (W64 ((k + 1 : Nat) : Int)) = k + 1 := by word
    rw [hn, w64_succ]
    iexact Hsent
  iintro #Hok
  iunfold waitTokC at Hw
  icases Hw with ⟨Hsl, #Hreg, %hr'⟩
  imod antV_ack ac γa γr k i hik hk r ev (f v) nt c $$ [Hinv Hsl Hreg Hok] with ⟨Hidle, #Hnt, Hout⟩
  · iframe Hinv Hok
    unfold waitTokC
    iframe Hsl Hreg
    ipureintro; exact hr'
  iapply Hk $$ %(r + 1) %v %((atNode (nameOf i) ev, f v, nt, c) : RegV) Hreg [] Hidle Hrs Harm Happ [] Hvf Hxv [HPost Hout]
  · ipureintro; rfl
  · ipureintro; rw [hvd]; exact ht1
  iapply HPost $$ Hnt Hout

/-- The view's flight pin back at `none`: the report state's half and the two quarters of the request's. -/
theorem vf_close (γ : AntNames) (i : SID) (f0 fa : Option Fact) :
    vfH (GF := GF) γ i f0 ∗ vfQ γ i fa ∗ vfQ γ i fa ⊢ |={⊤}=> vfH γ i none ∗ vfH γ i none := by
  unfold vfH vfQ
  iintro ⟨H1, H2, H3⟩
  ihave Hh := (ghostVar_split_half (γ.vf i) (1 : Qp).half fa).2 $$ [H2 H3]
  · iframe H2 H3
  imod ghostVar_update_halves (none : Option Fact) (γ.vf i) f0 fa $$ H1 Hh with ⟨Ha, Hb⟩
  imodintro
  iframe Ha Hb

/-- An `rpc.reply` report fits (its kind, its source and its request's entries bounded). -/
theorem repFits_reply (sc : SinkCtx GF) (r : Nat) (kind src : Str) (rq : Req) (rs : Resp) (c : w64)
    (hn : sc.name.length ≤ 68) (hk : kind.length ≤ 16) (hp : src.length ≤ 68)
    (hq : logN rq.entries ≤ 9 + 1072 * 64) :
    repFits (repOf sc r (evReplyV kind src rq rs c)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"rpc.reply" : List w8).length ≤ 16 := by decide
  have hb : evBoundN (evReplyV kind src rq rs c) ≤ 1065 + kind.length + src.length + logN rq.entries := by
    simp only [evBoundN, evReplyV, logN, entN, List.length_nil, List.map_nil, List.sum_nil]
    omega
  omega

end report

end HraftAnt
end EtcdGrove
end Perennial

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img)

/-! ## The append's reply report -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- (helper hh, §12.6 R1-R9) **An append's reply report** (`aeRepH`), but for a failure's moved leader commit
(`sim_replyAppendFailMoved.law`); (helper hl, R7) a heartbeat-shaped success's ack is raft's (`hhb`: the deployment's
raft channel allows no unacknowledged answer, §12.6.1): FC2's bound named before the read
(raft's bound on the success answer through the commit tie); the report at the frozen view (`ant_viewImg`), by the
commit's case (`ant_repCommit`, `lateCommit_or_covered`); the flight's end (`ant_endRep`, D3's record with the bound),
the view's flight pin back at `none` (`vf_close`). -/
theorem ant_aeRep (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (hids : ac.γg.srvs = ac.ids)
    (hresp : ∀ j m ok rt, tc.rc.hk.net.resp j m ok rt = respTok ac.γ j m ok) (hns : tc.rc.hk.noSnap = true)
    (hboot : ∀ c, tc.rc.hk.commit.boot c ⊢ iprop(False)) (hn : 2 ≤ ac.γg.srvs.length)
    (htc : tc.rc.hk.net.tieC = fun j g => tieCF ac.γ j g) (hfm : sim_replyAppendFailMoved.law)
    (hhb : tc.rc.hk.net.hb = False) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ tieCF ac.γ i tc.rc.dur.ci ⊢
      aeRepH ac tc (antWa ac.γ ac.γg) := by
  have hi : i ∈ ac.ids := List.mem_of_getElem? H.hik
  have hiγ : i ∈ ac.γg.srvs := by rw [hids]; exact hi
  iintro #⟨Hinv, Hg, Hrd, Htie⟩
  unfold aeRepH aeReplyResp
  rw [H.hdone, H.hcell, H.hfR, H.hsc, hns]
  simp only [htc]
  rw [H.hi, H.hγ]
  iintro !> %rq %snd %T %prev %pt %ents %lci %ss %γi %γo %id %hsl #Hrq Hfh Hvq Htk #Hwae %rp #Hresp #Hfl #Hd #Hb Hcs Hu
  iunfold antDone at Hd
  icases Hd with ⟨%im, %hfr, #Hy⟩
  -- (FC2) the read's bound
  ihave #Hkb : (∃ kk : Nat, (⌜kk = 0⌝ ∨ cidxLb tc.rc kk) ∗
      ⌜rp.Success' = true → Nat.min lci (prev + ents.length) ≤ kk⌝) $$ []
  · icases Hb with (%hf | ⟨%g, #Hgt, #Hlb⟩)
    · iexists 0
      isplitr
      · ileft; ipureintro; rfl
      ipureintro; intro h; rw [hf] at h; cases h
    · ihave %hge := dghostVar_agree (ac.γ.tci i) (some g) DFrac.discard (some tc.rc.dur.ci) DFrac.discard $$ [Hgt] [Htie]
      · unfold tieCF; iexact Hgt
      · unfold tieCF; iexact Htie
      have hg : g = tc.rc.dur.ci := Option.some.inj hge
      subst hg
      iexists (Nat.min lci (prev + ents.length))
      isplitr
      · iright; iexact Hlb
      ipureintro; intro _; exact Nat.le_refl _
  icases Hkb with ⟨%kk, #Hkk, %hkk⟩
  imodintro
  iexists kk
  isplitr
  · iexact Hkk
  iintro %c #Hc %hkc %r
  ihave #Hw' := Hwae
  iunfold antWaAe at Hw'
  icases Hw' with ⟨#Hlt, #Hli, #Hpv, %hne⟩
  -- the request's and the response's facts, before the report
  iapply emitStep_preI _ _ _ _
    iprop(⌜logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * 64 ∧ gprot.AeBnd T prev pt ents lci ∧
      (uint.nat rq.Term' = T ∧ uint.nat rq.PrevLogEntry' = prev ∧ uint.nat rq.PrevLogTerm' = pt ∧
        uint.nat rq.LeaderCommitIndex' = lci) ∧ uint.nat rp.Term' < 2 ^ 63 ∧ uint.nat c < 2 ^ 62⌝)
  isplitl []
  · imod aeReq_len ac H.hsz rq snd T prev pt ents lci ss $$ [Hg Hrq] with %h2
    · iframe Hg Hrq
    ihave #Hrq' := Hrq
    iunfold aeReq at Hrq'
    icases Hrq' with ⟨%h4, -, -, -, #Hv, -⟩
    imod gprot.aeValid_get ac.γg ⊤ CoPset.subseteq_top T prev pt ents lci $$ [Hg Hv] with ⟨%σ1, %hσ, -⟩
    · iframe Hg Hv
    ihave #Hrp' := Hresp
    iunfold aeResp at Hrp'
    icases Hrp' with ⟨#Hto, -⟩
    imod gprot.termOk_lt ac.γg ⊤ (fun _ _ => CoPset.mem_full) (uint.nat rp.Term') $$ [Hg Hto] with %h3
    · iframe Hg Hto
    ihave #Hdc : (⌜uint.nat c = 0⌝ ∨ gprot.durLb ac.γg i (uint.nat c)) $$ []
    · iunfold cidxProv at Hc
      icases Hc with (%h | ⟨#Hd, -⟩)
      · ileft; ipureintro; exact h
      · iright; iexact Hd
    imod dur_facts ac.γg i hiγ (uint.nat c) $$ [Hg Hdc] with ⟨%σd, %hσd, -⟩
    · iframe Hg Hdc
    imodintro; ipureintro; exact ⟨h2, hσ.2.2, h4, by omega, hσd.2.2.1⟩
  iintro %hpre
  obtain ⟨h2, hbnd, hf, hrt, hc62⟩ := hpre
  have hfit := repFits_reply (antSCV ac γa γr k i) (r + 1) go!"append" (nameV snd) (aeReqV rq ents) (aeRespV rp) c
    (antSCV_name ac H.hsz γa γr k i H.hik) (by decide) (by have := nameV_len snd; omega) h2
  have hev : evReplyV go!"append" (nameV snd) (aeReqV rq ents) (aeRespV rp) c =
      evReply go!"append" (nameOf snd) (aeReqOf T prev pt ents lci) (aeRespOf (uint.nat rp.Term') rp.Success')
        (uint.nat c) := by
    rw [aeReqV_eq rq ents T prev pt lci hf hbnd, aeRespV_eq rp hrt]
    unfold evReplyV evReply
    rw [sint_nat c (by omega)]
    rfl
  rw [hev] at hfit ⊢
  simp only [respFreshImg] at hfr
  obtain ⟨hrtim, hok⟩ := hfr
  cases hs : rp.Success'
  · -- a failure (R8, R9)
    rw [hs] at hfit
    have hC : RepAccLF ac γr i (evReply go!"append" (nameOf snd) (aeReqOf T prev pt ents lci)
        (aeRespOf (uint.nat rp.Term') false) (uint.nat c)) (fun v => { v with flight := none })
        iprop(cellH ac.γ i (some γi) ∗ vfQ ac.γ i (some (aeFact snd i T prev pt ents lci)) ∗ cpTk ac.γ (i, aeFact snd i T prev pt ents lci, id) ∗ antInv ac ∗
          gprot.Inv ac.γg ∗
          γi ↪[ac.γ.fd i]□ ((NetMsg.ae snd T prev pt ents lci, false, uint.nat rp.Term', im) : NetMsg × Bool × Nat × Img) ∗
          cidxProv ac.γg tc.rc i (uint.nat c) ∗ tokF ac.γ (.ready (nameOf i)))
        (fun v => iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i { v with flight := none }) ∗
          cellH ac.γ i (some γi) ∗ vfQ ac.γ i (some (aeFact snd i T prev pt ents lci)))) := by
      intro v
      iintro ⟨%hann, Hrole, #Hvt, Hv, Hvf, Hcs, Hvq, Htk, #Hinv, #Hg, #Hy, #Hc, #Hrd⟩
      imod ant_viewImg ac γa H.hlk k i H.hik v γi _ $$ [Hv Hcs] with ⟨Hv, Hcs, %hfz⟩
      · iframe Hinv Hv Hcs Hy
      simp only at hfz
      imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ0, -, #H0⟩
      imod ant_repCommit ac γa H.hlk hids k i H.hik tc.rc hresp hns hboot hn H.hdone v γi _ (uint.nat c) σ0
        $$ [Hv Hcs] with ⟨Hv, Hcs, %σ, %hσ, #Hlb, Hw⟩
      · iframe Hinv Hg H0 Hc Hv Hcs Hy
      obtain ⟨hgσ, h0σ, hlog, hterm, hdur, -, hiσ⟩ := hσ
      have hcur : v.cur = v.dur := NodeV.cur_none hann
      ihave #Hwy : (∃ w : RWhy, ⌜w.V v (uint.nat c) ∧ w.A i (uint.nat c) σ⌝ ∗ tokSet ac.γ (w.toks i)) $$ [Hw]
      · icases Hw with (%h0 | ⟨%c', %hc', #Htk'⟩ | ⟨%T', %Q, %hQ, #Hts, -⟩ | %hown)
        · iexists RWhy.zr
          isplitr
          · ipureintro; exact ⟨h0, trivial⟩
          simp only [RWhy.toks]
          iapply tokSet_nil
        · iexists RWhy.tok c'
          isplitr
          · ipureintro; exact ⟨hc', trivial⟩
          simp only [RWhy.toks]
          iapply tokSet_one; iexact Htk'
        · iexists RWhy.led T' Q
          isplitr
          · ipureintro; exact ⟨⟨hQ.1, by rw [hcur]; omega⟩, hQ.2.1⟩
          simp only [RWhy.toks]
          iexact Hts
        · exfalso
          obtain ⟨_, _, _, _, _, _, -, h1, -⟩ := hown
          simp at h1
      icases Hwy with ⟨%w, %hwV, #Hwt⟩
      imodintro
      iexists (Tok.ready (nameOf i) :: w.toks i), [],
        (fun σ => i ∈ σ.srvs ∧ uint.nat c ≤ (σ.srv i).dur.1 ∧ w.A i (uint.nat c) σ),
        ((some (i, aeFact snd i T prev pt ents lci, id), false, none) : CpIO), σ
      isplitr
      · ipureintro
        exact ⟨(accOk_replyAppendFailW simLaws.replyAppendFail hfm ac.cfg i snd v T prev pt ents lci
            (uint.nat rp.Term') (uint.nat c) w (by rw [hcur]; omega) hwV.1).c _,
          aStable_failW i v (uint.nat c) w, ⟨hiσ, hdur, hwV.2⟩,
          cpOk_reply id (repliesAE_reply i snd T prev pt ents lci _ _), rfl⟩
      isplitr
      · iapply tokSet_cons; iframe Hrd; iexact Hwt
      isplitl [Htk]
      · simp only [cpTkO]; iexact Htk
      iframe Hlb Hv Hvf
      iintro - -
      dsimp only
      iframe Hrole Hcs Hvq
      isplitr
      · ipureintro; exact hann
      iapply (show tokSet (GF := GF) ac.γ (viewToks i v) ⊢ tokSet ac.γ (viewToks i { v with flight := none })
        from .rfl)
      iexact Hvt
    iapply antV_reportLF ac simLaws.sync H.hL H.hE' γa γr k i H.hik H.hk _ (fun v => { v with flight := none })
      (by show go!"rpc.reply" ≠ go!"boot"; decide) _ _ hC r hfit
    iframe Hinv Hg Hrd Hcs Hvq Htk Hy Hc
    iintro %r' %v %x - - Hidle Hrs Harm Happ %ht1 Hvf Hxv ⟨%hann, Hrole, #Hvt, Hcs, Hvq⟩
    imod ant_endRep ac γa H.hlk i hi γi
      ((NetMsg.ae snd T prev pt ents lci, false, uint.nat rp.Term', im) : NetMsg × Bool × Nat × Img)
      ((uint.nat c), none) (fun h => by obtain ⟨h1, -⟩ := h; simp at h1)
      $$ [Hcs Hu] with ⟨Hcn, -, Hvp⟩
    · iframe Hinv Hy Hcs Hu
      simp only [repB]; itrivial
    iunfold vfP at Hvp
    icases Hvp with ⟨Hvq2, -, -⟩
    imod vf_close ac.γ i v.flight (some (aeFact snd i T prev pt ents lci)) $$ [Hvf Hvq Hvq2] with ⟨Hv1, Hv2⟩
    · iframe Hvf Hvq Hvq2
    imodintro
    rw [antSCV_R]
    isplitl [Hidle Hrs Harm Happ Hrole Hv1 Hxv]
    · iunfold antRV
      iexists { v with flight := none }
      iframe Hidle Hrs Harm Hrole Happ Hv1 Hvt Hxv
      isplitr
      · ipureintro; exact hann
      ipureintro; exact ht1
    isplitr
    · simp only [antWa, antWaResp, respTok]; itrivial
    isplitr
    · iapply aeResp_hb_mono _ _ _ _ _ _ _ _ (fun (h : _ ∧ isHb prev ents lci) => ⟨trivial, h.2⟩); iexact Hresp
    isplitr
    · simp only [antWa]; iexact Hfl
    isplitr
    · ileft; ipureintro; rfl
    iframe Hfh Hcn
    iexists none; iexact Hv2
  · -- a success (R1-R7)
    rw [hs] at hfit hkk
    obtain ⟨hrtT, hpm, hmu⟩ := hok hs
    rw [hrtT] at hfit hrtim
    rw [hrtT]
    have hkc' : Nat.min lci (prev + ents.length) ≤ uint.nat c := Nat.le_trans (hkk rfl) hkc
    have hC : RepAccLF ac γr i (evReply go!"append" (nameOf snd) (aeReqOf T prev pt ents lci)
        (aeRespOf T true) (uint.nat c)) (fun v => { v with flight := none })
        iprop(cellH ac.γ i (some γi) ∗ vfQ ac.γ i (some (aeFact snd i T prev pt ents lci)) ∗ cpTk ac.γ (i, aeFact snd i T prev pt ents lci, id) ∗ antInv ac ∗
          gprot.Inv ac.γg ∗
          γi ↪[ac.γ.fd i]□ ((NetMsg.ae snd T prev pt ents lci, true, T, im) : NetMsg × Bool × Nat × Img) ∗
          cidxProv ac.γg tc.rc i (uint.nat c) ∗ tokF ac.γ (.ready (nameOf i)) ∗
          aeResp ac.γg rp i T (prev + ents.length) ((raftAnn tc.rc.hk i).hb ∧ isHb prev ents lci) ss ∗ aeReq ac.γg rq snd T prev pt ents lci ss ∗
          tokF ac.γ (.leader (nameOf snd) (T : Int)) ∗ gprot.leaderIs ac.γg T snd ∗ aePrev ac.γg true i T prev ents lci)
        (fun v => iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i { v with flight := none }) ∗
          cellH ac.γ i (some γi) ∗ vfQ ac.γ i (some (aeFact snd i T prev pt ents lci)) ∗
          tokF ac.γ (.fact (ackFactOf i snd T (prev + ents.length))) ∗
          tokF ac.γ (.cidx (nameOf i) (uint.nat c : Int)) ∗ tokF ac.γ (.reci (T : Int) (uint.nat c : Int)))) := by
      intro v
      iintro ⟨%hann, Hrole, #Hvt, Hv, Hvf, Hcs, Hvq, Htk, #Hinv, #Hg, #Hy, #Hc, #Hrd, #Hresp, #Hrq, #Hlt, #Hli,
        #Hpv⟩
      iunfold vfH at Hvf
      iunfold vfQ at Hvq
      ihave %hfl := ghostVar_agree _ _ _ _ _ $$ Hvf Hvq
      ihave Hvf : vfH ac.γ i v.flight $$ [Hvf]
      · unfold vfH; iexact Hvf
      ihave Hvq : vfQ ac.γ i (some (aeFact snd i T prev pt ents lci)) $$ [Hvq]
      · unfold vfQ; iexact Hvq
      imod ant_viewImg ac γa H.hlk k i H.hik v γi _ $$ [Hv Hcs] with ⟨Hv, Hcs, %hfz⟩
      · iframe Hinv Hv Hcs Hy
      simp only at hfz
      have hvT : v.dur.term = T := by rw [hfz.1]; exact hrtim.symm
      -- the replier's ack (helper hl, R7: raft's channel allows no unacknowledged success, `hhb`)
      ihave Hak : (|={⊤}=> gprot.ackIs ac.γg i T (prev + ents.length)) $$ []
      · ihave #Hrp' := Hresp
        iunfold aeResp at Hrp'
        icases Hrp' with ⟨-, (%hf' | ⟨(%hhb' | #Hak), -⟩), -⟩
        · rw [hs] at hf'; cases hf'
        · exfalso
          have h1 : tc.rc.hk.net.hb := hhb'.1
          rw [hhb] at h1
          exact h1
        · imodintro; iexact Hak
      imod Hak with #Hak
      ihave #Hrq' := Hrq
      iunfold aeReq at Hrq'
      icases Hrq' with ⟨-, -, -, -, #Hv0, -⟩
      ihave #Hdc : (⌜uint.nat c = 0⌝ ∨ gprot.durLb ac.γg i (uint.nat c)) $$ []
      · iunfold cidxProv at Hc
        icases Hc with (%h | ⟨#Hd, -⟩)
        · ileft; ipureintro; exact h
        · iright; iexact Hd
      imod ae_reply_facts ac.γg i snd hiγ T prev pt ents lci (prev + ents.length) (uint.nat c) true
        $$ [Hg Hv0 Hli Hdc] with ⟨%σa, %hσa, #Ha⟩
      · iframe Hg Hv0 Hli Hdc
        iright; iexact Hak
      obtain ⟨-, haeA, hlA, hackA, -, -, -⟩ := hσa
      imod ant_repCommit ac γa H.hlk hids k i H.hik tc.rc hresp hns hboot hn H.hdone v γi _ (uint.nat c) σa
        $$ [Hv Hcs] with ⟨Hv, Hcs, %σ, %hσ, #Hlb, Hw⟩
      · iframe Hinv Hg Ha Hc Hv Hcs Hy
      obtain ⟨hgσ, haσ, hlog, hterm, hdur, -, hiσ⟩ := hσ
      ihave #Hpv' : aePrev ac.γg tc.rc.hk.noSnap i T prev ents lci $$ []
      · rw [hns]; iexact Hpv
      ihave Hwy : (|={⊤}=> ∃ w : SWhy, ⌜w.V v (uint.nat c) lci (prev + ents.length) ∧ w.cw.A i (uint.nat c) σ⌝ ∗
          tokSet ac.γ (w.toks i)) $$ [Hw]
      · icases Hw with (%h0 | ⟨%c', %hc', #Htk'⟩ | ⟨%T', %Q, %hQ, #Hts, #Hld⟩ | %hown)
        · imodintro
          iexists SWhy.fol
          isplitr
          · ipureintro; exact ⟨⟨by omega, by omega⟩, trivial⟩
          simp only [SWhy.toks]
          iapply tokSet_nil
        · imodintro
          iexists SWhy.tok c'
          isplitr
          · ipureintro; exact ⟨hc', trivial⟩
          simp only [SWhy.toks]
          iapply tokSet_one; iexact Htk'
        · have hT : T' ≤ T := by have := hQ.2.2; omega
          ihave Hlc := lateCommit_or_covered ac.γg tc.rc i snd T T' (uint.nat c) prev ents lci hns hT hne
            $$ [Hld Hli Hpv']
          · iframe Hld Hli Hpv'
          imod (fupd_mask_mono (E1 := (↑gprot.gprotN : CoPset)) (E2 := ⊤) (by simp)) $$ Hlc with %hlc
          imodintro
          rcases hlc with hlt | hcov
          · iexists SWhy.led T' Q
            isplitr
            · ipureintro; exact ⟨⟨hQ.1, hlt, by omega⟩, hQ.2.1⟩
            simp only [SWhy.toks]
            iexact Hts
          · iexists SWhy.fol
            isplitr
            · ipureintro; exact ⟨hcov, trivial⟩
            simp only [SWhy.toks]
            iapply tokSet_nil
        · obtain ⟨snd0, T0, prev0, pt0, ents0, lci0, hy1, -, hc1, hc2⟩ := hown
          simp only at hy1
          cases hy1
          imodintro
          iexists SWhy.fol
          isplitr
          · ipureintro; exact ⟨⟨hc1, hc2⟩, trivial⟩
          simp only [SWhy.toks]
          iapply tokSet_nil
      imod Hwy with ⟨%w, %hwV, #Hwt⟩
      have hAe : AEok σ T prev pt ents lci := AEok_growsH haσ haeA
      have hA : ReplyOkA i snd v prev pt ents lci (uint.nat c) w.cw σ := by
        refine ⟨hiσ, ?_, ?_, ?_, ?_, hdur, hwV.2⟩
        · rw [hvT]; exact haσ.2.2.1 T snd hlA
        · rw [hvT]; exact haσ.2.2.2.2.2.2.1 i T _ (hackA rfl)
        · rw [hvT]; exact hAe
        · rw [hvT, hlog]
          exact ae_agreeT σ hgσ.1 i hiσ T prev pt ents lci hAe (by rw [← hlog, hfz.2.1]; exact hpm)
            (by rw [← hlog, hfz.2.1]; exact hmu)
      have hacc := accOk_replyAppendOkW simLaws.replyAppendOk ac.cfg i snd v prev pt ents lci (uint.nat c) w hann
        (by rw [hvT]; exact hfl) hwV.1
      rw [hvT] at hacc
      imodintro
      iexists (Tok.ready (nameOf i) :: Tok.leader (nameOf snd) T :: w.toks i),
        [Tok.fact (ackFactOf i snd T (prev + ents.length)), Tok.cidx (nameOf i) (uint.nat c), Tok.reci T (uint.nat c)],
        ReplyOkA i snd v prev pt ents lci (uint.nat c) w.cw, ((some (i, aeFact snd i T prev pt ents lci, id), false, none) : CpIO), σ
      isplitr
      · ipureintro
        exact ⟨hacc.c _, aStable_replyOk i snd v prev pt ents lci (uint.nat c) w.cw, hA,
          cpOk_reply id (repliesAE_reply i snd T prev pt ents lci _ _), rfl⟩
      isplitr
      · iapply tokSet_cons; iframe Hrd; iapply tokSet_cons; iframe Hlt; iexact Hwt
      isplitl [Htk]
      · simp only [cpTkO]; iexact Htk
      iframe Hlb Hv Hvf
      iintro #Hnt -
      dsimp only
      iframe Hrole Hcs Hvq
      isplitr
      · ipureintro; exact hann
      isplitr
      · iapply (show tokSet (GF := GF) ac.γ (viewToks i v) ⊢ tokSet ac.γ (viewToks i { v with flight := none })
          from .rfl)
        iexact Hvt
      iunfold tokSet at Hnt
      isplitr
      · iapply Hnt; ipureintro; simp
      isplitr
      · iapply Hnt; ipureintro; simp
      iapply Hnt; ipureintro; simp
    iapply antV_reportLF ac simLaws.sync H.hL H.hE' γa γr k i H.hik H.hk _ (fun v => { v with flight := none })
      (by show go!"rpc.reply" ≠ go!"boot"; decide) _ _ hC r hfit
    iframe Hinv Hg Hrd Hcs Hvq Htk Hy Hc Hresp Hrq Hlt Hli Hpv
    iintro %r' %v %x - - Hidle Hrs Harm Happ %ht1 Hvf Hxv ⟨%hann, Hrole, #Hvt, Hcs, Hvq, #Hak, #Hci, #Hre⟩
    imod ant_endRep ac γa H.hlk i hi γi
      ((NetMsg.ae snd T prev pt ents lci, true, T, im) : NetMsg × Bool × Nat × Img)
      ((uint.nat c), some T) (fun _ => ⟨rfl, hkc'⟩) $$ [Hcs Hu] with ⟨Hcn, -, Hvp⟩
    · iframe Hinv Hy Hcs Hu
      simp only [repB]
      iframe Hci Hre
    iunfold vfP at Hvp
    icases Hvp with ⟨Hvq2, -, -⟩
    imod vf_close ac.γ i v.flight (some (aeFact snd i T prev pt ents lci)) $$ [Hvf Hvq Hvq2] with ⟨Hv1, Hv2⟩
    · iframe Hvf Hvq Hvq2
    imodintro
    rw [antSCV_R]
    isplitl [Hidle Hrs Harm Happ Hrole Hv1 Hxv]
    · iunfold antRV
      iexists { v with flight := none }
      iframe Hidle Hrs Harm Hrole Happ Hv1 Hvt Hxv
      isplitr
      · ipureintro; exact hann
      ipureintro; exact ht1
    isplitr
    · simp only [antWa, antWaResp, respTok]; iexact Hak
    isplitr
    · iapply aeResp_hb_mono _ _ _ _ _ _ _ _ (fun (h : _ ∧ isHb prev ents lci) => ⟨trivial, h.2⟩); iexact Hresp
    isplitr
    · simp only [antWa]; iexact Hfl
    isplitr
    · icases Hb with (%hf' | ⟨%g, -, #Hlb⟩)
      · cases hf'
      iright
      iexists g
      simp only [antWa]
      isplitr
      · itrivial
      iexact Hlb
    iframe Hfh Hcn
    iexists none; iexact Hv2

/-! ## The vote's reply report -/

/-- (helper hh) A vote reply's grant in a lower bound of raft's state (`voteIs`). -/
theorem vote_facts (γ : GNames) (i c : SID) (T : Nat) (g : Bool) :
    gprot.Inv (GF := GF) γ ∗ (⌜g = false⌝ ∨ gprot.voteIs γ i T c) ⊢
    |={⊤}=> ∃ σ : PState, ⌜gprot.GInv γ σ ∧ (g = true → ∃ L b, σ.votes i T = some (c, L, b))⌝ ∗ gprot.psLb γ σ := by
  apply gprot.Inv_read γ ⊤ CoPset.subseteq_top
  intro σ
  iintro ⟨Hb, #Hv⟩
  ihave ⟨Hb, #Hlb⟩ := gprot.InvBody_psLb γ σ $$ Hb
  unfold gprot.InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave Hh2 : (gprot.HistG γ σ ∗ ⌜g = true → ∃ L b, σ.votes i T = some (c, L, b)⌝) $$ [Hh]
  · icases Hv with (%h | #Hv)
    · iframe Hh; ipureintro; intro h'; rw [h] at h'; cases h'
    · ihave ⟨Hh, %hv⟩ := gprot.H_vote_lookup γ σ i T c $$ [Hh Hv]
      · iframe Hh Hv
      iframe Hh; ipureintro; exact fun _ => hv
  icases Hh2 with ⟨Hh, %hv⟩
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro; exact ⟨hg, hv⟩

/-- No ticket fits a reply that is no append's. -/
theorem cpOk_replyNoAE {ev : Event} (hk : ev.kind ≠ go!"snapshot") (hs : ev.e ≠ go!"rpc.send")
    (ha : ev.kind ≠ go!"append") : CpOk ev cpNone :=
  ⟨hk, fun _ _ => ⟨fun h => absurd h.1 hs, fun h => by cases h⟩, fun _ _ h => absurd h.2.1 ha⟩

theorem aStable_voteW (i c : SID) (v : NodeV) (T cm : Nat) (g : Bool) (w : RWhy) :
    AStableT i v (fun σ => i ∈ σ.srvs ∧ c ∈ σ.srvs ∧ cm ≤ (σ.srv i).dur.1 ∧ w.A i cm σ ∧
      (g = true → ∃ L b, σ.votes i T = some (c, L, b))) := by
  intro σ σ' h hg _ _
  have hg' := hg
  obtain ⟨hs, _, _, _, _, hvg, _, _, _, _, hdur, _⟩ := hg
  obtain ⟨hi, hc, hcd, hwA, hv⟩ := h
  refine ⟨by rw [hs]; exact hi, by rw [hs]; exact hc, Nat.le_trans hcd (hdur i hi), w.A_growsH hwA hg', fun e => ?_⟩
  obtain ⟨L, b, hvb⟩ := hv e
  exact ⟨L, b, hvg _ _ _ hvb⟩

/-- (helper hh, §12.6 R10) **A vote's reply report** (`rvRepH`): at the frozen view (`ant_viewImg`), a grant's vote
token from the view's (its stores: the vote of the request's term for its candidate, `respFreshImg`), the commit's case
(`ant_repCommit`; this flight's follower commit refuted: the record is a vote's), the report kept (`antV_reportKeepL`),
the flight's end (`ant_endRep`). -/
theorem ant_rvRep (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (hids : ac.γg.srvs = ac.ids)
    (hresp : ∀ j m ok rt, tc.rc.hk.net.resp j m ok rt = respTok ac.γ j m ok) (hns : tc.rc.hk.noSnap = true)
    (hboot : ∀ c, tc.rc.hk.commit.boot c ⊢ iprop(False)) (hn : 2 ≤ ac.γg.srvs.length)
    (hnn : ∀ j ∈ ac.γg.srvs, j ≠ []) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢ rvRepH ac tc (antWa ac.γ ac.γg) := by
  have hi : i ∈ ac.ids := List.mem_of_getElem? H.hik
  iintro #⟨Hinv, Hg, Hrd⟩
  unfold rvRepH rvReplyResp
  rw [H.hdone, H.hcell, H.hfR, H.hsc]
  dsimp only
  rw [H.hi, H.hγ]
  iintro !> %rq %c0 %T %li %lt %γi %γo %hli #Hrq Hfh Hvf %rp #Hresp #Hd Hcs Hu %c #Hc %r
  iunfold antDone at Hd
  icases Hd with ⟨%im, %hfr, #Hy⟩
  ihave #Hrq' := Hrq
  iunfold rvReq at Hrq'
  icases Hrq' with ⟨%hfld, -, -, #Hci⟩
  obtain ⟨hf1, hf2, hf3⟩ := hfld
  iapply emitStep_preI _ _ _ _
    iprop(⌜T < 2 ^ 62 ∧ lt < T ∧ 1 ≤ T ∧ c0 ∈ ac.γg.srvs ∧ uint.nat rp.Term' < 2 ^ 63 ∧ uint.nat c < 2 ^ 62⌝)
  isplitl []
  · imod gprot.candIs_lt ac.γg ⊤ CoPset.subseteq_top c0 T li lt $$ [Hg Hci] with %h1
    · iframe Hg Hci
    imod gprot.candIs_pos ac.γg ⊤ CoPset.subseteq_top c0 T li lt $$ [Hg Hci] with %h2
    · iframe Hg Hci
    imod gprot.candIs_srv ac.γg ⊤ CoPset.subseteq_top c0 T li lt $$ [Hg Hci] with %h3
    · iframe Hg Hci
    ihave #Hrp' := Hresp
    iunfold rvResp at Hrp'
    icases Hrp' with ⟨#Hto, -⟩
    imod gprot.termOk_lt ac.γg ⊤ (fun _ _ => CoPset.mem_full) (uint.nat rp.Term') $$ [Hg Hto] with %h4
    · iframe Hg Hto
    ihave #Hdc : (⌜uint.nat c = 0⌝ ∨ gprot.durLb ac.γg i (uint.nat c)) $$ []
    · iunfold cidxProv at Hc
      icases Hc with (%h | ⟨#Hd, -⟩)
      · ileft; ipureintro; exact h
      · iright; iexact Hd
    imod dur_facts ac.γg i (by rw [hids]; exact hi) (uint.nat c) $$ [Hg Hdc] with ⟨%σd, %hσd, -⟩
    · iframe Hg Hdc
    imodintro; ipureintro; exact ⟨h1.1, h1.2, h2, h3, by omega, hσd.2.2.1⟩
  iintro %hpre
  obtain ⟨hT62, hlt, hT1, hc0, hrt, hc62⟩ := hpre
  have hfit := repFits_reply (antSCV ac γa γr k i) (r + 1) go!"vote" (nameV c0) (rvReqV rq)
    (voteRespV rp.Term' rp.Granted') c (antSCV_name ac H.hsz γa γr k i H.hik) (by decide)
    (by have := nameV_len c0; have := H.hsz.1 c0 hc0; omega) (by simp [rvReqV, logN])
  have hev : evReplyV go!"vote" (nameV c0) (rvReqV rq) (voteRespV rp.Term' rp.Granted') c =
      evReply go!"vote" (nameOf c0) (rvReqOf T li lt) (rvRespOf (uint.nat rp.Term') rp.Granted') (uint.nat c) := by
    rw [rvReqV_eq rq (by omega) (by omega) (by omega), voteRespV_eq _ _ hrt, hf1, hf2, hf3]
    unfold evReplyV evReply
    rw [sint_nat c (by omega)]
    rfl
  rw [hev] at hfit ⊢
  simp only [respFreshImg] at hfr
  obtain ⟨hrtim, hok⟩ := hfr
  have hC : RepAccL ac γr i (evReply go!"vote" (nameOf c0) (rvReqOf T li lt) (rvRespOf (uint.nat rp.Term') rp.Granted')
      (uint.nat c)) (fun v => v)
      iprop(cellH ac.γ i (some γi) ∗ antInv ac ∗ gprot.Inv ac.γg ∗
        γi ↪[ac.γ.fd i]□ ((NetMsg.rv c0 T li lt, rp.Granted', uint.nat rp.Term', im) : NetMsg × Bool × Nat × Img) ∗
        cidxProv ac.γg tc.rc i (uint.nat c) ∗ tokF ac.γ (.ready (nameOf i)) ∗ rvResp ac.γg rp i c0 T)
      (fun v => iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i v) ∗
        cellH ac.γ i (some γi) ∗
        tokSet ac.γ ((if rp.Granted' then [Tok.fact (grantFactOf i c0 T)] else []) ++
          [Tok.term (nameOf i) (uint.nat rp.Term')]))) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Hv, Hcs, #Hinv, #Hg, #Hy, #Hc, #Hrd, #Hresp⟩
    imod ant_viewImg ac γa H.hlk k i H.hik v γi _ $$ [Hv Hcs] with ⟨Hv, Hcs, %hfz⟩
    · iframe Hinv Hv Hcs Hy
    simp only at hfz
    obtain ⟨hz1, -, hz3, hz4⟩ := hfz
    ihave #Hvo : (⌜rp.Granted' = false⌝ ∨ gprot.voteIs ac.γg i T c0) $$ []
    · iunfold rvResp at Hresp
      icases Hresp with ⟨-, (%h | #Hvi), -⟩
      · ileft; ipureintro; exact h
      · iright; iexact Hvi
    imod vote_facts ac.γg i c0 T rp.Granted' $$ [Hg Hvo] with ⟨%σa, %hσa, #Ha⟩
    · iframe Hg Hvo
    imod ant_repCommit ac γa H.hlk hids k i H.hik tc.rc hresp hns hboot hn H.hdone v γi _ (uint.nat c) σa
      $$ [Hv Hcs] with ⟨Hv, Hcs, %σ, %hσ, #Hlb, Hw⟩
    · iframe Hinv Hg Ha Hc Hv Hcs Hy
    obtain ⟨hgσ, haσ, hlog, hterm, hdur, -, hiσ⟩ := hσ
    have hcur : v.cur = v.dur := NodeV.cur_none hann
    ihave #Hwy : (∃ w : RWhy, ⌜w.V v (uint.nat c) ∧ w.A i (uint.nat c) σ⌝ ∗ tokSet ac.γ (w.toks i)) $$ [Hw]
    · icases Hw with (%h0 | ⟨%c', %hc', #Htk'⟩ | ⟨%T', %Q, %hQ, #Hts, -⟩ | %hown)
      · iexists RWhy.zr
        isplitr
        · ipureintro; exact ⟨h0, trivial⟩
        simp only [RWhy.toks]
        iapply tokSet_nil
      · iexists RWhy.tok c'
        isplitr
        · ipureintro; exact ⟨hc', trivial⟩
        simp only [RWhy.toks]
        iapply tokSet_one; iexact Htk'
      · iexists RWhy.led T' Q
        isplitr
        · ipureintro; exact ⟨⟨hQ.1, by rw [hcur]; omega⟩, hQ.2.1⟩
        simp only [RWhy.toks]
        iexact Hts
      · exfalso
        obtain ⟨_, _, _, _, _, _, h1, -⟩ := hown
        simp at h1
    icases Hwy with ⟨%w, %hwV, #Hwt⟩
    -- a grant's vote token, the view's
    ihave #Hvk : tokSet ac.γ (if rp.Granted' then [Tok.vote (nameOf i) T (nameOf c0)] else []) $$ []
    · cases hg : rp.Granted'
      · simp only [Bool.false_eq_true, ite_false]
        iapply tokSet_nil
      · obtain ⟨hrT, hvT, hsc⟩ := hok hg
        have hsc' : im.sc = c0 := hsc.resolve_left (by omega)
        have hmem : ∀ t ∈ [Tok.vote (nameOf i) (T : Int) (nameOf c0)], t ∈ viewToks i v := by
          intro t ht
          simp only [List.mem_singleton] at ht
          subst ht
          unfold viewToks
          have hc1 : v.dur.vterm = v.dur.term ∧ 0 < v.dur.term ∧ v.dur.vcand ≠ [] :=
            ⟨by omega, by omega, by rw [hz4, hsc']; exact hnn c0 hc0⟩
          rw [if_pos hc1]
          have e1 : v.dur.term = T := by omega
          have e2 : v.dur.vcand = c0 := by rw [hz4, hsc']
          rw [e1, e2]
          simp
        simp only [ite_true]
        iapply tokSet_sub ac.γ (viewToks i v) _ hmem
        iexact Hvt
    have hrtv : uint.nat rp.Term' ≤ v.dur.term := by omega
    imodintro
    iexists (Tok.ready (nameOf i) :: ((if rp.Granted' then [Tok.vote (nameOf i) T (nameOf c0)] else []) ++ w.toks i)),
      ((if rp.Granted' then [Tok.fact (grantFactOf i c0 T)] else []) ++ [Tok.term (nameOf i) (uint.nat rp.Term')]),
      (fun σ => i ∈ σ.srvs ∧ c0 ∈ σ.srvs ∧ uint.nat c ≤ (σ.srv i).dur.1 ∧ w.A i (uint.nat c) σ ∧
        (rp.Granted' = true → ∃ L b, σ.votes i T = some (c0, L, b))), cpNone, σ
    isplitr
    · ipureintro
      refine ⟨(accOk_replyVoteW simLaws.replyVoteMoved simLaws.replyVote ac.cfg i c0 v T li lt (uint.nat rp.Term')
          (uint.nat c) rp.Granted' w hann hrtv hwV.1).c _, aStable_voteW i c0 v T (uint.nat c) rp.Granted' w,
        ⟨hiσ, by rw [hgσ.2.1]; exact hc0, hdur, hwV.2, fun e => ?_⟩,
        cpOk_replyNoAE (by show (go!"vote" : Str) ≠ go!"snapshot"; decide)
          (by show (go!"rpc.reply" : Str) ≠ go!"rpc.send"; decide) (by show (go!"vote" : Str) ≠ go!"append"; decide),
        rfl⟩
      obtain ⟨L, b, hv⟩ := hσa.2 e
      exact ⟨L, b, haσ.2.2.2.2.2.1 _ _ _ hv⟩
    isplitr
    · iapply tokSet_cons; iframe Hrd; iapply tokSet_app; iframe Hvk Hwt
    isplitr
    · simp only [cpNone, cpTkO]; itrivial
    iframe Hlb Hv
    iintro #Hnt -
    dsimp only
    iframe Hrole Hcs Hvt Hnt
    ipureintro; exact hann
  iapply antV_reportKeepL ac simLaws.sync H.hL H.hE' γa γr k i H.hik H.hk _ (fun v => v)
    (by show go!"rpc.reply" ≠ go!"boot"; decide) _
    iprop(cellH ac.γ i (some γi) ∗
      tokSet ac.γ ((if rp.Granted' then [Tok.fact (grantFactOf i c0 T)] else []) ++
        [Tok.term (nameOf i) (uint.nat rp.Term')])) hC r hfit
  iframe Hinv Hg Hrd Hcs Hy Hc Hresp
  iintro %r' HR ⟨Hcs, #Hnt⟩
  imod ant_endRep ac γa H.hlk i hi γi
    ((NetMsg.rv c0 T li lt, rp.Granted', uint.nat rp.Term', im) : NetMsg × Bool × Nat × Img)
    ((uint.nat c), none) (fun h => by obtain ⟨-, _, _, _, _, _, _, h⟩ := h; cases h) $$ [Hcs Hu] with ⟨Hcn, -, -⟩
  · iframe Hinv Hy Hcs Hu
    simp only [repB]; itrivial
  imodintro
  rw [antSCV_R]
  iframe HR Hfh Hcn
  isplitr
  · simp only [antWa, antWaResp]
    iunfold tokSet at Hnt
    isplitr
    · iapply Hnt; ipureintro; simp
    cases hg : rp.Granted'
    · simp only [respTok]; itrivial
    · simp only [respTok]; iapply Hnt; ipureintro; simp
  iexact Hvf

instance ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> infer_instance

/-- (helper hu: §12.6.2 W2) **A pre-vote's reply report** at the request's annotation case `tk` (its fact on the wire, or
its epoch closed): at the frozen view (`ant_viewImg`), a grant's up-to-date check and term from the view's stores
(`respFreshImg`), the commit's case (`ant_repCommit`; this flight's follower commit refuted: the record is a pre-vote's),
the report kept (`antV_reportKeepL`), the flight's end (`ant_endRep`); the response carries the pre-grant token (the
request's fact) or the closed epoch, and the reply's term (the request's, or the replier's token). -/
theorem ant_pvRepK (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (hids : ac.γg.srvs = ac.ids)
    (hresp : ∀ j m ok rt, tc.rc.hk.net.resp j m ok rt = respTok ac.γ j m ok) (hns : tc.rc.hk.noSnap = true)
    (hboot : ∀ c, tc.rc.hk.commit.boot c ⊢ iprop(False)) (hn : 2 ≤ ac.γg.srvs.length)
    (rq : RequestPreVoteRequest) (c0 : SID) (T li lt e : Nat) (γi γo : SpscNames) (tk : Bool)
    (hbnd : c0 ≠ i ∧ T < 2 ^ 63 ∧ li < 2 ^ 63 ∧ lt < 2 ^ 63) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ gprot.isSrv ac.γg c0 ∗
      (if tk then tokF ac.γ (.fact (pvFactOf c0 T li lt)) else deadA ac.γ c0 e) ∗ pvReq rq c0 T li lt ∗
      frH ac.γ i ∗ (∃ f : Option Fact, vfH ac.γ i f) ⊢
      pvReplyObl tc (antWa ac.γ ac.γg) rq c0 T li lt e γi γo := by
  have hi : i ∈ ac.ids := List.mem_of_getElem? H.hik
  obtain ⟨hci, hT63, hli63, hlt63⟩ := hbnd
  iintro ⟨#Hinv, #Hg, #Hrd, #Hsv, #Htk, #Hrq, Hfh, Hvf⟩
  unfold pvReplyObl
  rw [H.hdone, H.hcell, H.hfR, H.hsc]
  dsimp only
  rw [H.hi, H.hγ]
  iintro %rp #Hresp #Hd Hcs Hu %c #Hc %r
  iunfold antDone at Hd
  icases Hd with ⟨%im, %hfr, #Hy⟩
  ihave #Hrq' := Hrq
  iunfold pvReq at Hrq'
  icases Hrq' with ⟨%hfld, -⟩
  obtain ⟨hf1, hf2, hf3⟩ := hfld
  iapply emitStep_preI _ _ _ _
    iprop(⌜c0 ∈ ac.γg.srvs ∧ uint.nat rp.Term' < 2 ^ 63 ∧ uint.nat c < 2 ^ 62⌝)
  isplitl []
  · imod gprot.isSrv_mem ac.γg ⊤ CoPset.subseteq_top c0 $$ [Hg Hsv] with %h3
    · iframe Hg Hsv
    ihave #Hrp' := Hresp
    iunfold pvResp at Hrp'
    icases Hrp' with ⟨#Hto, -⟩
    ihave H4 : (|={⊤}=> ⌜uint.nat rp.Term' < 2 ^ 63⌝) $$ []
    · icases Hto with (%h | #Hto)
      · imodintro; ipureintro; omega
      · imod gprot.termOk_lt ac.γg ⊤ (fun _ _ => CoPset.mem_full) (uint.nat rp.Term') $$ [Hg Hto] with %h4
        · iframe Hg Hto
        imodintro; ipureintro; omega
    imod H4 with %h4
    ihave #Hdc : (⌜uint.nat c = 0⌝ ∨ gprot.durLb ac.γg i (uint.nat c)) $$ []
    · iunfold cidxProv at Hc
      icases Hc with (%h | ⟨#Hd, -⟩)
      · ileft; ipureintro; exact h
      · iright; iexact Hd
    imod dur_facts ac.γg i (by rw [hids]; exact hi) (uint.nat c) $$ [Hg Hdc] with ⟨%σd, %hσd, -⟩
    · iframe Hg Hdc
    imodintro; ipureintro; exact ⟨h3, h4, hσd.2.2.1⟩
  iintro %hpre
  obtain ⟨hc0, hrt, hc62⟩ := hpre
  have hfit := repFits_reply (antSCV ac γa γr k i) (r + 1) go!"prevote" (nameV c0) (pvReqV rq)
    (voteRespV rp.Term' rp.Granted') c (antSCV_name ac H.hsz γa γr k i H.hik) (by decide)
    (by have := nameV_len c0; have := H.hsz.1 c0 hc0; omega) (by simp [pvReqV, logN])
  have hev : evReplyV go!"prevote" (nameV c0) (pvReqV rq) (voteRespV rp.Term' rp.Granted') c =
      evReply go!"prevote" (nameOf c0) (rvReqOf T li lt) (rvRespOf (uint.nat rp.Term') rp.Granted') (uint.nat c) := by
    rw [pvReqV_eq rq (by omega) (by omega) (by omega), voteRespV_eq _ _ hrt, hf1, hf2, hf3]
    unfold evReplyV evReply
    rw [sint_nat c (by omega)]
    rfl
  rw [hev] at hfit ⊢
  simp only [respFreshImg] at hfr
  obtain ⟨hrtim, hok⟩ := hfr
  have hC : RepAccL ac γr i (evReply go!"prevote" (nameOf c0) (rvReqOf T li lt) (rvRespOf (uint.nat rp.Term') rp.Granted')
      (uint.nat c)) (fun v => v)
      iprop(cellH ac.γ i (some γi) ∗ antInv ac ∗ gprot.Inv ac.γg ∗
        γi ↪[ac.γ.fd i]□ ((NetMsg.pv c0 T li lt e, rp.Granted', uint.nat rp.Term', im) : NetMsg × Bool × Nat × Img) ∗
        cidxProv ac.γg tc.rc i (uint.nat c) ∗ tokF ac.γ (.ready (nameOf i)) ∗
        (if tk then tokF ac.γ (.fact (pvFactOf c0 T li lt)) else deadA ac.γ c0 e))
      (fun v => iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i v) ∗
        cellH ac.γ i (some γi) ∗
        (⌜uint.nat rp.Term' = T⌝ ∨ tokF ac.γ (.term (nameOf i) (uint.nat rp.Term'))) ∗
        respTok ac.γ i (.pv c0 T li lt e) rp.Granted')) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Hv, Hcs, #Hinv, #Hg, #Hy, #Hc, #Hrd, #Htk⟩
    imod ant_viewImg ac γa H.hlk k i H.hik v γi _ $$ [Hv Hcs] with ⟨Hv, Hcs, %hfz⟩
    · iframe Hinv Hv Hcs Hy
    simp only at hfz
    obtain ⟨hz1, hz2, -, -⟩ := hfz
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ0, -, #Hlb0⟩
    imod ant_repCommit ac γa H.hlk hids k i H.hik tc.rc hresp hns hboot hn H.hdone v γi _ (uint.nat c) σ0
      $$ [Hv Hcs] with ⟨Hv, Hcs, %σ, %hσ, #Hlb, Hw⟩
    · iframe Hinv Hg Hlb0 Hc Hv Hcs Hy
    obtain ⟨hgσ, -, hlog, hterm, hdur, -, hiσ⟩ := hσ
    have hcur : v.cur = v.dur := NodeV.cur_none hann
    ihave #Hwy : (∃ w : RWhy, ⌜w.V v (uint.nat c) ∧ w.A i (uint.nat c) σ⌝ ∗ tokSet ac.γ (w.toks i)) $$ [Hw]
    · icases Hw with (%h0 | ⟨%c', %hc', #Htk'⟩ | ⟨%T', %Q, %hQ, #Hts, -⟩ | %hown)
      · iexists RWhy.zr
        isplitr
        · ipureintro; exact ⟨h0, trivial⟩
        simp only [RWhy.toks]
        iapply tokSet_nil
      · iexists RWhy.tok c'
        isplitr
        · ipureintro; exact ⟨hc', trivial⟩
        simp only [RWhy.toks]
        iapply tokSet_one; iexact Htk'
      · iexists RWhy.led T' Q
        isplitr
        · ipureintro; exact ⟨⟨hQ.1, by rw [hcur]; omega⟩, hQ.2.1⟩
        simp only [RWhy.toks]
        iexact Hts
      · exfalso
        obtain ⟨_, _, _, _, _, _, h1, -⟩ := hown
        simp at h1
    icases Hwy with ⟨%w, %hwV, #Hwt⟩
    have hgr : rp.Granted' = true → c0 ≠ i ∧ v.dur.term ≤ T ∧ upToDate li lt v.dur.log := by
      intro hg
      obtain ⟨h1, h2⟩ := hok hg
      exact ⟨hci, by rw [hz1]; exact h1, by rw [hz2]; exact h2⟩
    have htm : decide (uint.nat rp.Term' ≤ v.dur.term) = true → uint.nat rp.Term' ≤ v.dur.term :=
      fun h => of_decide_eq_true h
    ihave #Hpt : tokSet ac.γ (if tk then [Tok.fact (pvFactOf c0 T li lt)] else []) $$ []
    · cases tk
      · simp only [Bool.false_eq_true, ite_false]; iapply tokSet_nil
      · simp only [ite_true]; iapply tokSet_one; iexact Htk
    imodintro
    iexists (Tok.ready (nameOf i) :: ((if tk then [Tok.fact (pvFactOf c0 T li lt)] else []) ++ w.toks i)),
      ((if rp.Granted' && tk then [Tok.fact (preGrantFactOf i c0 T)] else []) ++
        (if decide (uint.nat rp.Term' ≤ v.dur.term) then [Tok.term (nameOf i) (uint.nat rp.Term')] else [])),
      (fun σ => i ∈ σ.srvs ∧ c0 ∈ σ.srvs ∧ uint.nat c ≤ (σ.srv i).dur.1 ∧ w.A i (uint.nat c) σ), cpNone, σ
    isplitr
    · ipureintro
      refine ⟨(accOk_replyPrevoteW simLaws.replyVoteMoved simLaws.replyPrevote ac.cfg i c0 v T li lt
          (uint.nat rp.Term') (uint.nat c) rp.Granted' tk _ w hann hgr htm hwV.1).c _,
        aStable_pvW i c0 v (uint.nat c) w, ⟨hiσ, by rw [hgσ.2.1]; exact hc0, hdur, hwV.2⟩,
        cpOk_replyNoAE (by show (go!"prevote" : Str) ≠ go!"snapshot"; decide)
          (by show (go!"rpc.reply" : Str) ≠ go!"rpc.send"; decide) (by show (go!"prevote" : Str) ≠ go!"append"; decide),
        rfl⟩
    isplitr
    · iapply tokSet_cons; iframe Hrd; iapply tokSet_app; iframe Hpt Hwt
    isplitr
    · simp only [cpNone, cpTkO]; itrivial
    iframe Hlb Hv
    iintro #Hnt -
    dsimp only
    iframe Hrole Hcs Hvt
    isplitr
    · ipureintro; exact hann
    iunfold tokSet at Hnt
    isplitr
    · by_cases hle : uint.nat rp.Term' ≤ v.dur.term
      · iright; iapply Hnt; ipureintro; simp [hle]
      · ileft; ipureintro
        rcases hrtim with h | ⟨h, -⟩
        · exfalso; apply hle; omega
        · exact h
    cases hg : rp.Granted'
    · simp only [respTok]; itrivial
    · simp only [respTok]
      cases tk
      · simp only [Bool.false_eq_true, ite_false]
        iright; iexact Htk
      · ileft; iapply Hnt; ipureintro; simp
  iapply antV_reportKeepL ac simLaws.sync H.hL H.hE' γa γr k i H.hik H.hk _ (fun v => v)
    (by show go!"rpc.reply" ≠ go!"boot"; decide) _
    iprop(cellH ac.γ i (some γi) ∗ (⌜uint.nat rp.Term' = T⌝ ∨ tokF ac.γ (.term (nameOf i) (uint.nat rp.Term'))) ∗
      respTok ac.γ i (.pv c0 T li lt e) rp.Granted') hC r hfit
  iframe Hinv Hg Hrd Hcs Hy Hc Htk
  iintro %r' HR ⟨Hcs, #Hrt, #Hrt2⟩
  imod ant_endRep ac γa H.hlk i hi γi
    ((NetMsg.pv c0 T li lt e, rp.Granted', uint.nat rp.Term', im) : NetMsg × Bool × Nat × Img)
    ((uint.nat c), none) (fun h => by obtain ⟨-, _, _, _, _, _, _, h⟩ := h; cases h) $$ [Hcs Hu] with ⟨Hcn, -, -⟩
  · iframe Hinv Hy Hcs Hu
    simp only [repB]; itrivial
  imodintro
  rw [antSCV_R]
  iframe HR Hfh Hcn
  isplitr
  · simp only [antWa, antWaResp]
    iframe Hrt Hrt2
  iexact Hvf

/-- (helper hu: §12.6.2 W2) **A pre-vote's reply report** (`pvRepH`): `ant_pvRepK` at the request's annotation case. -/
theorem ant_pvRep (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (hids : ac.γg.srvs = ac.ids)
    (hresp : ∀ j m ok rt, tc.rc.hk.net.resp j m ok rt = respTok ac.γ j m ok) (hns : tc.rc.hk.noSnap = true)
    (hboot : ∀ c, tc.rc.hk.commit.boot c ⊢ iprop(False)) (hn : 2 ≤ ac.γg.srvs.length) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢ pvRepH ac tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hg, Hrd⟩
  unfold pvRepH
  iintro !> %rq %c0 %T %li %lt %e %γi %γo #Hrq Hwq Hfh Hvf
  rw [H.hi]
  simp only [antWa, antWaReq]
  icases Hwq with ⟨#Hsv, %hbnd, (#Htk | #Hdd)⟩
  · iapply ant_pvRepK ac γa γr k i tc H hids hresp hns hboot hn rq c0 T li lt e γi γo true hbnd
    iframe Hinv Hg Hrd Hsv Hrq Hfh Hvf
    simp only [ite_true]; iexact Htk
  · iapply ant_pvRepK ac γa γr k i tc H hids hresp hns hboot hn rq c0 T li lt e γi γo false hbnd
    iframe Hinv Hg Hrd Hsv Hrq Hfh Hvf
    simp only [Bool.false_eq_true, ite_false]; iexact Hdd

end laws

end HraftAnt
end EtcdGrove
end Perennial
