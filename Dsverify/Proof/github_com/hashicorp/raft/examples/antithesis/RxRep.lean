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

Left open (§12.6 rows R7, R9, R11): an append's success reply to a heartbeat-shaped request (`AeHbAckH`), an append's
failure reply with a leader commit not yet reported (`sim_replyAppendFailMoved.law`), the pre-vote replies (`pvRepH`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.RxLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerApply
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.LateCommit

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
An open law (`AntOpenAt.rxFailMoved`). -/
abbrev sim_replyAppendFailMoved.law : Prop :=
  ∀ (cfg : HraftCheck.Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (T prev pt : Nat) (ents : RLog) (lci rt cm k : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → S.cfg.server[k]? = some (nameOf i) →
    rt ≤ (V i).cur.term → S.commitIndex[k]! < cm → cm ≤ (σ.srv i).dur.1 →
    (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' cm) →
    ∃ S', Takes S (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf rt false) cm)) S' ∧
      Sim cfg S' σ (upd V i { V i with flight := none })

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
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, %hn, Hcs'⟩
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
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hcs']
  · unfold nodeAt nodeInv viewH
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hcs'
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
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvp, %hx⟩
  cases hcl : e.cl
  · -- open: the cell's entry
    have hγ : γc = γi := by
      have h0 := (hok.opn γc e he).1 hcl
      cases h0; rfl
    imod Hcl $$ Hq [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvp] with -
    · unfold srvSlot
      iexists a, Md, kc, F, FD, EE, some γi
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hfb Hrp Hrpm Hvp]
      · unfold slotX
        iexists f, RP
        iframe Hf Hfb Hrp Hrpm Hvp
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
    imod Hcl $$ Hq [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvp] with -
    · unfold srvSlot
      iexists a, Md, kc, F, FD, EE, some γi
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
      isplitl [Hf Hfb Hrp Hrpm Hvp]
      · unfold slotX
        iexists f, RP
        iframe Hf Hfb Hrp Hrpm Hvp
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
        vfH ac.γ i v.flight -∗ Post v ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  iintro ⟨#Hinv, #Hg, #Hrdy, HP, Hk⟩
  iunfold emitStep
  rw [show (antSCV ac γa γr k i).R r = antRV ac γa γr i r from rfl]
  iintro HR Hrc
  iunfold antRV at HR
  icases HR with ⟨%v, Hidle, Hrs, Harm, Hrole, %hann, %ht1, #Hvt, Happ, Hvf⟩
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
  iapply Hk $$ %(r + 1) %v %((atNode (nameOf i) ev, f v, nt, c) : RegV) Hreg [] Hidle Hrs Harm Happ [] Hvf [HPost Hout]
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
