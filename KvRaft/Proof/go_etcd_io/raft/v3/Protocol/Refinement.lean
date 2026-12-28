-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/Refinement.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/protocol.v, lines 4495–6250 at feb5c73d4: the refinement
obligation one rule at a time, and the refinement obligation `ownRaftGhost_step`. (On
top of `Protocol/LeaderCompleteness.lean`; the protocol facts the code needs are
`Protocol/Facts.lean`.)

Lean notes:
* All proofs are filled in. The helper lemmas they use (Lean additions, all `private`:
  big-op and message plumbing, `ownRaftGhost_step_stale` for `Step.appStale`/`Step.snapStale`,
  `logRecs_intro`/`logRecs_elem`, the `…_leader`/`…_cand` unfoldings of role-indexed
  definitions) are between the `BEGIN/END HELPERS` markers before `winPend` (`ownRaftGhost_step_win`'s phases).
* `own_raft_ghost_step_<rule>` is `ownRaftGhost_step_<rule>` (the rule part kept in
  Rocq's snake_case: `ownRaftGhost_step_app_accept`). Rocq `Local Lemma`s are public.
* `Forall P ms` is `∀ m ∈ ms, P m`; `s <| f := v |>` is `{ s with f := v }`; `imap` is
  `List.mapIdx`; `if decide P then` is `if P then`. Rocq's `let s' := … in` in
  `own_raft_ghost_step_propose`'s statement is inlined (as `Model.lean` does in
  `Step.propose`).
* The Rocq `Local Ltac`s `destruct_ghost`, `role_ok_tac`, `lead_ok_tac`,
  `follower_votes_tac` (proof automation) are kept as comments; they are not ported as
  macros (the proofs discharge those side conditions inline).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.ReadIndex

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI GMap go_etcd_io.raft.v3

set_option hygiene false in
/-- The commit lower bounds across a rule that neither makes a leader nor moves a leader's
term (2026-10-12, `lcmOwn_mono`): each of the four premises is a computation on the
rule's states. -/
local macro "lcm_mono" : tactic => `(tactic| (
  iapply lcmOwn_mono _ _ _ _ ?_ ?_ ?_ ?_ ?_ $$ Hlcm <;>
  first
    | (intro _; right; dsimp only [psendMsgs, pbecomeCandidate]; omega)
    | (intro h; simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; done)
    | (intro h h'; simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; done)
    | (simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; done)
    | (simp [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; omega)
    | (simp [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate, plogCommitTo];
       split <;> omega)
    | (intro h; exact absurd h (by simp_all))
    | (simp_all; done)
    | exact Int.le_refl _
    | omega
    | (dsimp only [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; omega)
    | (intro _ _; dsimp only [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; omega)
    | word))

set_option hygiene false in
/-- The read-index ghost state across a rule that touches no read state (2026-10-12,
`rdOwn_mono`). -/
local macro "rd_mono" : tactic => `(tactic| (
  iapply rdOwn_mono _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hrd <;>
  first
    | rfl
    | (intro _; right; dsimp only [psendMsgs, pbecomeCandidate]; omega)
    | (intro h; right; exact ⟨by assumption, rfl⟩)
    | (intro h; left; rfl)
    | (apply List.Subperm.countP_le; assumption)
    | (intro h; simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate, rdNL]; done)
    | (intro h; right; exact ⟨by simp_all, rfl⟩)
    | (intro h; left; simp [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate, rdNL])
    | (intro h h'; simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; done)
    | (intro h h'; dsimp only [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; omega)
    | (simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate, rdNL]; done)
    | (simp [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; omega)
    | (dsimp only [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; omega)
    | (simp_all [rdCount_append, psendMsgs]; done)
    | (simp [rdCount, psendMsgs, List.countP_append, List.countP_map, pvoteReq, Msg.plain,
        Function.comp_def]; done)
    | (simp [rdCount_append, rdCount_singleton, psendMsgs, Msg.plain]; done)
    | (simp_all [rdCount_append, rdCount_singleton, psendMsgs, pselfAck]; done)
    | (simp [rdCount, psendMsgs, List.countP_append]; done)
    | (simp [rdCount, psendMsgs, List.countP_append, List.countP_cons, List.countP_nil]; omega)
    | exact List.Subperm.refl _
    | (apply propsOf_subperm; assumption)
    | (simp [propsOf_append, propsOf_cons, psendMsgs, Msg.plain, pselfAck, pvoteReq, padoptLeader,
        pbecomeFollower, pbecomeCandidate, list_subperm_self]; done)
    | (simp_all [propsOf_append, propsOf_cons, psendMsgs, pselfAck, list_subperm_self]; done)
    | exact Int.le_refl _
    | exact Nat.le_refl _
    | omega
    | word))

section ghost
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
variable [LagMode]
variable {md : Bool}

theorem rdCount_replOk (id : w64) (s : PState) (ms : List Msg) (h : ∀ m ∈ ms, ReplOk id s m) :
    rdCount ms = 0 := by
  unfold rdCount; rw [List.countP_eq_zero]
  intro m hm
  rcases h m hm with h' | h' <;> simp [h'.1]

variable [CrashGS GF] in
theorem propsOf_replOk (id : w64) (s : PState) (ms : List Msg) (h : ∀ m ∈ ms, ReplOk id s m) :
    propsOf ms = [] :=
  propsOf_eq_nil ms (fun m hm => by rcases h m hm with h' | h' <;> simp [h'.1])


/-! ### The refinement obligation, one rule at a time

The election rules are proved inline in `ownRaftGhost_step`; the replication rules each
have a lemma here. -/

/- Rocq:
```
Local Ltac destruct_ghost :=
  iDestruct "Hown" as (γv voted kl)
    "(%Hname & %Hidnz & Hvoted & %Hhist & #Hfrags & #Hout & #Htally & #Hlead & Hlg & %Hlok & %Hfv & #Hvrecs & %Hrok)".
```
`RoleOk` of the state a rule produces: unchanged role, vote and leader, or a follower.
```
Local Ltac role_ok_tac :=
  first
    [ assumption
    | let H1 := fresh in let H2 := fresh in
      match goal with H : role_ok _ _ |- _ => pose proof H as [H1 H2] end;
      rewrite /role_ok /psend_msgs /padopt_leader /pbecome_follower /=; split; intros ?;
      first [ congruence | done | by apply H1 | by apply H2 ] ].
```
`LeadOk` of the state a rule produces: unchanged role and leader, or a leader, or a
follower with no leader / another node as leader.
```
Local Ltac lead_ok_tac :=
  first
    [ assumption
    | rewrite /lead_ok /=; intros Hr;
      first [ by exfalso; apply Hr | assumption | congruence ] ].
```
`FollowerVotesOk` of the state a rule produces, likewise.
```
Local Ltac follower_votes_tac :=
  first
    [ assumption
    | rewrite /follower_votes_ok /=; intros Hr; first [ done | congruence ] ].
```
-/

/-! ### Helpers (Lean additions) -/
-- BEGIN HELPERS (Lean addition)
private theorem outbox_app (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (o ms : List Msg) :
    ⊢ ([∗list] m ∈ o, outMsgOk (GF := GF) γ id s πc W m) -∗
      ([∗list] m ∈ ms, outMsgOk γ id s πc W m) -∗
      [∗list] m ∈ o ++ ms, outMsgOk γ id s πc W m := by
  iintro Ho Hms
  iapply (BigSepL.bigSepL_append (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc W m)).2
  isplitl [Ho]
  · iexact Ho
  · iexact Hms

private theorem outbox_snoc (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (o : List Msg) (m : Msg) :
    ⊢ ([∗list] m ∈ o, outMsgOk (GF := GF) γ id s πc W m) -∗ outMsgOk γ id s πc W m -∗
      [∗list] m ∈ o ++ [m], outMsgOk γ id s πc W m := by
  iintro Ho Hm
  iapply outbox_app $$ Ho
  iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc W m)).2
  iexact Hm

/-- (stage II helpers) Projections of the protocol's state transformers, for `simp only ... at`. -/
theorem padoptLeader_term (s : PState) (src : w64) : (padoptLeader s src).term = s.term := rfl
theorem padoptLeader_outbox (s : PState) (src : w64) : (padoptLeader s src).outbox = s.outbox := rfl
variable [CrashGS GF] in
theorem padoptLeader_role (s : PState) (src : w64) : (padoptLeader s src).role = .follower := rfl

variable [CrashGS GF] in
/-- (stage II helper) `ownLogGhost_ack` with its outputs at a term `T` the state's term is equal to
(for a state given as a record update, whose term is not syntactically `T`). -/
theorem ownLogGhost_ack_at (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps)
    (i T : w64) (HT : s.term = T) (Hnc : s.role ≠ .candidate)
    (Hli : s.role = .leader → uint.Z i ≤ plogLastIndexZ s.base s.log) :
    ⊢ ackInF (GF := GF) γ T i -∗ ackOk γ s (s.term, i) -∗
      (∀ fp, ⌜FullOk s.base fp ∧ PlogWf s.base s.log⌝ -∗
         logRecs γ base0 fp -∗
         commitIn γ (fp ++ s.log) s.commit s.term -∗
         hist γ (fp ++ s.log) s.term i (bnd s kl)) -∗
      ownLogGhost γ id s kl W -∗
      ownLogGhost γ id s kl (W.add (.ack T i)) ∗ promJust γ id W (.ack T i) ∗
      □ (durFrags γ id (W.add (.ack T i)) -∗ isAcked γ id T i) := by
  subst HT
  exact ownLogGhost_ack γ id s kl W i Hnc Hli

/-- (stage II helper) A vote's justification, read from the vote table in the commit invariant. -/
theorem vote_just_inv (γ : RaftNames) (v T c : w64) :
    ⊢ raftCommitInv (GF := GF) γ -∗ isVote γ v T c ={⊤ \ ↑(raftRegN γ)}=∗ voteJust γ v T c := by
  iintro #Hinv #Hvote
  ihave #Hli := raftCommitInv_log γ $$ Hinv
  unfold raftLogInv raftLogInvBody
  iinv Hli with ⟨%P, HP, Hjust, >Htbl, Hwt, Hpo⟩ Hclose
  ihave #Hvj := votesTbl_just γ v T c $$ Htbl Hvote
  imod Hclose $$ [HP Hjust Htbl Hpo Hwt] with -
  · inext
    iexists P
    iframe
  imodintro
  iexact Hvj

/-- (stage II helper) R9's condition across a step that does not make a node leader and keeps a
candidate's term. -/
theorem OutPend_step (id : w64) (s s' : PState) (πc : List Prom) :
    (s'.role = .leader → s.role = .leader) →
    (s'.role = .candidate → s.role = .candidate ∧ s'.term = s.term) →
    OutPend id s πc → OutPend id s' πc := by
  intro Hl Hc ⟨Hnl, Hcand⟩
  refine ⟨fun h => Hnl (Hl h), fun h => ?_⟩
  obtain ⟨h1, h2⟩ := Hc h
  rw [h2]; exact Hcand h1

/-- (stage II helper) The same, with promises added to the pending list. -/
theorem OutPend_step' (id : w64) (s s' : PState) (πc πc' : List Prom) :
    (∀ p, p ∈ πc → p ∈ πc') →
    (s'.role = .leader → s.role = .leader) →
    (s'.role = .candidate → s.role = .candidate ∧ s'.term = s.term) →
    OutPend id s πc → OutPend id s' πc' := by
  intro Hsub Hl Hc ⟨Hnl, Hcand⟩
  refine ⟨fun h => Hnl (Hl h), fun h => ?_⟩
  obtain ⟨h1, h2⟩ := Hc h
  obtain ⟨F, k, Hin⟩ := Hcand h1
  rw [h2]; exact ⟨F, k, Hsub _ Hin⟩

/-- (stage II helper) A follower's R9 condition. -/
theorem OutPend_follower (id : w64) (s : PState) (πc : List Prom) :
    s.role = .follower → OutPend id s πc := by
  intro h; refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rw [h] at h' <;> cases h'

/-- (stage II helper) The outbox across a step that adds a fresh pending promise `p`. -/
theorem outbox_add (γ : RaftNames) (id : w64) (s s' : PState) (V : DurMaps) (πc : List Prom)
    (p : Prom) (o : List Msg) :
    PromFresh (virt V πc) p →
    (s'.role = .leader → s.role = .leader) →
    (s'.role = .candidate → s.role = .candidate ∧ s'.term = s.term) →
    ([∗list] m ∈ o, outMsgOk (GF := GF) γ id s πc (virt V πc) m) ⊢
      [∗list] m ∈ o, outMsgOk γ id s' (πc ++ [p]) (virt V (πc ++ [p])) m := by
  intro Hf Hl Hc
  rw [virt_snoc]
  exact outbox_mono γ id s s' πc (πc ++ [p]) _ _ o (DurLe_add _ p Hf)
    (OutPend_step' id s s' πc _ (fun q hq => List.mem_append_left _ hq) Hl Hc)

/-- (stage II helper) The outbox's messages at a new state, the same pending list and maps. -/
theorem outbox_re (γ : RaftNames) (id : w64) (s s' : PState) (πc : List Prom) (W : DurMaps)
    (o : List Msg) :
    (s'.role = .leader → s.role = .leader) →
    (s'.role = .candidate → s.role = .candidate ∧ s'.term = s.term) →
    ([∗list] m ∈ o, outMsgOk (GF := GF) γ id s πc W m) ⊢
      [∗list] m ∈ o, outMsgOk γ id s' πc W m := fun Hl Hc =>
  outbox_mono γ id s s' πc πc W W o (DurLe_refl W) (OutPend_step id s s' πc Hl Hc)

/-- (stage II helper) `outbox_add`, with the outbox's list given by an equation. -/
theorem outbox_add_eq (γ : RaftNames) (id : w64) (s s' : PState) (V : DurMaps) (πc : List Prom)
    (p : Prom) (o : List Msg) :
    o = s.outbox →
    PromFresh (virt V πc) p →
    (s'.role = .leader → s.role = .leader) →
    (s'.role = .candidate → s.role = .candidate ∧ s'.term = s.term) →
    ([∗list] m ∈ s.outbox, outMsgOk (GF := GF) γ id s πc (virt V πc) m) ⊢
      [∗list] m ∈ o, outMsgOk γ id s' (πc ++ [p]) (virt V (πc ++ [p])) m := by
  intro Ho Hf Hl Hc
  rw [Ho]
  exact outbox_add γ id s s' V πc p _ Hf Hl Hc

/-- (stage II helper) The role conditions of `outbox_re`, for a concrete step. -/
macro "role_tac" : tactic => `(tactic| first
  | (intro h; exact h)
  | (intro h; exact ⟨h, rfl⟩)
  | (intro h; simp [psendMsgs, padoptLeader, pbecomeFollower] at h)
  | (intro h; simp_all [psendMsgs, padoptLeader, pbecomeFollower]))

/-- (stage II helper) `outbox_re` with the outbox's list given by an equation. -/
theorem outbox_eq' (γ : RaftNames) (id : w64) (s s' : PState) (πc : List Prom) (W : DurMaps) :
    s'.outbox = s.outbox →
    (s'.role = .leader → s.role = .leader) →
    (s'.role = .candidate → s.role = .candidate ∧ s'.term = s.term) →
    ([∗list] m ∈ s.outbox, outMsgOk (GF := GF) γ id s πc W m) ⊢
      [∗list] m ∈ s'.outbox, outMsgOk γ id s' πc W m := by
  intro Ho Hl Hc
  rw [Ho]
  exact outbox_re γ id s s' πc W _ Hl Hc

/-- (stage II helper) Messages whose facts hold outright. -/
theorem outbox_intro (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (ms : List Msg) :
    ([∗list] m ∈ ms, isMessage (GF := GF) γ m) ⊢ [∗list] m ∈ ms, outMsgOk γ id s πc W m :=
  BigSepL.bigSepL_mono fun _ => outMsgOk_intro γ id s πc W _

private theorem leaderWit_eq (γ : RaftNames) (id : w64) (s1 s2 : PState) :
    s2.role = s1.role → s2.term = s1.term →
    ⊢ leaderWit (GF := GF) γ id s1 -∗ leaderWit γ id s2 := by
  intro H1 H2
  unfold leaderWit; rw [H1, H2]
  iintro H; iexact H

private theorem leaderWit_nonleader (γ : RaftNames) (id : w64) (s : PState) :
    s.role ≠ .leader → ⊢ leaderWit (GF := GF) γ id s := by
  intro H
  unfold leaderWit
  split
  · exact absurd ‹_› H
  · exact true_intro

private theorem tally_eq (γ : RaftNames) (id : w64) (s1 s2 : PState) :
    s2.votes = s1.votes → s2.term = s1.term →
    ⊢ ([∗map] v ↦ _u ∈ toMap (granted s1.votes), isVote (GF := GF) γ v s1.term id) -∗
      [∗map] v ↦ _u ∈ toMap (granted s2.votes), isVote γ v s2.term id := by
  intro H1 H2
  rw [H1, H2]
  iintro H; iexact H

private theorem tally_empty (γ : RaftNames) (id : w64) (s : PState) :
    s.votes = ∅ →
    ⊢ [∗map] v ↦ _u ∈ toMap (granted s.votes), isVote (GF := GF) γ v s.term id := by
  intro H
  rw [H, granted_empty]
  exact BigSepM.bigSepM_empty.2

/-- What `lpfull` says of the compacted prefix. -/
theorem lpfull_fp (γ : RaftNames) (ldr t : w64) (bL : entryID)
    (l fp : List EntryM) :
    ⊢ lpfull (GF := GF) γ ldr t bL l fp -∗
      logRecs γ base0 fp ∗
      ⌜FullOk bL fp ∧ PlogWf bL l ∧
        ∀ (j x : w64), plogTermAt base0 (fp ++ l) j = some x → uint.Z x ≤ uint.Z t⌝ := by
  unfold lpfull
  iintro ⟨%F0, -, #Hr, %H⟩
  isplitr
  · iexact Hr
  · ipureintro; exact ⟨H.1, H.2.2.1, H.2.2.2⟩

private theorem isMessage_appResp_inv (γ : RaftNames) (m : Msg) :
    m.ty = .appResp → m.reject = false →
    ⊢ isMessage (GF := GF) γ m -∗ isAcked γ m.src m.term m.index := by
  intro Hty Hrej
  unfold isMessage; rw [Hty]; simp only [Hrej, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨H, -⟩; iexact H

/-- An accepting `MsgAppResp`: the acknowledgement and (since 2026-10-16, stage R8a) the witness
that its index is within the term's leader's log. -/
private theorem isMessage_appResp (γ : RaftNames) (src dst term idx : w64) :
    ⊢ isAcked (GF := GF) γ src term idx -∗ ackIn γ term idx -∗
      isMessage γ (Msg.mk .appResp src dst term false idx (W64 0) (W64 0) (W64 0) []) := by
  unfold isMessage
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro H Hi
  isplitl [H]
  · iexact H
  · iexact Hi

private theorem isMessage_appResp_rej (γ : RaftNames) (src dst term idx a b c : w64)
    (H : γ.reNoSnap = true → (γ.reBoot.length : Int) < uint.Z idx ∧ 1 ≤ uint.Z c ∧
      uint.Z c ≤ uint.Z idx) :
    ⊢ ackFrag (GF := GF) γ src term (W64 0) -∗
      isMessage (GF := GF) γ (Msg.mk .appResp src dst term true idx a b c []) := by
  unfold isMessage; simp only [↓reduceIte]; iintro #Ha
  isplitr
  · ipureintro; exact H
  · iexact Ha

private theorem matchedOk_leader (γ : RaftNames) (id : w64) (s : PState) (fp : List EntryM) :
    s.role = .leader →
    matchedOk (GF := GF) γ id s fp = iprop([∗map] v ↦ i ∈ s.matched, isAcked γ v s.term i ∨
      ⌜v = id ∧ uint.Z i ≤ plogLastIndexZ base0 (fp ++ s.log) ∧
        ∀ j x, uint.Z j ≤ uint.Z i → plogTermAt base0 (fp ++ s.log) j = some x →
          uint.Z x < uint.Z s.term⌝) := by
  intro H; unfold matchedOk; rw [H]

/-- (stage II helper) `matchedOk_leader` as an entailment, for a hypothesis. -/
private theorem matchedOk_leader_elim (γ : RaftNames) (id : w64) (s : PState) (fp : List EntryM) :
    s.role = .leader →
    ⊢ matchedOk (GF := GF) γ id s fp -∗ [∗map] v ↦ i ∈ s.matched, isAcked γ v s.term i ∨
      ⌜v = id ∧ uint.Z i ≤ plogLastIndexZ base0 (fp ++ s.log) ∧
        ∀ j x, uint.Z j ≤ uint.Z i → plogTermAt base0 (fp ++ s.log) j = some x →
          uint.Z x < uint.Z s.term⌝ := by
  intro H; rw [matchedOk_leader γ id s fp H]; iintro H; iexact H

/-- (stage II helper) `matchedOk_leader` as an introduction. -/
private theorem matchedOk_leader_intro (γ : RaftNames) (id : w64) (s : PState) (fp : List EntryM) :
    s.role = .leader →
    ([∗map] v ↦ i ∈ s.matched, isAcked (GF := GF) γ v s.term i ∨
      ⌜v = id ∧ uint.Z i ≤ plogLastIndexZ base0 (fp ++ s.log) ∧
        ∀ j x, uint.Z j ≤ uint.Z i → plogTermAt base0 (fp ++ s.log) j = some x →
          uint.Z x < uint.Z s.term⌝) ⊢
      matchedOk γ id s fp := by
  intro H; rw [matchedOk_leader γ id s fp H]

/-- (stage II helper) A leader's `Match` of another node is acknowledged. -/
private theorem matchedOk_other (γ : RaftNames) (id : w64) (s : PState) (fp : List EntryM)
    (v i : w64) :
    s.role = .leader → s.matched !! v = some i → v ≠ id →
    ⊢ matchedOk (GF := GF) γ id s fp -∗ isAcked γ v s.term i := by
  intro H Hx Hv
  iintro #Hm
  ihave #Hm2 := matchedOk_leader_elim γ id s fp H $$ Hm
  icases (BigSepM.bigSepM_lookup (Φ := fun v i => iprop(isAcked (GF := GF) γ v s.term i ∨
      ⌜v = id ∧ uint.Z i ≤ plogLastIndexZ base0 (fp ++ s.log) ∧
        ∀ j x, uint.Z j ≤ uint.Z i → plogTermAt base0 (fp ++ s.log) j = some x →
          uint.Z x < uint.Z s.term⌝)) Hx)
    $$ Hm2 with (#Ha | %Hs)
  · iexact Ha
  · exact absurd Hs.1 Hv

theorem isMessage_app_inv (γ : RaftNames) (m : Msg) :
    m.ty = .app →
    ⊢ isMessage (GF := GF) γ m -∗
      ⌜AppPayloadOk m⌝ ∗
      isLeader γ m.src m.term ∗
      (∃ bL l fp, leadPrefix γ m.src m.term bL l ∗
         ⌜plogTermAt bL l m.index = some m.logterm ∧
           m.entries <+: plogFrom bL l (m.index + W64 1)⌝ ∗
         lpfull γ m.src m.term bL l fp ∗
         commitIn γ (fp ++ l) m.commit m.term ∗
         isCommitted γ ((fp ++ l).take (uint.Z m.commit).toNat) ∗
         dynOn γ iprop(⌜ConfI1 (fp ++ l) (uint.Z m.commit).toNat⌝)) ∗
      ⌜m.src ≠ W64 0⌝ := by
  intro Hty
  unfold isMessage; rw [Hty]
  iintro H; iexact H

/-! #### The volatile divergence clause at a received message (2026-11-30, T2 stage 1b; moved from
`CutWitV.lean` for step 2a) -/

variable [CrashGS GF] in
/-- A snapshot message's leader log, with its commit at the snapshot. -/
private theorem isMessage_snap_lead (γ : RaftNames) (m : Msg) :
    m.ty = .snap →
    ⊢ isMessage (GF := GF) γ m -∗ ∃ bL l fp, leadPrefix γ m.src m.term bL l ∗
      ⌜plogTermAt bL l m.index = some m.logterm⌝ ∗ lpfull γ m.src m.term bL l fp ∗
      commitIn γ (fp ++ l) m.index m.term := by
  intro Hty
  unfold isMessage; rw [Hty]
  iintro ⟨-, -, ⟨%bL, %l, %fp, #H1, %H2, #H3, #H4, -⟩, -⟩
  iexists bL, l, fp
  isplitr; · iexact H1
  isplitr; · ipureintro; exact H2
  isplitr; · iexact H3
  iexact H4

variable [CrashGS GF] in
/-- (2026-11-30, T2) **An append request's entry has a witness**: its leader's full log of the
message's term, and (2026-12-01, T2 phase 4b) the message's F3 (`msgF3`, carried by `isRaftMsg`): the
entry is of the message's term, or `id` acknowledged it (until then the message itself, to `id`). -/
theorem witE_app (γ : RaftNames) (id : w64) (D0 : RaftState) (m : Msg) (e : EntryM) :
    m.ty = .app → m.dst = id → uint.Z D0.term ≤ uint.Z m.term → e ∈ m.entries →
    ⊢ isMessage (GF := GF) γ m -∗ msgF3 γ m -∗ witE γ id D0 (entId e) false := by
  intro Hty Hdst Hle He
  iintro #Hm #Hf
  icases isMessage_app_inv γ m Hty $$ Hm with
    ⟨%Hpay, -, ⟨%bL, %l, %fp, #Hlp, %Hpure, #Hfull, -⟩, -⟩
  icases lpfull_fp γ m.src m.term bL l fp $$ Hfull with ⟨-, %Hfp⟩
  unfold witE
  ileft
  iexists m.term, fp ++ l
  isplitr; · iapply leadFull_intro γ m.src m.term bL l fp $$ Hlp Hfull
  isplitr
  · ipureintro
    refine ⟨Hle, ?_⟩
    obtain ⟨Hwf, Hnw⟩ := Hpay
    obtain ⟨k, Hk⟩ := List.getElem?_of_mem He
    have Hki := Hwf k e Hk
    have Hkl : k < m.entries.length := (List.getElem?_eq_some_iff.1 Hk).1
    have Hb := plog_prefix_batch bL l (entryID.mk m.logterm m.index) m.entries Hnw Hpure.1 Hpure.2
      e.Index' (by simp only at Hki ⊢; push_cast at Hki; omega)
      (by simp only at Hki ⊢; push_cast at Hki; omega)
    have Hr := (plogTermAt_some_range _ _ _ _ Hpure.1).1
    show plogTermAt base0 (fp ++ l) e.Index' = some e.Term'
    rw [full_term_at bL fp l _ Hfp.1 (by simp only at Hki Hr; push_cast at Hki; omega), Hb]
    exact plogTermAt_lookup _ _ _ k e Hk (by simp only at Hki ⊢; exact Hki)
  isplitr
  · unfold msgF3; rw [Hty]
    icases Hf with (%Hall | #Ha)
    · ileft; ipureintro; right
      show uint.Z m.term ≤ uint.Z e.Term'
      exact Int.le_of_eq (by rw [Hall e He])
    · iright; rw [← Hdst]; iexact Ha
  ileft; ipureintro; rfl

variable [CrashGS GF] in
/-- (2026-11-30, T2) **An accepted `MsgApp`** (`app_accept`): the new log's entries are the old
log's or the message's (`plogMaybeAppend_mem`), which the message's leader witnesses. -/
theorem cutWitV_accept (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID) (l l' : List EntryM)
    (m : Msg) :
    m.ty = .app → m.dst = id → uint.Z D0.term ≤ uint.Z m.term →
    (∀ e ∈ l', e ∈ l ∨ e ∈ m.entries) →
    ⊢ cutWitV (GF := GF) γ id D0 b l -∗ isMessage γ m -∗ msgF3 γ m -∗ cutWitV γ id D0 b l' := by
  intro Hty Hdst Hle Hsub
  iintro #Hw #Hm #Hf
  iapply cutWitV_ext γ id D0 b l l' (· ∈ m.entries) Hsub $$ Hw
  imodintro
  iintro %e %He
  iapply witE_app γ id D0 m e Hty Hdst Hle He.1 $$ Hm Hf

variable [CrashGS GF] in
/-- (2026-11-30, T2) **A restored `MsgSnap`** (`snap_restore`): the new base, the snapshot, has its
leader's log with the leader's commit at it, and (2026-12-01, T2 phase 4b) the message's F3 (the
snapshot of the message's term, or `id` acknowledged it; until then the message itself, to `id`);
the log is empty. -/
theorem cutWitV_restore (γ : RaftNames) (id : w64) (D0 : RaftState) (m : Msg) :
    m.ty = .snap → m.dst = id → uint.Z D0.term ≤ uint.Z m.term →
    ⊢ isMessage (GF := GF) γ m -∗ msgF3 γ m -∗ cutWitV γ id D0 (entryID.mk m.logterm m.index) [] := by
  intro Hty Hdst Hle
  iintro #Hm #Hf
  icases isMessage_snap_lead γ m Hty $$ Hm with ⟨%bL, %l, %fp, #Hlp, %Hidx, #Hfull, #Hcm⟩
  icases lpfull_fp γ m.src m.term bL l fp $$ Hfull with ⟨-, %Hfp⟩
  have Hr := (plogTermAt_some_range _ _ _ _ Hidx).1
  have HX : plogTermAt base0 (fp ++ l) m.index = some m.logterm := by
    rw [full_term_at bL fp l _ Hfp.1 Hr]; exact Hidx
  unfold cutWitV
  imodintro
  isplitr
  · iintro %_
    unfold witE
    ileft
    iexists m.term, fp ++ l
    isplitr; · iapply leadFull_intro γ m.src m.term bL l fp $$ Hlp Hfull
    isplitr; · ipureintro; exact ⟨Hle, HX⟩
    isplitr
    · unfold msgF3; rw [Hty]
      icases Hf with (%Hlt | #Ha)
      · ileft; ipureintro; right
        show uint.Z m.term ≤ uint.Z m.logterm
        exact Hlt
      · iright; rw [← Hdst]; iexact Ha
    iright; iexact Hcm
  · iintro %e %He
    exact absurd He.1 (by simp)

variable [CrashGS GF] in
/-- (2026-11-30, T2 stage 1b) **An accepted `MsgApp`** (`app_accept`; `plogMaybeAppend_mem` gives
the new log's membership premise). -/
theorem durWit_accept (γ : RaftNames) (id : w64) (s s' : PState) (m : Msg) :
    m.ty = .app → m.dst = id → m.term = s.term → s'.base = s.base → s'.term = s.term →
    (∀ e ∈ s'.log, e ∈ s.log ∨ e ∈ m.entries) →
    ⊢ durWit (GF := GF) γ id s -∗ isMessage γ m -∗ msgF3 γ m -∗ durWit γ id s' := by
  intro Hty Hdst Hmt Hb Ht Hsub
  iintro H #Hm #Hf
  iunfold durWit at H
  icases H with ⟨%D0, Hd, #Hw, %Hle⟩
  unfold durWit
  iexists D0
  rw [Hb, Ht]
  iframe Hd
  isplitr
  · iapply cutWitV_accept γ id D0 s.base s.log s'.log m Hty Hdst (by rw [Hmt]; exact Hle) Hsub
      $$ Hw Hm Hf
  ipureintro; exact Hle

variable [CrashGS GF] in
/-- (2026-11-30, T2 stage 1b) **A restored `MsgSnap`** (`snap_restore`): the snapshot the base, the
log empty. -/
theorem durWit_restore (γ : RaftNames) (id : w64) (s s' : PState) (m : Msg) :
    m.ty = .snap → m.dst = id → m.term = s.term → s'.base = entryID.mk m.logterm m.index →
    s'.log = [] → s'.term = s.term →
    ⊢ durWit (GF := GF) γ id s -∗ isMessage γ m -∗ msgF3 γ m -∗ durWit γ id s' := by
  intro Hty Hdst Hmt Hb Hl Ht
  iintro H #Hm #Hf
  iunfold durWit at H
  icases H with ⟨%D0, Hd, -, %Hle⟩
  unfold durWit
  iexists D0
  rw [Hb, Hl, Ht]
  iframe Hd
  isplitr
  · iapply cutWitV_restore γ id D0 m Hty Hdst (by rw [Hmt]; exact Hle) $$ Hm Hf
  ipureintro; exact Hle

private theorem isMessage_heartbeat_inv (γ : RaftNames) (m : Msg) :
    m.ty = .heartbeat →
    ⊢ isMessage (GF := GF) γ m -∗
      isLeader γ m.src m.term ∗
      (∃ Fl, leadFull γ m.term Fl ∗ commitIn γ Fl m.commit m.term ∗
         isCommitted γ (Fl.take (uint.Z m.commit).toNat)) ∗
      (∃ i, ⌜uint.Z m.commit ≤ uint.Z i⌝ ∗ isAcked γ m.dst m.term i) ∗
      ⌜m.src ≠ W64 0⌝ ∗
      (⌜m.ctx = []⌝ ∨ ∃ (q : w64) (recs : List RqRec),
         ⌜m.ctx = u64Le q ∧ uint.nat q ≤ recs.length⌝ ∗ rqLb γ m.src m.term recs ∗
         [∗list] r ∈ recs, rqRecOk γ m.term r) := by
  intro Hty
  unfold isMessage; rw [Hty]
  iintro H; iexact H

private theorem isMessage_snap_inv (γ : RaftNames) (m : Msg) :
    m.ty = .snap →
    ⊢ isMessage (GF := GF) γ m -∗
      isLeader γ m.src m.term ∗
      isSnapMeta γ m.logterm m.index ∗
      (∃ bL l fp, leadPrefix γ m.src m.term bL l ∗
         ⌜plogTermAt bL l m.index = some m.logterm⌝ ∗
         lpfull γ m.src m.term bL l fp ∗
         commitIn γ (fp ++ l) m.index m.term ∗
         isCommitted γ ((fp ++ l).take (uint.Z m.index).toNat)) ∗
      ⌜m.src ≠ W64 0⌝ := by
  intro Hty
  unfold isMessage; rw [Hty]
  iintro ⟨H1, H2, H3, H4, -⟩
  iframe H1 H2 H3 H4

/-- (2026-11-26, #33 parity B1) **A snapshot at or below the bootstrap log's end is of a boot
entry**: the leader's full log has the snapshot's term at its index (`isMessage_snap_inv`), and
below the bootstrap log's end its entries are the boot entries (`logRecs_boot_termAt`). What puts a
restored snapshot past the bootstrap log (`snapLocOk`) when the commit index need not be. -/
theorem isMessage_snap_bootTerm (γ : RaftNames) (m : Msg) :
    m.ty = .snap →
    ⊢ isMessage (GF := GF) γ m -∗
      ⌜uint.Z m.index ≤ γ.reBoot.length → plogTermAt base0 γ.reBoot m.index = some m.logterm⌝ := by
  intro Hty
  iintro #Hm
  icases isMessage_snap_inv γ m Hty $$ Hm with
    ⟨-, -, ⟨%bL, %l', %fpL, #Hp', %Hidx', #Hpf', -, -⟩, -⟩
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  icases leadFull_wf γ m.term (fpL ++ l') $$ HLf with ⟨%HwLf, #HrLf⟩
  icases lpfull_fp $$ Hpf' with ⟨-, %HfL⟩
  icases logRecs_boot_termAt γ (fpL ++ l') HwLf.1 $$ HrLf with %HbtL
  have HbL := (plogTermAt_some_range _ _ _ _ Hidx').1
  have HLidx : plogTermAt base0 (fpL ++ l') m.index = some m.logterm := by
    rw [full_term_at bL fpL l' m.index HfL.1 HbL]; exact Hidx'
  ipureintro
  intro Hle
  have HmL := (plogTermAt_some_range _ _ _ _ HLidx).2
  unfold plogLastIndexZ at HmL; rw [base0_index] at HmL
  rw [HbtL m.index Hle (by omega)]; exact HLidx

/-- What the leader-adopting rules share: the sender is the leader of the term. -/
private theorem isMessage_leader (γ : RaftNames) (m : Msg) :
    m.ty = .app ∨ m.ty = .heartbeat ∨ m.ty = .snap →
    ⊢ isMessage (GF := GF) γ m -∗ isLeader γ m.src m.term ∗ ⌜m.src ≠ W64 0⌝ := by
  intro Hty
  iintro #Hm
  rcases Hty with Hty | Hty | Hty
  · icases isMessage_app_inv γ m Hty $$ Hm with ⟨-, #Hl, -, %Hnz⟩
    isplitr
    · iexact Hl
    · ipureintro; exact Hnz
  · icases isMessage_heartbeat_inv γ m Hty $$ Hm with ⟨#Hl, -, -, %Hnz, -⟩
    isplitr
    · iexact Hl
    · ipureintro; exact Hnz
  · icases isMessage_snap_inv γ m Hty $$ Hm with ⟨#Hl, -, -, %Hnz⟩
    isplitr
    · iexact Hl
    · ipureintro; exact Hnz

/-- What an `app` and a `snap` share: a log of the leader of the term, with its full log. -/
private theorem isMessage_leadPrefix (γ : RaftNames) (m : Msg) :
    m.ty = .app ∨ m.ty = .snap →
    ⊢ isMessage (GF := GF) γ m -∗
      ∃ bL l fp, leadPrefix γ m.src m.term bL l ∗ lpfull γ m.src m.term bL l fp := by
  intro Hty
  iintro #Hm
  rcases Hty with Hty | Hty
  · icases isMessage_app_inv γ m Hty $$ Hm with ⟨-, -, ⟨%bL, %l, %fp, #Hp, -, #Hpf, -⟩, -⟩
    iexists bL, l, fp; iframe Hp Hpf
  · icases isMessage_snap_inv γ m Hty $$ Hm with ⟨-, -, ⟨%bL, %l, %fp, #Hp, -, #Hpf, -⟩, -⟩
    iexists bL, l, fp; iframe Hp Hpf

/-- Two full logs with records agree below an index within the bootstrap log (2026-10-16,
stage R8b): both start with it (`logRecs_boot_take`). -/
private theorem boot_take_agree (γ : RaftNames) (F1 F2 : List EntryM) (c : w64) :
    PlogWf base0 F1 → PlogWf base0 F2 → uint.Z c ≤ γ.reBoot.length →
    uint.Z c ≤ F1.length → uint.Z c ≤ F2.length →
    ⊢ logRecs (GF := GF) γ base0 F1 -∗ logRecs γ base0 F2 -∗
      ⌜F1.take (uint.Z c).toNat = F2.take (uint.Z c).toNat ∧
        plogTermAt base0 F1 c = plogTermAt base0 F2 c⌝ := by
  intro Hw1 Hw2 Hcb Hc1 Hc2
  iintro #H1 #H2
  icases logRecs_boot_take γ F1 Hw1 $$ H1 with %Ht1
  icases logRecs_boot_take γ F2 Hw2 $$ H2 with %Ht2
  icases logRecs_boot_termAt γ F1 Hw1 $$ H1 with %Ha1
  icases logRecs_boot_termAt γ F2 Hw2 $$ H2 with %Ha2
  ipureintro
  refine ⟨?_, ?_⟩
  · rw [Ht1 _ (by omega) (by omega), Ht2 _ (by omega) (by omega)]
  · rw [← Ha1 c Hcb Hc1, ← Ha2 c Hcb Hc2]

/-- **A commit index is within the log of the leader of any later term** (2026-10-16, stage R8a,
D11): a commit index `c` justified at a term `tm ≤ t` is at most the last index of a log of the
term-`t` leader (`ackIn γ t c`). The commit fact `cq γ t' n G` behind it has `c ≤ n` at the
term-`t'` leader's log `G`; at `t' = t`, `G` is itself a `leadPrefix` of `t`; at `t' < t`, leader
completeness (`lc_core`, which needs the vote table) puts `n` in the given term-`t` leader's full
log. What a follower's reply acknowledging its commit index (the stale `MsgApp` and `MsgSnap`
replies) carries. -/
theorem commitIn_ackIn (γ : RaftNames) (ldr t : w64) (bL : entryID) (l fp F : List EntryM)
    (c tm : w64) :
    uint.Z tm ≤ uint.Z t →
    ⊢ votesTbl (GF := GF) γ -∗ leadPrefix γ ldr t bL l -∗ lpfull γ ldr t bL l fp -∗
      commitIn γ F c tm -∗ votesTbl γ ∗ ackIn γ t c := by
  intro Htm
  iintro Htbl #Hp #Hpf #Hc
  ihave #Hcj := commitIn_j γ F c tm $$ Hc
  unfold commitJ
  icases Hcj with (%H0 | ⟨%t', %n, %G, #Hq, %Hcn⟩)
  · -- (2026-10-16, stage R8b) a commit index within the bootstrap log, which the leader's log
    -- starts with
    iframe Htbl
    iunfold lpfull at Hpf
    icases Hpf with ⟨%F0, #Hc0, -, %Hpf⟩
    icases isCamp_boot γ ldr t F0 $$ Hc0 with %Hb0
    have Hlen := (Hb0.1.trans Hpf.2.1).length_le
    have HL := full_last_index _ _ l Hpf.1
    unfold ackIn; iright
    iexists ldr, bL, l; iframe Hp; ipureintro
    rw [← HL]; unfold plogLastIndexZ; rw [base0_index]; omega
  obtain ⟨Hcn, Htt, -⟩ := Hcn
  icases cq_base γ t' n G $$ Hq with ⟨%HGn, #HGl⟩
  have Hn := (plogTermAt_some_range _ _ _ _ HGn).2
  by_cases Hne : t' = t
  · subst Hne
    iunfold leadFull at HGl
    icases HGl with ⟨%ldr', %bL', %l', %fp', #Hp2, #Hpf2, %HG⟩
    subst HG
    icases lpfull_fp $$ Hpf2 with ⟨-, %Hf2⟩
    rw [full_last_index _ _ _ Hf2.1] at Hn
    iframe Htbl
    unfold ackIn; iright
    iexists ldr', bL', l'; iframe Hp2; ipureintro; omega
  · have Hlt : uint.Z t' < uint.Z t := by
      have : uint.Z t' ≠ uint.Z t := fun h => Hne (uint_Z_inj.mp h)
      omega
    ihave #HLf := leadFull_intro $$ Hp Hpf
    icases leadFull_camp γ t (fp ++ l) $$ HLf with ⟨%ldr2, %F0, #Hl2, #Hc0, %Hpre⟩
    icases leadFull_wf γ t (fp ++ l) $$ HLf with ⟨%HwL, #HrL⟩
    icases isCamp_ok γ ldr2 t F0 $$ Hc0 with %Hcok
    have Hcl := camp_last t F0 Hcok
    icases lc_core γ ((uint.Z t).toNat + 1) t t' n G ldr2 F0 (fp ++ l)
        (by have := uint_Z_nonneg t; omega) Hlt HwL.1
        (by rw [plogTermAt_prefix _ F0 _ _ Hpre (by rw [Hcl]; rfl)]; exact Hcl)
        $$ Htbl Hq Hl2 Hc0 HrL with %HnL
    icases lpfull_fp $$ Hpf with ⟨-, %Hf⟩
    have Hn' := (plogTermAt_some_range _ _ _ _ HnL).2
    rw [full_last_index _ _ _ Hf.1] at Hn'
    iframe Htbl
    unfold ackIn; iright
    iexists ldr, bL, l; iframe Hp; ipureintro; omega

variable [CrashGS GF] in
/-- (2026-11-01, durability stage II(d), approved repair 1) `commitIn_ackIn` with the leader's full
log (`ackInF`). -/
theorem commitIn_ackInF (γ : RaftNames) (ldr t : w64) (bL : entryID) (l fp F : List EntryM)
    (c tm : w64) :
    uint.Z tm ≤ uint.Z t →
    ⊢ votesTbl (GF := GF) γ -∗ leadPrefix γ ldr t bL l -∗ lpfull γ ldr t bL l fp -∗
      commitIn γ F c tm -∗ votesTbl γ ∗ ackInF γ t c := by
  intro Htm
  iintro Htbl #Hp #Hpf #Hc
  ihave #Hcj := commitIn_j γ F c tm $$ Hc
  unfold commitJ
  icases Hcj with (%H0 | ⟨%t', %n, %G, #Hq, %Hcn⟩)
  · iframe Htbl
    ihave #Hpf0 := Hpf
    iunfold lpfull at Hpf0
    icases Hpf0 with ⟨%F0, #Hc0, -, %Hpf0⟩
    icases isCamp_boot γ ldr t F0 $$ Hc0 with %Hb0
    have Hlen := (Hb0.1.trans Hpf0.2.1).length_le
    have HL := full_last_index _ _ l Hpf0.1
    iapply ackInF_intro_le γ ldr t bL l fp c ?_ $$ Hp Hpf
    rw [← HL]; unfold plogLastIndexZ; rw [base0_index]; omega
  obtain ⟨Hcn, Htt, -⟩ := Hcn
  icases cq_base γ t' n G $$ Hq with ⟨%HGn, #HGl⟩
  have Hn := (plogTermAt_some_range _ _ _ _ HGn).2
  by_cases Hne : t' = t
  · subst Hne
    iframe Htbl
    unfold ackInF; iright
    iexists G; iframe HGl; ipureintro; omega
  · have Hlt : uint.Z t' < uint.Z t := by
      have : uint.Z t' ≠ uint.Z t := fun h => Hne (uint_Z_inj.mp h)
      omega
    ihave #HLf := leadFull_intro $$ Hp Hpf
    icases leadFull_camp γ t (fp ++ l) $$ HLf with ⟨%ldr2, %F0, #Hl2, #Hc0, %Hpre⟩
    icases leadFull_wf γ t (fp ++ l) $$ HLf with ⟨%HwL, #HrL⟩
    icases isCamp_ok γ ldr2 t F0 $$ Hc0 with %Hcok
    have Hcl := camp_last t F0 Hcok
    icases lc_core γ ((uint.Z t).toNat + 1) t t' n G ldr2 F0 (fp ++ l)
        (by have := uint_Z_nonneg t; omega) Hlt HwL.1
        (by rw [plogTermAt_prefix _ F0 _ _ Hpre (by rw [Hcl]; rfl)]; exact Hcl)
        $$ Htbl Hq Hl2 Hc0 HrL with %HnL
    have Hn' := (plogTermAt_some_range _ _ _ _ HnL).2
    iframe Htbl
    unfold ackInF; iright
    iexists fp ++ l; iframe HLf; ipureintro; omega

variable [CrashGS GF] in
/-- `Step.appStale` and `Step.snapStale`: learn the leader, adopt it, and acknowledge the
commit index -- with the witness that it is within the leader's log (`commitIn_ackIn`, which
reads the vote table out of the commit invariant: hence the fancy update, 2026-10-16). -/
private theorem ownRaftGhost_step_stale (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    (m.ty = .app ∨ m.ty = .snap) →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
   ⊢ notCrashed -∗ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id
        (psendMsgs (padoptLeader s m.src)
           [Msg.mk .appResp id m.src s.term false s.commit
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole
  iintro Hnc #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases isMessage_leader γ m (by rcases Hty with h | h <;> simp [h]) $$ Hm with ⟨#Hl, %Hfnz⟩
  icases isMessage_leadPrefix γ m Hty $$ Hm with ⟨%bL, %lL, %fpL, #Hp', #Hpf'⟩
  rw [Hterm]
  -- the commit index is within the leader's log (`ackIn`): the vote table, out of the invariant
  ihave #HcI := ownLogGhost_commitIn γ id s kl (virt V πc) $$ Hlg
  icases HcI with ⟨%fpw, -, -, -, #Hcom⟩
  ihave #Hinv := ownLogGhost_inv γ id s kl (virt V πc) $$ Hlg
  ihave #Hli := raftCommitInv_log γ $$ Hinv
  unfold raftLogInv raftLogInvBody
  iinv Hli with ⟨%P, HP, Hjust, >Htbl, Hwt, Hpo⟩ Hclose
  icases commitIn_ackIn γ m.src s.term bL lL fpL (fpw ++ s.log) s.commit s.term (Int.le_refl _)
    $$ Htbl Hp' Hpf' Hcom with ⟨Htbl, #HackIn⟩
  -- (2026-11-01, stage II(d), repair 1) the acknowledgement's leader, with its full log
  icases commitIn_ackInF γ m.src s.term bL lL fpL (fpw ++ s.log) s.commit s.term (Int.le_refl _)
    $$ Htbl Hp' Hpf' Hcom with ⟨Htbl, #HackInF⟩
  imod Hclose $$ [HP Hjust Htbl Hpo Hwt] with -
  · inext
    iexists P
    iframe
  iunfold isLeader at Hl
  icases Hl with ⟨%q, #Hwin⟩
  imod vote_excl _ γ id s γs V πc m.src q Hsname slotN_sub_reg crashNs_sub_reg Hhist $$ Hnc Hslot Hvirt Hwin
    with ⟨Hnc, Hvirt, %Hex⟩
  ihave Hlg := ownLogGhost_learn γ id s kl (virt V πc) m.src q Hrole $$ Hwin %Hex Hlg
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  ihave Hlg := ownLogGhost_mono γ id s (padoptLeader s m.src) (some m.src) (virt V πc) rfl rfl rfl
    (by intro h; cases h) (by intro h; cases h) (by intro h; exact absurd h Hrole) rfl (fun h => h) $$ Hlg
  icases ownLogGhost_ack_at γ id (padoptLeader s m.src) (some m.src) (virt V πc)
    s.commit s.term rfl (by simp [padoptLeader]) (by intro h; simp [padoptLeader] at h)
    $$ [] [] [] Hlg with ⟨Hlg, #Hj, #Hack⟩
  · iexact HackInF
  · unfold ackOk
    iintro %H
    exfalso; exact absurd H.2 (Int.lt_irrefl _)
  · iintro %fp % ⟨Hf, Hw⟩ #Hfr #Hc
    simp only [padoptLeader] at Hf Hw ⊢
    iapply hist_of_commit γ _ _ _ _ (full_wf _ _ _ Hf Hw)
      (by show uint.Z s.term < uint.Z s.term + 1; omega) $$ [] Hc
    iapply logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
  have Hsnoc := virt_snoc V πc (.ack s.term s.commit)
  have Hfresh' : PromsFresh V (πc ++ [.ack s.term s.commit]) :=
    PromsFresh_snoc V πc _ Hfresh trivial
  imodintro
  iframe Hnc
  iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.ack s.term s.commit])
    (some m.src) Hsname Hidnz Hmode Hfresh' $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] []
    [Hlcm] [Hrd]
  · iapply promsJust_snoc $$ Hpend Hj
  · ipureintro; rw [Hsnoc]; exact Hhist
  · rw [psendMsgs_outbox, padoptLeader_outbox]
    iapply outbox_snoc $$ []
    · iapply outbox_add γ id s _ V πc (.ack s.term s.commit) s.outbox trivial
        (by intro h; cases h) (by intro h; cases h) $$ Hout
    · iapply (outMsgOk_pend γ id (psendMsgs (padoptLeader s m.src) _) _ _ _
        (fun _ => OutPend_follower _ _ _ rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))
      rw [Hsnoc]
      imodintro
      iintro #Hf
      iapply isMessage_appResp $$ [] HackIn
      iapply Hack $$ Hf
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · rw [Hsnoc]
    iapply ownLogGhost_mono γ id (padoptLeader s m.src) _ (some m.src) _ (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

private theorem matchedOk_nonleader (γ : RaftNames) (id : w64) (s : PState) (fp : List EntryM) :
    s.role ≠ .leader → ⊢ matchedOk (GF := GF) γ id s fp := by
  intro H
  unfold matchedOk
  split
  · contradiction
  · exact true_intro

private theorem outbox_eq (γ : RaftNames) (s1 s2 : PState) :
    s2.outbox = s1.outbox →
    ⊢ ([∗list] m ∈ s1.outbox, isMessage (GF := GF) γ m) -∗ [∗list] m ∈ s2.outbox, isMessage γ m := by
  intro H; rw [H]; iintro H; iexact H

private theorem isMessage_vote_inv (γ : RaftNames) (m : Msg) :
    m.ty = .vote →
    ⊢ isMessage (GF := GF) γ m -∗
      ∃ Fc, isCamp γ m.src m.term Fc ∗ ⌜plogLast base0 Fc = entryID.mk m.logterm m.index⌝ ∗
        dynOn γ (campDyn γ m.src m.term Fc) := by
  intro Hty
  unfold isMessage; rw [Hty]
  iintro H; iexact H

private theorem isMessage_voteReq (γ : RaftNames) (id dst t : w64) (last : entryID)
    (F : List EntryM) (cl : List w8) :
    plogLast base0 F = last →
    ⊢ isCamp (GF := GF) γ id t F -∗ dynOn γ (campDyn γ id t F) -∗
      isMessage γ (pvoteReq id dst t last cl) := by
  intro H
  unfold isMessage pvoteReq
  dsimp only
  iintro #Hc #Hd
  iexists F
  iframe Hc Hd
  ipureintro; rw [H]

/-- The received message of a one-message rule. -/
theorem recv_one (γ : RaftNames) (m : Msg) :
    ⊢ ([∗list] m ∈ [m], isMessage (GF := GF) γ m) -∗ isMessage γ m := by
  iintro H
  iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => isMessage (GF := GF) γ m)).1 $$ H

/-- (2026-12-01, T2 phase 4b) The received message of a one-message rule, from the refinement's
received facts (`recvMsg`): its `isMessage`. -/
theorem recvR_one (γ : RaftNames) (m : Msg) :
    ⊢ ([∗list] m ∈ [m], recvMsg (GF := GF) γ m) -∗ isMessage γ m := by
  iintro H
  ihave H := recvMsg_one γ m $$ H
  unfold recvMsg
  icases H with ⟨H, -⟩
  iexact H

/-- (T2 phase 4b) ... and its F3. -/
theorem recvR_oneF (γ : RaftNames) (m : Msg) :
    ⊢ ([∗list] m ∈ [m], recvMsg (GF := GF) γ m) -∗ isMessage γ m ∗ msgF3 γ m := by
  iintro H
  ihave H := recvMsg_one γ m $$ H
  unfold recvMsg
  iexact H
private theorem logRecs_intro (γ : RaftNames) (b : entryID) (es : List EntryM) :
    ⊢ □ (∀ (k : Nat) (x : EntryM),
          ⌜es[k]? = some x ∧ uint.Z b.index' + (k : Int) + 1 < 2 ^ 64⌝ →
          ∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryR (GF := GF) γ x pt) -∗
      logRecs γ b es := by
  iintro #H
  unfold logRecs
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x Hk
  ipure Hk
  split
  · rename_i Hr
    iapply H $$ %k %x
    ipureintro; exact ⟨Hk, Hr⟩
  · itrivial

private theorem logRecs_elem (γ : RaftNames) (b : entryID) (es : List EntryM)
    (k : Nat) (x : EntryM) :
    es[k]? = some x → uint.Z b.index' + (k : Int) + 1 < 2 ^ 64 →
    logRecs (GF := GF) γ b es ⊢ ∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryR γ x pt := by
  intro Hk Hr
  unfold logRecs
  refine (BigSepL.bigSepL_lookup (Φ := fun k e =>
    if uint.Z b.index' + (k : Int) + 1 < 2 ^ 64
    then iprop(∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryR (GF := GF) γ e pt)
    else iprop(True)) Hk).trans ?_
  simp only [Hr, ↓reduceIte]
  exact .rfl
private theorem logRecsC_intro' (γ : RaftNames) (b : entryID) (es : List EntryM) :
    ⊢ □ (∀ (k : Nat) (x : EntryM),
          ⌜es[k]? = some x ∧ uint.Z b.index' + (k : Int) + 1 < 2 ^ 64⌝ →
          ∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryC (GF := GF) γ x pt) -∗
      logRecsC γ b es := by
  iintro #H
  unfold logRecsC
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x Hk
  ipure Hk
  split
  · rename_i Hr
    iapply H $$ %k %x
    ipureintro; exact ⟨Hk, Hr⟩
  · itrivial

private theorem logRecsC_elem (γ : RaftNames) (b : entryID) (es : List EntryM)
    (k : Nat) (x : EntryM) :
    es[k]? = some x → uint.Z b.index' + (k : Int) + 1 < 2 ^ 64 →
    logRecsC (GF := GF) γ b es ⊢ ∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryC γ x pt := by
  intro Hk Hr
  unfold logRecsC
  refine (BigSepL.bigSepL_lookup (Φ := fun k e =>
    if uint.Z b.index' + (k : Int) + 1 < 2 ^ 64
    then iprop(∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryC (GF := GF) γ e pt)
    else iprop(True)) Hk).trans ?_
  simp only [Hr, ↓reduceIte]
  exact .rfl

/-- (2026-10-29, stage U5) An entry's `ev2Rec` from the configuration of its prefix in a full log
`fp ++ es` with the records' cores. -/
private theorem ev2Rec_of_prefix (γ : RaftNames) (b : entryID) (fp es : List EntryM) (k : Nat)
    (x : EntryM) (pt : w64) (M : DecMap) (c : CfgM)
    (Hfull : FullOk b fp) (Hwf : PlogWf b es) (Hk : es[k]? = some x)
    (Hpt : plogTermAt b es (pidx b k) = some pt)
    (Hc : CfgAt γ M ((fp ++ es).take (fp.length + k)) c) (Hj : c.joint = true)
    (Htr : TrNoConf γ x) :
    ⊢ logRecsC (GF := GF) γ base0 fp -∗ logRecsC γ b es -∗ decLb γ M -∗ ev2Rec γ x pt := by
  iintro #Hf #He #HM
  unfold ev2Rec
  isplitr; · ipureintro; exact Htr
  iintro %_
  iexists (fp ++ es).take (fp.length + k), M, c
  isplitr
  · iapply logRecsC_take γ (fp ++ es) (fp.length + k) $$ []
    iapply logRecsC_full γ b fp es Hfull $$ Hf He
  iframe HM
  ipureintro
  have Hlt := (List.getElem?_eq_some_iff.mp Hk).1
  have Hxi := Hwf k x Hk
  have Hlen := Hfull.1
  have Hrng := uint_Z_lt x.Index'
  have HbZ := uint_Z_nonneg b.index'
  have HPl : ((fp ++ es).take (fp.length + k)).length = fp.length + k := by
    rw [List.length_take, List.length_append]; omega
  refine ⟨PlogWf_take _ _ _ (full_wf b fp es Hfull Hwf), by rw [HPl]; push_cast at Hxi ⊢; omega,
    ?_, Hc, Hj⟩
  rw [HPl]
  have HW : uint.Z (W64 ((fp.length + k : Nat) : Int)) = ((fp.length + k : Nat) : Int) :=
    uint_Z_W64 _ (by omega) (by push_cast at Hxi ⊢; omega)
  rw [plogTermAt_take_full _ _ _ (by rw [HW]; push_cast; omega),
    full_term_at b fp es _ Hfull (by rw [HW]; push_cast; omega)]
  have Hp : pidx b k = W64 ((fp.length + k : Nat) : Int) := by
    unfold pidx; congr 1; push_cast; omega
  rw [← Hp]; exact Hpt

private theorem leadLogOwn_leader (γ : RaftNames) (s : PState) (terms : GMap w64 TermRec) :
    s.role = .leader →
    leadLogOwn (GF := GF) γ s terms =
      iprop(∃ γt, ∃ (M : GMap w64 (EntryM × w64)), ∃ l0,
        ⌜terms !! s.term = some ((γt, s.base), l0)⌝ ∗
        ghostMapAuth γt 1 M ∗
        ([∗map] i ↦ e ∈ M, i ↪[γt]□ e) ∗
        ⌜∀ i, (M !! i).isSome → uint.Z i ≤ plogLastIndexZ s.base s.log⌝ ∗
        ⌜l0 <+: s.log⌝ ∗
        leadFrags γt l0 s.log) := by
  intro H; unfold leadLogOwn; rw [H]

private theorem campOwn_leader (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64))
    (s : PState) (F : List EntryM) :
    s.role = .leader →
    campOwn (GF := GF) γ id camps s F =
      iprop(∃ F0, isCamp γ id s.term F0 ∗
       ⌜F0 <+: F ∧ plogLastIndexZ base0 F0 < plogLastIndexZ base0 F ∧
         (plogLast base0 F).term' = s.term⌝) := by
  intro H; unfold campOwn; rw [H]

private theorem acksOk_leader (γ : RaftNames) (s : PState) (acks : GMap (w64 × w64) Unit) :
    s.role = .leader → ⊢ acksOk (GF := GF) γ s acks := by
  intro H; unfold acksOk; rw [H]; exact true_intro
variable [CrashGS GF] in
private theorem campOwn_cand (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64))
    (s : PState) (F : List EntryM) :
    s.role = .candidate → campOwn (GF := GF) γ id camps s F = iprop(⌜camps !! s.term = some (F, s.commit)⌝) := by
  intro H; unfold campOwn; rw [H]

-- END HELPERS (Lean addition)

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- (2026-11-11, trace-check Q8 stage 1 slice 25b) **A won election's last phase, pending**: from the
candidate `s` whose win is registered and whose term log is allocated (`ownRaftGhost_step_win_reg`,
then its wand), given `Step.win`'s remaining premises (the matched map, the broadcast `ms`) and the
receipt `⧖ n` covering the empty entry's index, a basic update to the won state's ghost
(`notes/decisions.md`, "Q8 stage 1 (slice 25b)"): the entry's record (`isEntryR`, the receipt's only
use), the acknowledgements, the commit bound and the read registry of the new term. (`lean` merge,
stage 2: indexed by the configuration `c`, for restart S7.3's premise that a snapshot goes to a voter or
learner of it.) -/
def winPend (γ : RaftNames) (c : CfgM) (id : w64) (s : PState) (md : Bool) : IProp GF :=
  iprop(∀ (mt : GMap w64 w64) (ms : List Msg) (n : Nat),
    ⌜plogLastIndexZ s.base s.log + 1 < 2 ^ 64 ∧ LeaderMatchOk id s mt ∧
      (∀ m ∈ ms, ReplOk id (pwinState id s mt) m) ∧
      (γ.reDyn ≠ none → ∀ m ∈ ms, AppCommitEq (pwinState id s mt) m) ∧
      (∀ m ∈ ms, m.ty = .snap → ∀ T, γ.reTracked = some T → id ∈ T ∧ m.dst ∈ T) ∧
      (∀ m ∈ ms, m.ty = .snap → m.dst ∈ c.voters ∪ c.learners) ∧
      plogLastIndexZ s.base s.log + 1 ≤ (n : Int) + γ.reBoot.length⌝ -∗
    ∀ E, ⌜↑(crashNs γ id) ⊆ E⌝ -∗ notCrashed -∗ ⧖ n ={E}=∗ notCrashed ∗
      ownRaftGhost γ id (psendMsgs (pwinState id s mt) ([pselfAck id (pwinState id s mt)] ++ ms)) md)

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- (2026-11-11, trace-check Q8 stage 1 slice 25b) **`Step.win` in three phases, the first**: the
win's registration (`win_register`, election safety: the commit invariant's registry half open), the
winners' table and the campaign record; it gives the new leader's `isLeader`, its campaign log
`fp ++ s.log` with its records, and its term map's authority, with no term log of its term, lent
out; the authority given back, a basic update (the second phase: the term log allocated, with the
empty entry's fragment) gives the full log `leadFull` of the new term at the candidate's log and the
last phase (`winPend`). A traced caller registers before the `BecomeLeader` line, allocates inside
its `FxPresU` (after the line read the freshness), and records the entry at its `Replicate` line,
with the receipt `appendEntry` raised (`notes/decisions.md`, "Q8 stage 1 (slice 25b)"). -/
theorem ownRaftGhost_step_win_reg (γ : RaftNames) (c : CfgM) (id : w64) (s : PState) :
    s.role = .candidate →
    JQuorum c (granted s.votes) →
    ⊢ notCrashed -∗ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ isLeader γ id s.term ∗
      ∃ fp : List EntryM, ⌜FullOk s.base fp⌝ ∗ isCamp γ id s.term (fp ++ s.log) ∗
        logRecs γ base0 (fp ++ s.log) ∗
        ∃ (γm : GName) (terms : GMap w64 TermRec),
          ⌜γ.reTerms !! id = some γm ∧ terms !! s.term = none⌝ ∗
          cview γ id CrashNames.t (1 : Qp).half terms ∗
          (∀ E, ⌜↑(crashNs γ id) ⊆ E⌝ -∗ notCrashed -∗ cview γ id CrashNames.t (1 : Qp).half terms ={E}=∗
            notCrashed ∗ leadFull γ s.term (fp ++ s.log) ∗ winPend γ c id s md) := by
  intro Hrole Hq
  iintro Hnc #Henv Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  have Hsbnd := bnd_le s kl
  iunfold ownLogGhost at Hlg
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  -- the winning quorum, frozen
  have Hwfree : wins !! s.term = none := by
    cases Ht : wins !! s.term with
    | none => rfl
    | some _ =>
      exfalso
      rcases Hwins_ok s.term (by rw [Ht]; rfl) with Hlt | ⟨-, Hr⟩
      · omega
      · exact absurd Hrole Hr
  rw [campOwn_cand γ id _ s _ Hrole]
  icases Hcown with %Hcownp
  -- the winner's record: its quorum, a joint quorum of its configuration, which is its
  -- committed campaign prefix's (B4: the static one); then its winners-table entry
  -- (2026-10-14, reconfiguration stage B4: election safety at win time, `win_register`)
  -- (2026-10-14, stage B5) and, in the dynamic mode, I1 of the full log at the commit index
  ihave %Hi1 : ⌜γ.reDyn ≠ none → ConfI1 (fp ++ s.log) (uint.Z s.commit).toNat⌝ $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %MR, %HR, #HrR, #HMR⟩)
    · ipureintro; intro h; exact absurd HC.2.2 h
    · icases FullOk_unique γ s.base fpR fp HR.1 Hfull.1 $$ HrR Hfrecs with %Heq
      ipureintro; intro _; rw [← Heq]; exact HR.2.1 (by rw [Hrole]; decide)
  -- the configuration of the winner's campaign prefix, at its commit index
  ihave #HcfgI : iprop(∃ M, ⌜CfgAt γ M ((fp ++ s.log).take (uint.Z s.commit).toNat) c⌝ ∗
      decLb γ M) $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %MR, %HR, #HrR, #HMR⟩)
    · iexists ∅
      isplitr; · ipureintro; exact CfgAt.of_static _ _ HC
      iapply decLb_empty
    · icases FullOk_unique γ s.base fpR fp HR.1 Hfull.1 $$ HrR Hfrecs with %Heq
      iexists MR
      iframe HMR
      ipureintro
      rw [← Heq, ← HR.2.2.2.2.2 Hrole]; exact HR.2.2.2.1
  icases HcfgI with ⟨%Mc, %Hcfg, #HMc⟩
  -- (2026-11-01, durability R5) the campaign record: from a voter's justification (the vote
  -- table, in the commit invariant), entered, so the one of the virtual maps
  obtain ⟨v, Hv⟩ := CfgAt.member Hcfg Hq
  ihave #Hvote := BigSepM.bigSepM_lookup (Φ := fun v (_ : Unit) => isVote (GF := GF) γ v s.term id)
    ((GMap.elem_of_gset _ _).mp Hv) $$ Htally
  imod vote_just_inv γ v s.term id $$ Hinv Hvote with #Hvj
  iunfold voteJust at Hvj
  icases Hvj with ⟨%kv, %dv, %Fv, %Fc, -, #Hcamp0, -⟩
  iunfold isCamp at Hcamp0
  icases Hcamp0 with ⟨%kc, #Hk⟩
  imod slot_campK _ γ id γs V πc s.term Fc kc Hsname slotN_sub_reg crashNs_sub_reg Hfresh
    $$ Hnc Hslot Hvirt Hk with ⟨Hnc, Hvirt, %Hcin⟩
  obtain ⟨Hcv, Hnopend⟩ := Hcin
  have Hpair : ((fp ++ s.log, s.commit) : List EntryM × w64) = (Fc, kc) :=
    Option.some.inj (Hcownp.symm.trans Hcv)
  simp only [Prod.mk.injEq] at Hpair
  obtain ⟨rfl, rfl⟩ := Hpair
  ihave #Hcown : isCamp γ id s.term (fp ++ s.log) $$ []
  · unfold isCamp; iexists s.commit; iexact Hk
  -- the winning quorum, frozen (2026-11-21: the authority in the crash invariant, the key's
  -- campaign with it)
  ihave #Hck0 : campKey γ id s.term $$ []
  · unfold campKey; iexists _, _; iexact Hk
  imod cview_insert (⊤ \ ↑(raftRegN γ)) γ id CrashNames.w γ.reWins (crashLens_w γ id) wins γw s.term
      (granted s.votes) crashNs_sub_reg Hwname Hwfree $$ Hnc Hwins Hck0 with ⟨Hnc, Hwins, #Hwf⟩
  have HnoPend : ¬ OutPend id s πc := fun h => by
    obtain ⟨F', k', hin⟩ := h.2 Hrole
    exact Hnopend F' k' hin
  ihave #Hcore : isWinCore γ id s.term c (granted s.votes) $$ []
  · unfold isWinCore
    iexists γw, (fp ++ s.log), s.commit, Mc
    iframe Hk Hwf Htally HMc
    ipureintro; exact ⟨Hwname, Hq, Hcfg⟩

  imod win_register γ id s.term c (granted s.votes) $$ Hinv Hcore with #Hwin
  ihave #Hnewlead : isLeader γ id s.term $$ []
  · unfold isLeader; iexists _; iexact Hwin
  obtain ⟨Hwf, Hbc, Hcl⟩ := Hlog_ok
  obtain ⟨Hfp, Hwl, Htle⟩ := Hfull
  have HwF : PlogWf base0 (fp ++ s.log) := full_wf _ _ _ Hfp Hwl
  have Hfree : terms !! s.term = none := by
    cases Ht : terms !! s.term with
    | none => rfl
    | some _ =>
      exfalso
      rcases Hterms_ok s.term (by rw [Ht]; rfl) with Hlt | ⟨-, Hr⟩
      · omega
      · exact absurd Hrole Hr
  imodintro
  iframe Hnc
  isplitr
  · iexact Hnewlead
  iexists fp
  isplitr
  · ipureintro; exact Hfp
  isplitr
  · iexact Hcown
  isplitr
  · iapply logRecs_full γ s.base fp s.log Hfp $$ Hfrecs Hrecs
  iexists γm, terms
  isplitr
  · ipureintro; exact ⟨Htname, Hfree⟩
  isplitl [Hterms]
  · iexact Hterms
  -- the second phase: the term log, holding the leader's entry
  iintro %Ew %HEw Hnc Hterms
  obtain ⟨e, He⟩ : ∃ e, pleaderEntry s = e := ⟨_, rfl⟩
  obtain ⟨pt0, Hpt⟩ : ∃ pt0, (plogLast s.base s.log).term' = pt0 := ⟨_, rfl⟩
  imod ghost_map_alloc (GF := GF) ({[e.Index' := (e, pt0)]} : GMap w64 (EntryM × w64)) with
    ⟨%γt, Htauth, Htel⟩
  ihave Htel := BigSepM.bigSepM_lookup (Φ := fun i (x : EntryM × w64) => iprop(i ↪[γt] x))
    (GMap.lookup_singleton_eq e.Index' (e, pt0)) $$ Htel
  imod ghostMapElem_persist $$ Htel with #Htel
  imod cview_insert Ew γ id CrashNames.t γ.reTerms (crashLens_t γ id) terms γm s.term
      ((γt, s.base), s.log) HEw Htname Hfree $$ Hnc Hterms Hck0 with ⟨Hnc, Hterms, #Htnew⟩
  ihave #Htl : isTermLog γ id s.term γt s.base s.log $$ []
  · unfold isTermLog; iexists γm; isplitr
    · ipureintro; exact Htname
    · iexact Htnew
  -- the full log of the new term, at the candidate's log
  ihave #Hp1 : leadPrefix γ id s.term s.base s.log $$ []
  · unfold leadPrefix
    isplitr
    · iexact Hnewlead
    iexists γt, s.log
    iframe Htl Hrecs
    isplitr
    · ipureintro; exact ⟨PlogWf_wfR _ _ Hwl, List.prefix_refl _⟩
    · unfold leadFrags
      iapply BigSepL.bigSepL_forall_elim
      iintro %k %x Hk
      ipure Hk
      have : ¬ s.log.length ≤ k := by have := (List.getElem?_eq_some_iff.mp Hk).1; omega
      simp only [this, ↓reduceIte]
      itrivial
  ihave #Hpf1 : lpfull γ id s.term s.base s.log fp $$ []
  · unfold lpfull
    iexists (fp ++ s.log)
    iframe Hcown Hfrecs
    ipureintro
    exact ⟨Hfp, List.prefix_refl _, Hwl, fun j x Hx => (Htle j x Hx).1⟩
  ihave #Hfull1 := leadFull_intro $$ Hp1 Hpf1
  imodintro
  iframe Hnc
  isplitr
  · iexact Hfull1
  -- the last phase: the entry's record, with the receipt
  iunfold winPend
  iintro %mt %ms %n %Hpre %Ep %HEp Hnc #Hrcpt
  obtain ⟨Hnw, Hmt, Hms, Hce, Htr, Hdc, Hrb⟩ := Hpre
  obtain ⟨Hmid, Hmoth⟩ := Hmt
  have Hs2log : (pwinState id s mt).log = s.log ++ [pleaderEntry s] := rfl
  have Hs2out : (pwinState id s mt).outbox = s.outbox := rfl
  have Hs2term : (pwinState id s mt).term = s.term := rfl
  have Hs2vote : (pwinState id s mt).vote = s.vote := rfl
  have Hs2votes : (pwinState id s mt).votes = ∅ := rfl
  have Hs2role : (pwinState id s mt).role = .leader := rfl
  have Hs2commit : (pwinState id s mt).commit = s.commit := rfl
  have Hs2base : (pwinState id s mt).base = s.base := rfl
  have Hs2matched : (pwinState id s mt).matched = mt := rfl
  have Hs2rd : (pwinState id s mt).rd = rdNL s.rd := rfl
  rw [He] at Hs2log
  generalize pwinState id s mt = s2 at Hs2log Hs2out Hs2term Hs2vote Hs2votes Hs2role Hs2commit Hs2base Hs2matched Hs2rd Hms Hce ⊢
  have Hcnt := rdCount_replOk id s2 ms Hms
  have Hpo := propsOf_replOk id s2 ms Hms
  generalize HL : plogLastIndexZ s.base s.log = L at Hnw Hcl Hrb
  have HL0 : 0 ≤ L := by rw [← HL]; exact plogLastIndexZ_nonneg _ _
  have HLF : plogLastIndexZ base0 (fp ++ s.log) = L := by rw [← HL]; exact full_last_index _ _ _ Hfp
  have HlastF : plogLast base0 (fp ++ s.log) = plogLast s.base s.log := full_last _ _ _ Hfp
  have Heidx : uint.Z e.Index' = L + 1 := by
    rw [← He]
    have := stamp_index_eq L 0 HL0 (by omega)
    unfold pleaderEntry stamp plastIndex
    rw [HL]; dsimp only
    rw [this]; omega
  have Hpt0 : uint.Z pt0 < uint.Z s.term := by
    rw [← Hpt]
    have Hlt := plogTermAt_last base0 (fp ++ s.log) HwF
    rw [HlastF] at Hlt
    exact (Htle _ _ Hlt).2 Hrole
  have Heterm : e.Term' = s.term := by rw [← He]; rfl
  ihave #He : isEntryR γ e pt0 $$ []
  · unfold isEntryR
    ileft
    iexists id, γt, s.base, s.log, (fp ++ s.log)
    rw [Heterm]
    iframe Hnewlead Htl Hcown Htel
    isplitr
    · ipureintro
      unfold PtOk
      rw [HLF, Heidx, HlastF, Hpt]
      exact ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩
    -- a new leader's own entry: no bytes (2026-10-10; D6: until then the zero slice)
    isplitr
    · unfold entData
      iexists none
      simp only [entDataIs, propDataIs]
      ipureintro
      rw [← He]; exact ⟨⟨rfl, Or.inl rfl⟩, CCDecodes_normal _⟩
    -- (2026-10-18, D19b stage 5) its index is covered by the receipt
    isplitr
    · iapply (preceipt_mono (GF := GF) (show (uint.Z e.Index').toNat - γ.reBoot.length ≤ n by
        omega))
      iexact Hrcpt
    -- (2026-10-29, stage U5) a normal entry; (2026-11-12, G3 (a)) so no conf entry
    unfold ev2Rec
    isplitr; · ipureintro; exact TrNoConf.of_normal γ (by rw [← He]; rfl)
    iintro %Hc
    exfalso
    have h2 := Hc.2.2
    have h0 : e.Type' = W32 0 := by rw [← He]; rfl
    rw [h0] at h2
    revert h2; word
  have Hwl2 : PlogWf s.base s2.log := by
    rw [Hs2log]
    refine (PlogWf_app _ _ _).mpr ⟨Hwl, fun k x Hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at Hk
      subst Hk
      rw [Heidx, ← HL]; unfold plogLastIndexZ; push_cast; omega
    | succ k => simp at Hk
  have HF2 : fp ++ s2.log = (fp ++ s.log) ++ [e] := by rw [Hs2log, List.append_assoc]
  have HwF2 : PlogWf base0 (fp ++ s2.log) := full_wf s.base fp s2.log Hfp Hwl2
  have HLF2 : plogLastIndexZ base0 (fp ++ s2.log) = L + 1 := by
    rw [HF2]; unfold plogLastIndexZ at HLF ⊢
    rw [List.length_append]; push_cast; simp at HLF ⊢; omega
  have HkeepF : ∀ j : w64, (plogTermAt base0 (fp ++ s.log) j).isSome →
      plogTermAt base0 (fp ++ s2.log) j = plogTermAt base0 (fp ++ s.log) j := by
    intro j Hj
    rw [HF2]
    apply plogTermAt_app_l
    cases Hx : plogTermAt base0 (fp ++ s.log) j with
    | none => rw [Hx] at Hj; cases Hj
    | some x => exact (plogTermAt_some_range _ _ _ _ Hx).2
  have HtF2 : ∀ (j x : w64), plogTermAt base0 (fp ++ s2.log) j = some x →
      uint.Z x ≤ uint.Z s.term := by
    intro j x Hx
    have Hj := (plogTermAt_some_range _ _ _ _ Hx).2
    rw [HLF2] at Hj
    by_cases Hle : uint.Z j ≤ L
    · rw [HF2, plogTermAt_app_l _ _ _ _ (by rw [HLF]; exact Hle)] at Hx
      exact (Htle _ _ Hx).1
    · rw [HF2, plogTermAt_app_r _ _ _ _ (by rw [HLF]; omega)] at Hx
      have : (uint.Z j - plogLastIndexZ base0 (fp ++ s.log) - 1).toNat = 0 := by rw [HLF]; omega
      rw [this] at Hx
      simp only [List.getElem?_cons_zero, Option.map_eq_map, Option.map_some, Option.some.injEq] at Hx
      rw [← Hx, Heterm]; exact Int.le_refl _
  have HbZ := uint_Z_nonneg s.base.index'
  have HlenL : uint.Z s.base.index' + (s.log.length : Int) = L := by rw [← HL]; rfl
  ihave #Hrecs2 : logRecs γ s.base s2.log $$ []
  · rw [Hs2log]
    iapply logRecs_intro
    imodintro
    iintro %k %x Hk
    ipure Hk
    obtain ⟨Hk, Hr⟩ := Hk
    by_cases Hkl : k < s.log.length
    · rw [List.getElem?_append_left Hkl] at Hk
      icases logRecs_elem γ s.base s.log k x Hk Hr $$ Hrecs with ⟨%pt, %Hpt', #Hx⟩
      iexists pt
      iframe Hx
      ipureintro
      rw [plogTermAt_app_l]
      · exact Hpt'
      · unfold pidx plogLastIndexZ; rw [uint_Z_W64 _ (by omega) (by omega)]; omega
    · rw [List.getElem?_append_right (by omega)] at Hk
      have Hk0 : k - s.log.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp Hk).1; simp at this; omega
      rw [Hk0] at Hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at Hk
      subst Hk
      iexists pt0
      iframe He
      ipureintro
      have Hp : pidx s.base k = W64 L := by unfold pidx; congr 1; omega
      rw [Hp, plogTermAt_app_l _ _ _ _ (by rw [uint_Z_W64 _ HL0 (by omega), HL]; exact Int.le_refl _),
        ← HL, plogTermAt_last_r _ _ Hwf (by omega), Hpt]
  ihave #HrF2 := logRecs_full γ s.base fp s2.log Hfp $$ Hfrecs Hrecs2
  ihave #Hlf2 : leadFrags γt s.log s2.log $$ []
  · rw [Hs2log]
    unfold leadFrags
    iapply (BigSepL.bigSepL_append (Φ := fun k (e : EntryM) =>
      if s.log.length ≤ k then iprop(∃ pt : w64, e.Index' ↪[γt]□ ((e, pt) : EntryM × w64))
      else iprop(True))).2
    isplitr
    · iapply BigSepL.bigSepL_forall_elim
      iintro %k %x Hk
      ipure Hk
      have : ¬ s.log.length ≤ k := by have := (List.getElem?_eq_some_iff.mp Hk).1; omega
      simp only [this, ↓reduceIte]
      itrivial
    · iapply (BigSepL.bigSepL_singleton (Φ := fun k (e : EntryM) =>
        if s.log.length ≤ k + s.log.length
        then iprop(∃ pt : w64, e.Index' ↪[γt]□ ((e, pt) : EntryM × w64))
        else iprop(True))).2
      simp only [Nat.zero_add, Nat.le_refl, ↓reduceIte]
      iexists pt0
      iexact Htel
  ihave #Hp2 : leadPrefix γ id s2.term s2.base s2.log $$ []
  · unfold leadPrefix
    rw [Hs2term, Hs2base]
    isplitr
    · iexact Hnewlead
    iexists γt, s.log
    iframe Htl Hrecs2 Hlf2
    ipureintro
    exact ⟨PlogWf_wfR _ _ Hwl2, by rw [Hs2log]; exact List.prefix_append _ _⟩
  ihave #Hpf2 : lpfull γ id s2.term s2.base s2.log fp $$ []
  · unfold lpfull
    rw [Hs2term, Hs2base]
    iexists (fp ++ s.log)
    iframe Hcown Hfrecs
    ipureintro
    exact ⟨Hfp, by rw [HF2]; exact List.prefix_append _ _, Hwl2, HtF2⟩
  ihave #Hfull2 := leadFull_intro $$ Hp2 Hpf2
  ihave #Hnewlead2 : isLeader γ id s2.term $$ []
  · rw [Hs2term]; iexact Hnewlead
  ihave #Hcommit2 : commitIn γ (fp ++ s2.log) s2.commit s2.term $$ []
  · rw [Hs2commit, Hs2term]
    iapply commitIn_agree γ (fp ++ s.log) _ s.commit s.term s.term (Int.le_refl _)
      (HkeepF s.commit (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _,
        by rw [HLF]; exact Hcl⟩))
      (take_of_prefix (by rw [HF2]; exact List.prefix_append _ _)
        (by unfold plogLastIndexZ at HLF; rw [base0_index] at HLF; omega)) $$ Hcommit
  ihave #Hbase2 : baseOk γ s2.base $$ []
  · rw [Hs2base]; iexact Hbase
  have Hbnd2 : bnd s2 (some id) = uint.Z s.term + 1 := by unfold bnd; rw [Hs2term]
  -- the two acknowledgements, with their histories
  ihave #Hhnew : ∀ i : w64, ⌜uint.Z i ≤ L + 1⌝ -∗ hist γ (fp ++ s2.log) s2.term i (bnd s2 (some id)) $$ []
  · iintro %i %Hi
    rw [Hbnd2]
    iapply hist_of_agree γ (fp ++ s2.log) (fp ++ s2.log) s2.term i _ HwF2
      (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by rw [HLF2]; exact Hi⟩)
      rfl $$ HrF2
    unfold okL
    ileft
    iexists s2.term
    isplitr
    · ipureintro; rw [Hs2term]; omega
    · iexact Hfull2
  ihave #Hhists2 : histsOk γ s2 (some id) (fp ++ s2.log) (virt V πc).acks $$ []
  · unfold histsOk
    rw [Hbnd2]
    iapply BigSepM.bigSepM_impl $$ Hhists
    imodintro
    iintro %k %u %Hk #Hk
    iapply hist_mono γ (fp ++ s2.log) k.1 k.2 (bnd s kl) (uint.Z s.term + 1) Hsbnd
    iapply hist_keep γ (fp ++ s.log) _ k.1 k.2 (bnd s kl) (fun j _ hj => HkeepF j hj) $$ Hk
  ihave #Hvlogs2 : vlogsOk γ s2 (virt V πc).acks (virt V πc).vlogs $$ []
  · rw [show vlogsOk (GF := GF) γ s2 (virt V πc).acks (virt V πc).vlogs = vlogsOk γ s (virt V πc).acks (virt V πc).vlogs by unfold vlogsOk; rw [Hs2term]]
    iexact Hvlogs_ok
  have HplZ : uint.Z (plastIndex s) = L := by
    unfold plastIndex; rw [HL, uint_Z_W64 _ HL0 (by omega)]
  have HLs2 : plogLastIndexZ s2.base s2.log = L + 1 := by
    rw [Hs2base, Hs2log]; unfold plogLastIndexZ at HL ⊢
    rw [List.length_append]; simp at HL ⊢; omega
  have HplZ2 : uint.Z (plastIndex s2) = L + 1 := by
    unfold plastIndex; rw [HLs2, uint_Z_W64 _ (by omega) (by omega)]
  have Hevs2 : EvsOk s2.term (virt V πc) := by rw [Hs2term]; exact Hevs
  ihave #Hcmt2 : isCommitted γ (cprefix fp s2) $$ []
  · rw [show cprefix fp s2 = (fp ++ s.log ++ [e]).take (uint.Z s.commit).toNat by
        unfold cprefix; rw [Hs2log, Hs2commit, List.append_assoc]]
    rw [cprefix_app fp s [e] (by
      have := Hfp.1
      rw [List.length_append]; push_cast; omega)]
    iexact Hcmt
  -- (restart S7.3) the configuration is a committed log's
  ihave #Hcc := cfgCommitted_of_env γ id c s fp Hfp $$ Henv Hfrecs Hcmt
  -- the log ghost state of the new leader
  have Hterms_ok' : TermsOk (<[s.term := ((γt, s.base), s.log)]> terms) s2 := by
    intro t Ht
    rw [Hs2term, Hs2role]
    by_cases Htt : t = s.term
    · right; exact ⟨Htt, by decide⟩
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm Htt)] at Ht
      rcases Hterms_ok t Ht with Hlt | ⟨-, Hr⟩
      · left; exact Hlt
      · exact absurd Hrole Hr
  have Hwins_ok' : WinsOk (<[s.term := granted s.votes]> wins) s2 := by
    intro t Ht
    rw [Hs2term, Hs2role]
    by_cases Htt : t = s.term
    · right; exact ⟨Htt, by decide⟩
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm Htt)] at Ht
      rcases Hwins_ok t Ht with Hlt | ⟨-, Hr⟩
      · left; exact Hlt
      · exact absurd Hrole Hr
  have Hacks_term' : AcksTerm s2 (virt V πc).acks := by
    intro k Hk; rw [Hs2term]; exact Hacks_term k Hk
  have Hlacks' : LeadAcksOk s2 (virt V πc).acks := by
    refine ⟨fun hc => (by rw [Hs2role] at hc; cases hc), fun _ j hj => ?_⟩
    rw [Hs2term, Hlacks.1 Hrole j] at hj
    cases hj
  have Hlog_ok' : LogOk s2 := by
    refine ⟨PlogWf_wfR _ _ (by rw [Hs2base]; exact Hwl2), by rw [Hs2base, Hs2commit]; exact Hbc, ?_⟩
    rw [HLs2, Hs2commit]; omega
  have Hfull' : FullOk s2.base fp ∧ PlogWf s2.base s2.log ∧ TermsLe s2 (fp ++ s2.log) := by
    refine ⟨by rw [Hs2base]; exact Hfp, by rw [Hs2base]; exact Hwl2, fun j x Hx => ?_⟩
    rw [Hs2term, Hs2role]
    exact ⟨HtF2 j x Hx, fun h => by cases h⟩
  have Hcamps_ok' : ∀ T, ((virt V πc).camps !! T).isSome → uint.Z T ≤ uint.Z s2.term := by
    intro T HT; rw [Hs2term]; exact Hcamps_ok T HT
  ihave #Hcown2 : campOwn γ id (virt V πc).camps s2 (fp ++ s2.log) $$ []
  · rw [campOwn_leader γ id _ s2 _ Hs2role, Hs2term]
    iexists (fp ++ s.log)
    iframe Hcown
    ipureintro
    refine ⟨by rw [HF2]; exact List.prefix_append _ _, by rw [HLF, HLF2]; omega, ?_⟩
    rw [HF2]
    unfold plogLast
    rw [List.getLast?_append]
    simp only [List.getLast?_singleton, Option.some_or]
    exact Heterm
  ihave #Hclink2 : campLink γ id (virt V πc).camps s2.term (fp ++ s2.log) $$ []
  · rw [Hs2term]
    iapply campLink_prefix γ id _ s.term _ _ (by rw [HF2]; exact List.prefix_append _ _) $$ Hclink
  ihave Htlog' : leadLogOwn γ s2 (<[s.term := ((γt, s.base), s.log)]> terms) $$ [Htauth]
  · rw [leadLogOwn_leader γ s2 _ Hs2role, Hs2term, Hs2base]
    iexists γt, ({[e.Index' := (e, pt0)]} : GMap w64 (EntryM × w64)), s.log
    iframe Htauth Hlf2
    isplitr
    · ipureintro; exact GMap.lookup_insert_eq _ _ _
    isplitr
    · unfold GMap.singleton
      iapply (BigSepM.bigSepM_insert (Φ := fun i (x : EntryM × w64) => iprop(i ↪[γt]□ x))
        (GMap.lookup_empty _)).2
      isplitr
      · iexact Htel
      · iapply BigSepM.bigSepM_empty.2; iempintro
    ipureintro
    refine ⟨fun i Hi => ?_, by rw [Hs2log]; exact List.prefix_append _ _⟩
    by_cases Hie : i = e.Index'
    · rw [Hie, Heidx, ← Hs2base, HLs2]; exact Int.le_refl _
    · rw [GMap.lookup_singleton_ne _ (Ne.symm Hie)] at Hi; cases Hi
  ihave #Hmatched' : matchedOk γ id s2 fp $$ []
  · iapply matchedOk_leader_intro γ id s2 fp Hs2role
    rw [Hs2matched, Hs2term]
    iapply BigSepM.bigSepM_forall_elim
    iintro %v' %x %Hv'
    by_cases Hvid : v' = id
    · have Hv'' : mt !! id = some x := by rw [← Hvid]; exact Hv'
      rw [Hmid] at Hv''; cases Hv''
      iright; ipureintro
      refine ⟨Hvid, by rw [HplZ, HLF2]; omega, fun j y Hj Hy => ?_⟩
      rw [HplZ] at Hj
      have Hs : (plogTermAt base0 (fp ++ s.log) j).isSome :=
        plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by rw [HLF]; exact Hj⟩
      rw [HkeepF j Hs] at Hy
      exact (Htle j y Hy).2 Hrole
    · rw [Hmoth v' x Hvid Hv']
      ileft; unfold isAcked; ileft; ipureintro; rfl
  ihave #Hacks_ok' : acksOk γ s2 (virt V πc).acks $$ []
  · iapply acksOk_leader γ s2 _ Hs2role
  ihave #Hcommit' := Hcommit2
  ihave #Hck : campKey γ id s.term $$ []
  · unfold campKey; iexists _, _; iexact Hk
  ihave #Htfrags' : ([∗map] t ↦ x ∈ <[s.term := ((γt, s.base), s.log)]> terms,
      t ↪[γm]□ x ∗ campKey γ id t) $$ []
  · iapply (BigSepM.bigSepM_insert (Φ := fun t (x : TermRec) => iprop(t ↪[γm]□ x ∗ campKey γ id t))
      Hfree).2
    isplitr
    · iframe Htnew Hck
    · iexact Htfrags
  ihave #Hkl' : klOk γ id s2 (some id) $$ []
  · unfold klOk
    isplitr
    · iexists (granted s.votes)
      rw [Hs2term]
      iframe Hwin
      ipureintro
      intro Hv; exfalso; apply Hidnz
      rw [← Hv, Hs2vote]; exact (Hrole_ok.1 (by rw [Hrole]; intro h; cases h)).symm
    · ipureintro; intro _; rfl
  ihave #Hrecs2' : logRecs γ s2.base s2.log $$ []
  · rw [Hs2base]; iexact Hrecs2
  icases bootIn_nonfol γ id s _ (by rw [Hrole]; decide) $$ Hboot with %Hboot0
  ihave #Hboot' : bootIn (GF := GF) γ id s2 (fp ++ s2.log) $$ []
  · unfold bootIn; ileft; ipureintro
    rw [Hs2log, Hs2commit, ← List.append_assoc]
    exact ⟨Hboot0.1.trans (List.prefix_append _ _), Hboot0.2⟩
  ihave #Hwfrags' : ([∗map] t ↦ q ∈ <[s.term := granted s.votes]> wins,
      t ↪[γw]□ q ∗ campKey γ id t) $$ []
  · iapply (BigSepM.bigSepM_insert (Φ := fun t (q : GSet w64) => iprop(t ↪[γw]□ q ∗ campKey γ id t))
      Hwfree).2
    isplitr
    · iframe Hwf Hck
    · iexact Hwfrags
  ihave Hlg : ownLogGhost γ id s2 (some id) (virt V πc) $$ [Hterms Htlog' Hwins]
  · unfold ownLogGhost
    iexists γm, (<[s.term := ((γt, s.base), s.log)]> terms), fp, γw,
      (<[s.term := granted s.votes]> wins)
    iframe % # ∗
  -- the self-acknowledgement of the new last index, pending (its message is self-addressed)
  icases ownLogGhost_ack_at γ id s2 (some id) (virt V πc) (plastIndex s2) s.term Hs2term
      (by rw [Hs2role]; decide) (fun _ => by rw [HplZ2, HLs2]; exact Int.le_refl _) $$ [] [] [] Hlg
    with ⟨Hlg, #Hj, #Hack⟩
  · rw [← Hs2term]
    iapply ackInF_intro γ id s2.term s2.base s2.log fp _
      (plogTermAt_in_range _ _ _ ⟨by rw [HplZ2, Hs2base]; omega, by rw [HplZ2, HLs2]; exact Int.le_refl _⟩)
      $$ Hp2 Hpf2
  · unfold ackOk
    iintro %_
    iapply ackAgree_intro γ s2.base s2.log s2.term (plastIndex s2) id s2.base s2.log fp
      (by rw [HplZ2, HLs2]; exact Int.le_refl _)
      (plogTermAt_in_range _ _ _ ⟨by rw [HplZ2, Hs2base]; omega, by rw [HplZ2, HLs2]; exact Int.le_refl _⟩)
      rfl $$ Hp2 Hpf2
  · iintro %fp' %Hf' #Hfr' -
    icases FullOk_unique γ s2.base fp' fp Hf'.1 (by rw [Hs2base]; exact Hfp) $$ Hfr' Hfrecs with %He'
    subst He'
    iapply Hhnew; ipureintro; omega
  have Hwl2' : PlogWfR s2.base s2.log := by rw [Hs2base]; exact PlogWf_wfR _ _ Hwl2
  -- the commit lower bound of the new term (2026-10-12)
  imod lcmOwn_win Ep γ id s s2 HEp Hrole Hs2role Hs2term
    (by rw [Hs2commit]; exact Int.le_refl _) $$ Hnc [$Hck $Hlcm] with ⟨Hnc, Hlcm⟩
  -- the read registry of the new term (2026-10-13)
  imod rdOwn_win Ep γ id s (psendMsgs s2 ([pselfAck id s2] ++ ms)) HEp
    Hrole Hs2role
    Hs2term Hs2rd
    (by
      show rdCount (s2.outbox ++ ([pselfAck id s2] ++ ms)) ≤ rdCount s.outbox
      rw [rdCount_append, rdCount_append, rdCount_singleton, Hs2out, Hcnt]
      simp [pselfAck])
    (by
      show (propsOf (s2.outbox ++ ([pselfAck id s2] ++ ms))).Subperm (propsOf s.outbox)
      rw [propsOf_append, propsOf_append, Hs2out, Hpo]
      simp [propsOf_cons, pselfAck, list_subperm_self]) $$ Hnc [$Hck $Hrd] with ⟨Hnc, Hrd⟩
  have Hsnoc := virt_snoc V πc (.ack s.term (plastIndex s2))
  have Hfresh' : PromsFresh V (πc ++ [.ack s.term (plastIndex s2)]) :=
    PromsFresh_snoc V πc _ Hfresh trivial
  imodintro
  iframe Hnc
  iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.ack s.term (plastIndex s2)]) (some id) Hsname Hidnz
    Hmode Hfresh' $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · iapply promsJust_snoc $$ Hpend Hj
  · ipureintro
    rw [Hsnoc]
    exact VoteHistOk_eq (virt V πc).voted s _ Hhist (by show s2.term = s.term; exact Hs2term)
      (by show s2.vote = s.vote; exact Hs2vote)
  · rw [psendMsgs_outbox, Hs2out]
    iapply outbox_app $$ [] []
    · rw [Hsnoc]
      iapply outbox_mono γ id s _ πc _ (virt V πc) _ s.outbox
        (DurLe_add _ (.ack s.term (plastIndex s2)) trivial)
        (fun h => absurd h HnoPend) $$ Hout
    iapply outbox_app $$ [] []
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => outMsgOk (GF := GF) γ id _ _ _ m)).2
      iapply outMsgOk_self γ id _ _ _ _ rfl (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      rw [Hsnoc]
      imodintro
      iintro #Hf
      unfold pselfAck
      rw [Hs2term]
      iapply isMessage_appResp $$ [] []
      · iapply Hack $$ Hf
      · -- the new leader's own log (stage R8a)
        unfold ackIn; iright
        iexists id, s2.base, s2.log
        iframe Hp2
        ipureintro; rw [HplZ2, HLs2]; exact Int.le_refl _
    · iapply outbox_intro
      iapply BigSepL.bigSepL_forall_elim
      iintro %k %x %Hk
      iapply replOk_message γ id s2 x fp c Hwl2' (Hms x (List.mem_of_getElem? Hk)) Hidnz
        (fun hD hty => by
          rw [Hce hD x (List.mem_of_getElem? Hk) hty, HF2, Hs2commit]
          exact ConfI1_snoc (Hi1 hD) (by rw [← He]; exact not_isConfEnt_zero))
        (Htr x (List.mem_of_getElem? Hk)) (Hdc x (List.mem_of_getElem? Hk)) $$
        Hcc Hnewlead2 Hp2 Hpf2 Hrecs2' Hcommit2 Hbase2 Hcmt2
  · iapply tally_empty γ id _ (by show s2.votes = ∅; exact Hs2votes)
  · unfold leaderWit
    simp only [psendMsgs_role, Hs2role, psendMsgs_term]
    iexact Hnewlead2
  · rw [Hsnoc]
    iapply ownLogGhost_mono γ id s2 _ (some id) _ (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro
    intro Hr; exfalso; apply Hr; show s2.role = .leader; exact Hs2role
  · ipureintro
    intro h
    have h' : s2.role = .follower := h
    rw [Hs2role] at h'; cases h'
  · ipureintro
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · show s2.vote = id
      rw [Hs2vote]; exact Hrole_ok.1 (by rw [Hrole]; intro h; cases h)
    · have h' : s2.role = .candidate := h
      rw [Hs2role] at h'; cases h'
  · lcm_mono
  · iexact Hrd
  · have Hes : ∀ e' ∈ [e], e'.Term' = s2.term ∧
        plogTermAt base0 (fp ++ s2.log) e'.Index' = some e'.Term' := by
      intro e' he'
      rw [List.mem_singleton.1 he']
      refine ⟨by rw [Hs2term, Heterm], ?_⟩
      rw [HF2, plogTermAt_app_r _ _ _ _ (by rw [HLF, Heidx]; omega)]
      have h0 : (uint.Z e.Index' - plogLastIndexZ base0 (fp ++ s.log) - 1).toNat = 0 := by
        rw [HLF, Heidx]; omega
      rw [h0]
      simp
    iapply durWit_append_self γ id s _ [e] (fp ++ s2.log) s2.term ?_ ?_ ?_ ?_ Hes $$ Hdw Hfull2
    all_goals first | exact Hs2base | exact Hs2log | rfl | (rw [Hs2term]; exact Int.le_refl _)

variable [CrashGS GF] in
/-- (2026-11-11, trace-check Q8 stage 1 slice 25b) **The last phase of a win, taken**: `winPend`'s
elimination, at the matched map `mt`, the broadcast `ms` and the receipt `⧖ n` covering the empty
entry's index (a traced caller's, at the empty entry's `Replicate` line, with `appendEntry`'s receipt). -/
theorem ownRaftGhost_step_win_entry (E : CoPset) (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (mt : GMap w64 w64) (ms : List Msg) (n : Nat) :
    plogLastIndexZ s.base s.log + 1 < 2 ^ 64 →
    LeaderMatchOk id s mt →
    (∀ m ∈ ms, ReplOk id (pwinState id s mt) m) →
    (γ.reDyn ≠ none → ∀ m ∈ ms, AppCommitEq (pwinState id s mt) m) →
    (∀ m ∈ ms, m.ty = .snap → ∀ T, γ.reTracked = some T → id ∈ T ∧ m.dst ∈ T) →
    -- (restart S7.3, 2026-11-14) a snapshot to a voter or learner of the configuration
    (∀ m ∈ ms, m.ty = .snap → m.dst ∈ c.voters ∪ c.learners) →
    plogLastIndexZ s.base s.log + 1 ≤ (n : Int) + γ.reBoot.length →
    ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ ⧖ n -∗ winPend (GF := GF) γ c id s md ={E}=∗ notCrashed ∗
      ownRaftGhost γ id (psendMsgs (pwinState id s mt) ([pselfAck id (pwinState id s mt)] ++ ms)) md := by
  intro Hnw Hmt Hms Hce Htr Hdc Hrb HE
  have Hpre := And.intro Hnw (And.intro Hmt (And.intro Hms (And.intro Hce (And.intro Htr
    (And.intro Hdc Hrb)))))
  iintro Hnc #Hrcpt Hp
  iunfold winPend at Hp
  iapply Hp $$ %mt %ms %n %Hpre %E %HE Hnc Hrcpt

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- `Step.win`: allocate the term log -- recording the candidate's base and log, and
holding the leader's entry -- and acknowledge the old and the new last index. (2026-11-11, trace-check
Q8 stage 1 slice 25b) The composition of its three phases: the registration
(`ownRaftGhost_step_win_reg`), the term log (its wand) and the entry's record
(`ownRaftGhost_step_win_entry`). -/
theorem ownRaftGhost_step_win (γ : RaftNames) (c : CfgM) (id : w64)
    (s : PState) (mt : GMap w64 w64) (ms : List Msg) (n : Nat) :
    s.role = .candidate →
    JQuorum c (granted s.votes) →
    plogLastIndexZ s.base s.log + 1 < 2 ^ 64 →
    LeaderMatchOk id s mt →
    (∀ m ∈ ms, ReplOk id (pwinState id s mt) m) →
    -- (2026-10-14, stage B5) in the dynamic mode, an `MsgApp` carries the commit index
    (γ.reDyn ≠ none → ∀ m ∈ ms, AppCommitEq (pwinState id s mt) m) →
    -- (D19p, 2026-10-18) a snapshot's sender and receiver within the tracked bound
    (∀ m ∈ ms, m.ty = .snap → ∀ T, γ.reTracked = some T → id ∈ T ∧ m.dst ∈ T) →
    -- (restart S7.3, 2026-11-14) a snapshot to a voter or learner of the configuration
    (∀ m ∈ ms, m.ty = .snap → m.dst ∈ c.voters ∪ c.learners) →
    -- (2026-10-18, D19b stage 5) the new entry's index is covered by the receipt `⧖ n`
    plogLastIndexZ s.base s.log + 1 ≤ (n : Int) + γ.reBoot.length →
    ⊢ notCrashed -∗ ⧖ n -∗ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id (psendMsgs (pwinState id s mt)
                           ([pselfAck id (pwinState id s mt)] ++ ms)) md := by
  intro Hrole Hq Hnw Hmt Hms Hce Htr Hdc Hrb
  iintro Hnc #Hrcpt #Henv Hown
  imod ownRaftGhost_step_win_reg γ c id s Hrole Hq $$ Hnc Henv Hown with
    ⟨Hnc, -, %fp, -, -, -, %γm, %terms, -, Ha, Hw⟩
  imod Hw $$ %(⊤ \ ↑(raftRegN γ)) %crashNs_sub_reg Hnc Ha with ⟨Hnc, -, Hp⟩
  iapply ownRaftGhost_step_win_entry (⊤ \ ↑(raftRegN γ)) γ c id s mt ms n Hnw Hmt Hms Hce Htr Hdc Hrb
    crashNs_sub_reg $$ Hnc Hrcpt Hp

variable [CrashGS GF] in
/-- `Step.beat`: a heartbeat carries the leadership, a commit index the leader has, and
the `Match` it is bounded by. -/
theorem ownRaftGhost_step_beat (γ : RaftNames) (id : w64) (s : PState) (ms : List Msg) :
    s.role = .leader →
    (∀ m ∈ ms, HeartbeatOk id s m) →
    (∀ m ∈ ms, HbCtxOk s.rd.ro m.ctx) →
    ⊢ ownRaftGhost (GF := GF) γ id s md ==∗ ownRaftGhost γ id (psendMsgs s ms) md := by
  intro Hrole Hms Hctx
  have Hcnt : rdCount ms = 0 := by
    unfold rdCount; rw [List.countP_eq_zero]
    intro m hm; simp [(Hms m hm).1]
  have Hpo : propsOf ms = [] := propsOf_eq_nil ms (fun m hm => by simp [(Hms m hm).1])
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ihave ⟨%recsH, %HrecsH, #HlbH, #HrsH⟩ := rdOwn_regLb γ id s Hrole $$ Hrd
  ihave #HM0 := ownLogGhost_matched $$ Hlg
  icases HM0 with ⟨%fpm, -, -, #Hmatched⟩
  ihave #Hl : isLeader γ id s.term $$ []
  · unfold leaderWit; rw [Hrole]; iexact Hlead
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  icases ownLogGhost_lead_full γ id s kl _ Hrole $$ Hl Hlg with ⟨⟨%fp, #Hp, #Hpf, #Hc⟩, Hlg⟩
  ihave #Hfl := leadFull_intro $$ Hp Hpf
  ihave ⟨%HwF, #HrF⟩ := leadFull_wf $$ Hfl
  ihave ⟨%fp1, %Hfp1, #Hfr1, #Hcm1⟩ := ownLogGhost_cmt $$ Hlg
  ihave ⟨#Hfrp, %Hfp⟩ := lpfull_fp $$ Hpf
  ihave #Hcmt := cprefix_transfer γ fp1 fp s Hfp1 Hfp.1 $$ Hfr1 Hfrp Hcm1
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_app $$ [] []
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outbox_intro
    iapply BigSepL.bigSepL_forall_elim
    iintro %k %m %Hk
    obtain ⟨Hty, Hfrom, Hterm, Hdst, Hcm, Hmatch⟩ := Hms m (List.mem_of_getElem? Hk)
    simp only [isMessage, Hty, Hfrom, Hterm]
    isplitr
    · iexact Hl
    isplitr
    · iexists (fp ++ s.log)
      isplitr
      · iexact Hfl
      isplitr
      · iapply commitIn_le γ _ s.commit m.commit s.term HwF.1 Hcm $$ HrF Hc
      · iapply isCommitted_mono γ ((fp ++ s.log).take (uint.Z m.commit).toNat) (cprefix fp s)
          (take_prefix_le _ _ _ (by omega)) $$ Hcmt
    isplitr
    · unfold matchOf at Hmatch
      cases Hx : s.matched !! m.dst with
      | some x =>
        rw [Hx] at Hmatch
        iexists x
        isplitr
        · ipureintro; exact Hmatch
        · iapply matchedOk_other γ id s fpm m.dst x Hrole Hx Hdst $$ Hmatched
      | none =>
        iexists (W64 0)
        isplitr
        · ipureintro; rw [Hx] at Hmatch; exact Hmatch
        · unfold isAcked; ileft; ipureintro; rfl
    isplitr
    · ipureintro; exact Hidnz
    · iapply hbCtx_isMessage γ id s.term s.rd.ro m.ctx recsH (Hctx m (List.mem_of_getElem? Hk))
        HrecsH $$ HlbH HrsH
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl _ rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `Step.sendApps`: as `Step.win`'s broadcast. -/
theorem ownRaftGhost_step_send_apps (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (ms : List Msg) :
    s.role = .leader →
    (∀ m ∈ ms, ReplOk id s m) →
    -- (2026-10-14, stage B5) in the dynamic mode, an `MsgApp` carries the commit index
    (γ.reDyn ≠ none → ∀ m ∈ ms, AppCommitEq s m) →
    -- (D19p, 2026-10-18) a snapshot's sender and receiver within the tracked bound
    (∀ m ∈ ms, m.ty = .snap → ∀ T, γ.reTracked = some T → id ∈ T ∧ m.dst ∈ T) →
    -- (restart S7.3, 2026-11-14) a snapshot to a voter or learner of the configuration
    (∀ m ∈ ms, m.ty = .snap → m.dst ∈ c.voters ∪ c.learners) →
    ⊢ dynEnv γ id c s -∗
      ownRaftGhost (GF := GF) γ id s md ==∗ ownRaftGhost γ id (psendMsgs s ms) md := by
  intro Hrole Hms Hce Htr Hdc
  have Hcnt := rdCount_replOk id s ms Hms
  have Hpo := propsOf_replOk id s ms Hms
  iintro #Henv Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  ihave #Hb := ownLogGhost_base $$ Hlg
  ihave #Hl : isLeader γ id s.term $$ []
  · unfold leaderWit; rw [Hrole]; iexact Hlead
  icases ownLogGhost_lead_full γ id s kl _ Hrole $$ Hl Hlg with ⟨⟨%fp, #Hp, #Hpf, #Hc⟩, Hlg⟩
  ihave ⟨%fp1, %Hfp1, #Hfr1, #Hcm1⟩ := ownLogGhost_cmt $$ Hlg
  ihave ⟨#Hfrp, %Hfp⟩ := lpfull_fp $$ Hpf
  ihave #Hcmt := cprefix_transfer γ fp1 fp s Hfp1 Hfp.1 $$ Hfr1 Hfrp Hcm1
  -- (restart S7.3) the configuration is a committed log's
  ihave #Hcc := cfgCommitted_of_env γ id c s fp Hfp.1 $$ Henv Hfrp Hcmt
  -- (2026-10-14, stage B5) I1 of the leader's log at its commit index, in the dynamic mode
  ihave %Hi1 : ⌜γ.reDyn ≠ none → ConfI1 (fp ++ s.log) (uint.Z s.commit).toNat⌝ $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %MR, %HR, #HrR, #HMR⟩)
    · ipureintro; intro h; exact absurd HC.2.2 h
    · icases FullOk_unique γ s.base fpR fp HR.1 Hfp.1 $$ HrR Hfrp with %Heq
      ipureintro; intro _; rw [← Heq]; exact HR.2.1 (by rw [Hrole]; decide)
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_app $$ [] []
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outbox_intro
    iapply BigSepL.bigSepL_forall_elim
    iintro %k %m %Hk
    iapply replOk_message γ id s m fp c Hok.1 (Hms m (List.mem_of_getElem? Hk)) Hidnz
      (fun hD hty => by rw [Hce hD m (List.mem_of_getElem? Hk) hty]; exact Hi1 hD)
      (Htr m (List.mem_of_getElem? Hk)) (Hdc m (List.mem_of_getElem? Hk)) $$
      Hcc Hl Hp Hpf Hrecs Hc Hb Hcmt
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl _ rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `Step.propForward`: the forwarded proposal carries the received one's entries, and
what it says of them (2026-10-10). -/
theorem ownRaftGhost_step_prop_forward (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (Hty : m.ty = .propose) :
    ⊢ isMessage (GF := GF) γ m -∗ msgTks γ m -∗ ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs s
           -- (2026-11-28, #44; until then from `id`) from the proposer, `id` if unset (`send`)
           [Msg.mkV .propose (if m.src = W64 0 then id else m.src) s.lead (W64 0) m.reject
              m.index m.logterm m.commit m.rejecthint
              m.entries [] m.ctx]) md := by
  iintro #Hm Htk Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd Htk]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ [] []
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outMsgOk_intro
    iunfold isMessage at Hm
    rw [Hty]
    icases Hm with ⟨%Hp, #Hed⟩
    unfold isMessage
    isplitr
    · ipureintro; exact ⟨rfl, Hp.2⟩
    · iexact Hed
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl _ rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · -- (2026-10-19, D21 M6) the forwarded proposal's tickets go with it
    iapply rdOwn_send γ id s _ (by simp [rdCount, Msg.mkV]) $$ Hrd
    iapply (msgsTks_singleton γ _).2
    unfold msgTks
    simp only [Msg.mkV, Hty, ↓reduceIte]
    iexact Htk
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `Step.appResp`: the new `Match` is the old one or the acknowledgement the message
carries. -/
theorem ownRaftGhost_step_app_resp (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (x : w64) :
    m.ty = .appResp →
    m.term = s.term →
    s.role = .leader →
    m.reject = false →
    s.matched !! m.src = some x →
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        { s with matched :=
            <[m.src := if uint.Z x < uint.Z m.index
                       then m.index else x]> s.matched } md := by
  intro Hty Hterm Hrole Hrej Hx
  iintro #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ihave #Hack : isAcked γ m.src s.term m.index $$ []
  · rw [← Hterm]; iapply isMessage_appResp_inv γ m Hty Hrej $$ Hm
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono' γ id s _ kl kl _ (by rfl) (by rfl) (by intro h; exact ⟨h, rfl⟩)
      (by intro h _; exact absurd Hrole h) (by intro h; exact ⟨h, rfl, rfl⟩) (by exact Int.le_refl _)
      (by exact Int.le_refl _) (by exact Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩) (by exact Or.inl rfl)
      $$ Hlg [] [] []
    · imodintro
      iintro %fp #Hm0
      ihave #Hmatched := matchedOk_leader_elim γ id s fp Hrole $$ Hm0
      iapply matchedOk_leader_intro γ id _ fp (by exact Hrole)
      iapply BigSepM.bigSepM_insert_elim $$ [] Hmatched
      split
      · ileft; iexact Hack
      · iapply BigSepM.bigSepM_lookup Hx $$ Hmatched
    · iintro %fp %_ - #Hc; iexact Hc
    · iintro %fp %_ - #Hc; simp only [cprefix]; iexact Hc
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `Step.reMatch` (2026-10-13): each new `Match` is `0` (acknowledged for free) or the
peer's old one (acknowledged already). -/
theorem ownRaftGhost_step_rematch (γ : RaftNames) (id : w64) (s : PState) (mt : GMap w64 w64) :
    s.role = .leader →
    (∀ v i, mt !! v = some i → uint.Z i = 0 ∨ s.matched !! v = some i) →
    ⊢ ownRaftGhost (GF := GF) γ id s md ==∗ ownRaftGhost γ id { s with matched := mt } md := by
  intro Hrole Hmt
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono' γ id s _ kl kl _ (by rfl) (by rfl) (by intro h; exact ⟨h, rfl⟩)
      (by intro h _; exact absurd Hrole h) (by intro h; exact ⟨h, rfl, rfl⟩) (by exact Int.le_refl _)
      (by exact Int.le_refl _) (by exact Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩) (by exact Or.inl rfl)
      $$ Hlg [] [] []
    · imodintro
      iintro %fp #Hm0
      ihave #Hmatched := matchedOk_leader_elim γ id s fp Hrole $$ Hm0
      iapply matchedOk_leader_intro γ id _ fp (by exact Hrole)
      iapply BigSepM.bigSepM_forall_elim
      iintro %v %i %Hv
      rcases Hmt v i Hv with H0 | Hx
      · ileft; unfold isAcked; ileft; ipureintro; exact H0
      · iapply BigSepM.bigSepM_lookup Hx $$ Hmatched
    · iintro %fp %_ - #Hc; iexact Hc
    · iintro %fp %_ - #Hc; simp only [cprefix]; iexact Hc
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `Step.commit`: a quorum of `Match`es at least `n` is a commit fact `cq`, which extends
the global committed log (`commit_extend`, inside the invariant) -- the node's committed
prefix is then `isCommitted`. -/
theorem ownRaftGhost_step_commit (γ : RaftNames) (c : CfgM) (id : w64)
    (s : PState) (n : w64) :
    s.role = .leader →
    uint.Z s.commit < uint.Z n →
    uint.Z n ≤ plogLastIndexZ s.base s.log →
    plogTermAt s.base s.log n = some s.term →
    JQuorum c (ackedBy s n) →
    ⊢ dynEnv γ id c s -∗ regsOwn γ -∗
      ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      regsOwn γ ∗ ownRaftGhost γ id { s with commit := n } md := by
  intro Hrole Hlt Hle Htm Hq
  iintro #Henv Hregs Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · unfold leaderWit; rw [Hrole]; iexact Hlead
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  icases ownLogGhost_lead_full γ id s kl _ Hrole $$ Hl Hlg with ⟨⟨%fp0, #Hp, #Hpf, -⟩, Hlg⟩
  ihave #Hfl := leadFull_intro $$ Hp Hpf
  ihave ⟨#Hfr0, %Hfull0⟩ := lpfull_fp $$ Hpf
  ihave #HM0 := ownLogGhost_matched $$ Hlg
  icases HM0 with ⟨%fpm, %Hfpm, #Hfrm, #Hmatched0⟩
  icases FullOk_unique γ s.base fp0 fpm Hfull0.1 Hfpm $$ Hfr0 Hfrm with %Heqm
  subst Heqm
  ihave #Hmatched := matchedOk_leader_elim γ id s fp0 Hrole $$ Hmatched0
  ihave #Hinv := ownLogGhost_inv $$ Hlg
  -- the commit fact, at the leader's configuration with its configuration index (B4: the
  -- commit index, whose prefix is committed; B5: the configuration index, `a ≤ commit`)
  ihave ⟨%fpc, %Hfpc, #Hfrc, #Hcmtc⟩ := ownLogGhost_cmt γ id s kl _ $$ Hlg
  ihave #Hcmt0 := cprefix_transfer γ fpc fp0 s Hfpc Hfull0.1 $$ Hfrc Hfr0 Hcmtc
  -- (2026-10-14, stage B5) the node's commit justification, with its node-local witnesses
  ihave #HcI := ownLogGhost_commitIn γ id s kl _ $$ Hlg
  icases HcI with ⟨%fpw, %Hfw, #Hfrw, -, #Hcomw⟩
  icases FullOk_unique γ s.base fpw fp0 Hfw.1 Hfull0.1 $$ Hfrw Hfr0 with %Heqw
  ihave #Hcom0 : commitIn γ (fp0 ++ s.log) s.commit s.term $$ []
  · rw [← Heqw]; iexact Hcomw
  -- the configuration index: static, the commit index; dynamic, the node's (`RInv`), with at
  -- most one conf entry at or past it (I3)
  ihave #HenvI : iprop(∃ (a : w64) (M : DecMap), ⌜uint.Z a ≤ uint.Z s.commit ∧
      CfgAt γ M ((fp0 ++ s.log).take (uint.Z a).toNat) c ∧
      (γ.reDyn ≠ none → confCount ((fp0 ++ s.log).drop (uint.Z a).toNat) ≤ 1)⌝ ∗
      decLb γ M) $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %MR, %HR, #HrR, #HMR⟩)
    · iexists s.commit, ∅
      isplitr
      · ipureintro
        exact ⟨Int.le_refl _, CfgAt.of_static _ _ HC, fun h => absurd HC.2.2 h⟩
      iapply decLb_empty
    · icases FullOk_unique γ s.base fpR fp0 HR.1 Hfull0.1 $$ HrR Hfr0 with %Heq
      iexists aR, MR
      iframe HMR
      ipureintro; rw [← Heq]
      exact ⟨HR.2.2.1, HR.2.2.2.1, fun _ => HR.2.2.2.2.1 Hrole⟩
  icases HenvI with ⟨%a, %Ma, %Henvp, #HMa⟩
  obtain ⟨Ha, Hcfga, HI3a⟩ := Henvp
  ihave #Hcmta : isCommitted γ ((fp0 ++ s.log).take (uint.Z a).toNat) $$ []
  · iapply isCommitted_mono γ _ (cprefix fp0 s) (take_prefix_le _ _ _ (Int.toNat_le_toNat Ha))
      $$ Hcmt0
  ihave #Hcqa : cqAt γ s.term n (fp0 ++ s.log) a c (ackedBy s n) $$ []
  · iapply cqAt_intro γ s.term n (fp0 ++ s.log) a c (ackedBy s n) Ma
      (by rw [full_term_at s.base fp0 s.log n Hfull0.1 (by have := Hok.2.1; omega)]
          exact Htm)
      (by omega) Hcfga Hq $$ HMa Hfl Hcmta [] []

    rotate_left
    · -- dynamic: I1 at `a` (I3) and the witnesses of the conf entries below it (`W`)
      unfold dynOn
      by_cases hD : γ.reDyn = none
      · ileft; ipureintro; exact hD
      · iright
        unfold cqDyn
        isplitr
        · ipureintro; exact ConfI1_of_drop (HI3a hD)
        · ihave #Hw := commitIn_w γ _ _ _ hD $$ Hcom0
          ihave #Hw' := witsB_le γ _ _ (uint.Z a).toNat _ _ (Int.toNat_le_toNat Ha) (Int.le_refl _)
            $$ Hw
          iunfold witsB at Hw'
          iexact Hw'
    iapply BigSepM.bigSepM_forall_elim
    iintro %v %u %Hv
    have Hv' : v ∈ ackedBy s n := (GMap.elem_of_gset _ _).mpr (by cases u; exact Hv)
    unfold ackedBy at Hv'
    obtain ⟨x, Hx⟩ := (GMap.elem_of_dom _ _).mp Hv'
    obtain ⟨Hx, Hle'⟩ := (GMap.mapLookup_filter_Some _ _ _ _).mp Hx
    have Hnx : uint.Z n ≤ uint.Z x := by simpa using Hle'
    iexists x
    isplitr
    · ipureintro; exact Hnx
    · icases (BigSepM.bigSepM_lookup (Φ := fun v i => iprop(isAcked (GF := GF) γ v s.term i ∨
          ⌜v = id ∧ uint.Z i ≤ plogLastIndexZ base0 (fp0 ++ s.log) ∧
            ∀ j x, uint.Z j ≤ uint.Z i → plogTermAt base0 (fp0 ++ s.log) j = some x →
              uint.Z x < uint.Z s.term⌝)) Hx) $$ Hmatched with (#Ha | %Hself)
      · iexact Ha
      · exfalso
        have Htn : plogTermAt base0 (fp0 ++ s.log) n = some s.term := by
          rw [full_term_at s.base fp0 s.log n Hfull0.1 (by have := Hok.2.1; omega)]; exact Htm
        have := Hself.2.2 n s.term Hnx Htn
        omega
  ihave #Hcq := cqAt_cq γ _ _ _ _ _ _ $$ Hcqa
  imod lcmOwn_commit γ id s { s with commit := n } n Hrole Hrole rfl rfl (Int.le_of_lt Hlt)
    $$ Hlcm with ⟨Hlcm, #Hclb⟩
  imod commit_extend γ s.term n (fp0 ++ s.log) id $$ Hinv Hregs Hcq Hl Hclb with ⟨Hregs, #Hcmn⟩
  imodintro
  iframe Hregs
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono' γ id s _ kl kl _ (by rfl) (by rfl) (by intro h; exact ⟨h, rfl⟩)
      (by intro h _; exact absurd Hrole h) (by intro h; exact absurd (show s.role = .candidate from h) (by rw [Hrole]; decide)) (by exact Int.le_refl _)
      (by show uint.Z s.commit ≤ uint.Z n; omega)
      (by exact Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩) (by exact Or.inr Hle)
      $$ Hlg [] [] []
    · imodintro
      iintro %fp #Hm
      iapply matchedOk_eq γ id s _ fp (by rfl) (by rfl) (by rfl) (by rfl) $$ Hm
    · iintro %fp % ⟨Hf, -⟩ #Hfr #Hcold
      icases FullOk_unique γ s.base fp fp0 Hf Hfull0.1 $$ Hfr Hfr0 with %Heq
      subst Heq
      ihave #Hwo : (∀ (_ : γ.reDyn ≠ none),
          witsB γ (fp ++ s.log) (uint.Z s.commit).toNat (uint.Z s.term + 1)) $$ []
      · iintro %hD; iapply commitIn_w γ _ _ _ hD $$ Hcold
      unfold commitIn
      isplitr
      · unfold commitJ
        iright
        iexists s.term, n, (fp ++ s.log)
        iframe Hcq
        ipureintro
        exact ⟨Int.le_refl _, Int.le_refl _, rfl⟩
      · -- the node-local witnesses up to `n`: the old ones below the old commit index, the new
        -- commit fact itself for the conf entry (at most one, I3) in between (the paper's 4.7)
        unfold dynOn
        by_cases hD : γ.reDyn = none
        · ileft; ipureintro; exact hD
        · iright
          ihave #Hw := Hwo $$ %hD
          unfold witsB
          iintro %k %Hk %Hb
          by_cases hkc : k < (uint.Z s.commit).toNat
          · ihave Hk' := Hw $$ %k %(⟨Hk.1, hkc⟩ : IsConfPos (fp ++ s.log) k ∧ k < (uint.Z s.commit).toNat) %Hb
            icases Hk' with ⟨%t', %n', %G', %a', %c', %q', %Hwo, #Hcw⟩
            iexists t', n', G', a', c', q'
            iexists Hwo
            iexact Hcw
          · iexists s.term, n, (fp ++ s.log), a, c, (ackedBy s n)
            have Hkn : k < (uint.Z n).toNat := Hk.2
            iexists (⟨by omega, by omega, by omega, rfl,
              (confCount_take_eq_of_drop (HI3a hD) Hk.1 (by omega)).symm⟩ :
              WitOk (fp ++ s.log) k s.term n (fp ++ s.log) a (uint.Z s.term + 1))
            iexact Hcqa
    · iintro %fp % ⟨Hf, -⟩ #Hfr -
      icases FullOk_unique γ s.base fp fp0 Hf Hfull0.1 $$ Hfr Hfr0 with %Heq
      subst Heq
      simp only [cprefix]; iexact Hcmn
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · iexact Hlcm
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `Step.appStale`: back to follower of `m.src` in the same term, and acknowledge the
commit index (within the leader's log by leader completeness: `ownRaftGhost_step_stale`). -/
theorem ownRaftGhost_step_app_stale (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .app →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    ⊢ notCrashed -∗ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id
        (psendMsgs (padoptLeader s m.src)
           [Msg.mk .appResp id m.src s.term false s.commit
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole
  exact ownRaftGhost_step_stale γ id s m (Or.inl Hty) Hfid Hterm Hrole

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- (2026-10-19, D21 M3) A follower's rejection of a leader's append, in the no-snapshot mode (2026-12-28; until then in every
cluster with a non-empty bootstrap log, false of a lagging joiner), is of an index past the bootstrap log (both logs hold it, the follower's full log
starting with it), with a hint at least `1` (the walk stops at the bootstrap log's
first entry, of term `1`, at most the leader's term at the index) and at most the index. -/
theorem ownLogGhost_reject_ok (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps)
    (m : Msg) (hint : w64) (Hty : m.ty = .app)
    (Hle : uint.Z s.commit ≤ uint.Z m.index)
    (Hnm : ¬ PlogMatches s.base s.log (entryID.mk m.logterm m.index))
    (Hh : RejHintOk s.base s.log m.index m.logterm hint) :
    ⊢ isMessage (GF := GF) γ m -∗ ownLogGhost γ id s kl W -∗
      ⌜γ.reNoSnap = true → (γ.reBoot.length : Int) < uint.Z m.index ∧ 1 ≤ uint.Z hint ∧
        uint.Z hint ≤ uint.Z m.index⌝ ∗ ownLogGhost γ id s kl W := by
  iintro #Hm Hlg
  icases isMessage_app_inv γ m Hty $$ Hm with ⟨-, -, ⟨%bL, %l, %fpL, #HlpL, %HlL, #HlfL, -⟩, -⟩
  iunfold leadPrefix at HlpL
  icases HlpL with ⟨-, %γt, %l0, -, -, #HrL, -⟩
  iunfold lpfull at HlfL
  icases HlfL with ⟨%F0, -, #HfrL, %HfL⟩
  obtain ⟨HfokL, -, HwfL, -⟩ := HfL
  ihave #HrFL := logRecs_full γ bL fpL l HfokL $$ HfrL HrL
  have HwFL := full_wf _ _ _ HfokL HwfL
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  have Hf := Hfull.1
  have Hw := Hfull.2.1
  have HwF := full_wf _ _ _ Hf Hw
  ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfrecs Hrecs
  icases logRecs_boot_termAt γ (fp ++ s.log) HwF $$ HrF with %HtF
  icases logRecs_boot_termAt γ (fpL ++ l) HwFL $$ HrFL with %HtL
  icases logRecs_boot γ (fp ++ s.log) HwF $$ HrF with %HbF
  -- the leader's term at the index, in its full log
  have HlL1 := HlL.1
  have HrgL := plogTermAt_some_range _ _ _ _ HlL1
  have HfullL : plogTermAt base0 (fpL ++ l) m.index = some m.logterm := by
    rw [full_term_at _ _ _ _ HfokL HrgL.1]; exact HlL1
  have HlenL := full_last_index _ fpL l HfokL
  have HlenF := full_last_index _ fp s.log Hf
  -- is it at least `1`?
  ihave %Hlt1 : ⌜1 ≤ uint.Z m.index → γ.reBoot ≠ [] → 1 ≤ uint.Z m.logterm⌝ $$ []
  · by_cases Hi : 1 ≤ uint.Z m.index
    · icases logRecs_termAt_pos γ (fpL ++ l) m.index m.logterm HfullL Hi $$ HrFL with %Hp
      ipureintro; intro _; exact Hp
    · ipureintro; intro h; exact absurd h Hi
  isplitr
  · by_cases Hns : γ.reNoSnap = true
    rotate_left
    · ipureintro; intro h; exact absurd h Hns
    icases bootIn_mode γ id s _ (.inr Hns) $$ Hboot with %Hboot
    ipureintro
    intro _
    have Hne : γ.reBoot ≠ [] := γ.noSnap_boot Hns
    have Hbl : 1 ≤ (γ.reBoot.length : Int) := by
      have := List.length_pos_iff.mpr Hne; omega
    have Hlok2 := Hlog_ok.2.1
    have Hlok3 := Hlog_ok.2.2
    -- (2026-11-26, #33 parity B1) the full log starts with the bootstrap log
    have HbLen : (γ.reBoot.length : Int) ≤ ((fp ++ s.log).length : Int) := by
      have := Hboot.1.length_le; omega
    have HlastF : plogLastIndexZ s.base s.log = ((fp ++ s.log).length : Int) := by
      rw [← HlenF]; unfold plogLastIndexZ; rw [base0_index]; omega
    -- past the bootstrap log: at or below its last index both logs hold the boot entry
    have Hpast : (γ.reBoot.length : Int) < uint.Z m.index := by
      refine Int.lt_of_not_ge fun Hge => Hnm ?_
      unfold PlogMatches
      simp only
      have Hfi : uint.Z s.base.index' ≤ uint.Z m.index := by omega
      rw [← full_term_at _ _ _ _ Hf Hfi]
      have HrgL2 := HrgL.2
      rw [← HlenL] at HrgL2
      unfold plogLastIndexZ at HrgL2; rw [base0_index] at HrgL2
      have HlF : uint.Z m.index ≤ ((fp ++ s.log).length : Int) := by omega
      have HlL : uint.Z m.index ≤ ((fpL ++ l).length : Int) := by omega
      rw [← HtF m.index (by omega) HlF, HtL m.index (by omega) HlL]
      exact HfullL
    refine ⟨Hpast, ?_, Hh.1⟩
    refine Hh.2 (by omega) (by omega) (fun t0 Ht0 => ?_)
    have Hlt := Hlt1 (by omega) Hne
    -- the follower's term at `1` is the boot entry's, `1`
    have Hr1 := plogTermAt_some_range _ _ _ _ Ht0
    rw [← full_term_at _ _ _ _ Hf Hr1.1] at Ht0
    unfold plogTermAt at Ht0
    rw [base0_index] at Ht0
    simp only [show ¬ (uint.Z (W64 1) < 0) by word, show ¬ (uint.Z (W64 1) = 0) by word,
      ↓reduceIte] at Ht0
    have Hk : (uint.Z (W64 1) - 0 - 1).toNat = 0 := by word
    rw [Hk] at Ht0
    cases He : (fp ++ s.log)[0]? with
    | none => rw [He] at Ht0; cases Ht0
    | some e =>
      rw [He] at Ht0
      simp at Ht0
      have := (HbF 0 e He (by have := List.length_pos_iff.mpr Hne; omega)).2
      rw [← Ht0, this]; word
  iexists γm, terms, fp, γw, wins
  iframe % # ∗

variable [CrashGS GF] in
/-- `Step.appReject`: back to follower of `m.src`; (2026-10-19, D21 M3) the rejection carries
`ownLogGhost_reject_ok`'s facts. -/
theorem ownRaftGhost_step_app_reject (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (hint hintterm : w64) :
    m.ty = .app →
    m.src ≠ id →
    s.role ≠ .leader →
    uint.Z s.commit ≤ uint.Z m.index →
    ¬ PlogMatches s.base s.log (entryID.mk m.logterm m.index) →
    RejHintOk s.base s.log m.index m.logterm hint →
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs (padoptLeader s m.src)
           [Msg.mk .appResp id m.src s.term true m.index
              hintterm (W64 0) hint []]) md := by
  intro Hty Hfid Hrole Hle Hnm Hh
  iintro #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases ownLogGhost_reject_ok γ id s kl _ m hint Hty Hle Hnm Hh $$ Hm Hlg with ⟨%Hrok, Hlg⟩
  -- (2026-11-30, #66 tier 2, T2: F1) the trivial acknowledgement of the term, a pending promise
  -- whose fragment the rejection carries
  ihave Hlg := ownLogGhost_mono γ id s (padoptLeader s m.src) kl (virt V πc) rfl rfl rfl
    (by intro h; cases h) (by intro h; cases h) (by intro h; exact absurd h Hrole) rfl (fun h => h) $$ Hlg
  icases ownLogGhost_ack_at γ id (padoptLeader s m.src) kl (virt V πc)
    (W64 0) s.term rfl (by simp [padoptLeader]) (by intro h; simp [padoptLeader] at h)
    $$ [] [] [] Hlg with ⟨Hlg, #Hj, -⟩
  · unfold ackInF; ileft; ipureintro; rfl
  · unfold ackOk
    iintro %H
    exfalso; have := H.2; have := word.unsigned_range (padoptLeader s m.src).commit
    simp only [show uint.Z (W64 0) = 0 from rfl] at *; omega
  · iintro %fp %_ - -
    unfold hist
    iintro %j %Hj
    exfalso; have := Hj.1; have := Hj.2; simp only [show uint.Z (W64 0) = 0 from rfl] at *; omega
  have Hsnoc := virt_snoc V πc (.ack s.term (W64 0))
  have Hfresh' : PromsFresh V (πc ++ [.ack s.term (W64 0)]) :=
    PromsFresh_snoc V πc _ Hfresh trivial
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.ack s.term (W64 0)]) kl Hsname Hidnz Hmode Hfresh'
    $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · iapply promsJust_snoc $$ Hpend Hj
  · ipureintro; rw [Hsnoc]; exact Hhist
  · rw [psendMsgs_outbox, padoptLeader_outbox]
    iapply outbox_snoc $$ []
    · iapply outbox_add γ id s _ V πc (.ack s.term (W64 0)) s.outbox trivial
        (by intro h; cases h) (by intro h; cases h) $$ Hout
    · iapply (outMsgOk_pend γ id (psendMsgs (padoptLeader s m.src) _) _ _ _
        (fun _ => OutPend_follower _ _ _ rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))
      rw [Hsnoc]
      imodintro
      iintro #Hf
      iapply isMessage_appResp_rej _ _ _ _ _ _ _ _ Hrok
      iapply durFrags_ackFrag γ id _ s.term (W64 0) (GMap.lookup_insert_eq _ _ _) $$ Hf
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · rw [Hsnoc]
    iapply ownLogGhost_mono γ id (padoptLeader s m.src) _ kl _ (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

/-! ### An acknowledged index is within a leader's log (2026-10-16, stage R8a) -/

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- At a leader, an `ackIn` of its term is at most its last index: the prefix the witness names is
of its own term log (`leadLogOwn`: every index in the term log is at most the last index, and the
campaign log `l0` is a prefix of the log: `ownLogGhost_prefix_within`). What the physical
`MaybeUpdate` needs (`PrvalsOk`, `Defs.lean`). -/
theorem ownRaftGhost_ackIn_le (γ : RaftNames) (id : w64) (s : PState) (i : w64) :
    s.role = .leader →
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ ackIn γ s.term i -∗
      ⌜uint.Z i ≤ plogLastIndexZ s.base s.log⌝ ∗ ownRaftGhost γ id s md := by
  intro Hrole
  iintro Hown #Ha
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · rw [← leaderWit_leader γ id s Hrole]; iexact Hlead
  ihave Hres : iprop(⌜uint.Z i ≤ plogLastIndexZ s.base s.log⌝ ∗ ownLogGhost γ id s kl (virt V πc)) $$ [Hlg]
  · unfold ackIn
    icases Ha with (%H0 | ⟨%ldr, %bL, %l, #Hp, %Hil⟩)
    · iframe Hlg; ipureintro
      have := uint_Z_nonneg s.base.index'; unfold plogLastIndexZ; omega
    · icases ownLogGhost_prefix_within γ id s kl _ ldr bL l Hrole $$ Hl Hp Hlg with ⟨%Hw, Hlg⟩
      iframe Hlg; ipureintro
      have := uint_Z_lt i; omega
  icases Hres with ⟨%Hle, Hlg⟩
  isplitr
  · ipureintro; exact Hle
  iapply ownRaftGhost_intro γ id s γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] Hout Htally Hlead Hlg [] [] [] Hlcm Hrd
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- (2026-10-19, D21 M3) A node's term at index `1`, if its log has one, is the bootstrap log's
first entry's, `1`, once the bootstrap log is non-empty. -/
theorem ownLogGhost_term1 (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ⌜γ.reBoot ≠ [] → ∀ t0, plogTermAt s.base s.log (W64 1) = some t0 → uint.Z t0 ≤ 1⌝ ∗
      ownLogGhost γ id s kl W := by
  iintro Hlg
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  have Hf := Hfull.1
  have Hw := Hfull.2.1
  have HwF := full_wf _ _ _ Hf Hw
  ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfrecs Hrecs
  icases logRecs_boot γ (fp ++ s.log) HwF $$ HrF with %HbF
  isplitr
  · ipureintro
    intro Hne t0 Ht0
    have Hr1 := plogTermAt_some_range _ _ _ _ Ht0
    rw [← full_term_at _ _ _ _ Hf Hr1.1] at Ht0
    unfold plogTermAt at Ht0
    rw [base0_index] at Ht0
    simp only [show ¬ (uint.Z (W64 1) < 0) by word, show ¬ (uint.Z (W64 1) = 0) by word,
      ↓reduceIte] at Ht0
    have Hk : (uint.Z (W64 1) - 0 - 1).toNat = 0 := by word
    rw [Hk] at Ht0
    cases He : (fp ++ s.log)[0]? with
    | none => rw [He] at Ht0; cases Ht0
    | some e =>
      rw [He] at Ht0
      simp at Ht0
      have := (HbF 0 e He (by have := List.length_pos_iff.mpr Hne; omega)).2
      rw [← Ht0, this]; word
  iexists γm, terms, fp, γw, wins
  iframe % # ∗

variable [CrashGS GF] in
theorem ownRaftGhost_term1 (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      ⌜γ.reBoot ≠ [] → ∀ t0, plogTermAt s.base s.log (W64 1) = some t0 → uint.Z t0 ≤ 1⌝ ∗
      ownRaftGhost γ id s md := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases ownLogGhost_term1 γ id s kl _ $$ Hlg with ⟨%Ht1, Hlg⟩
  isplitr
  · ipureintro; exact Ht1
  iapply ownRaftGhost_intro γ id s γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] Hout Htally Hlead Hlg [] [] [] Hlcm Hrd
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- (2026-10-19, D21 M3) With a non-empty bootstrap log a leader's last index is at least `2`:
its campaign log holds the bootstrap log (`isCamp_boot`) and is a strict prefix of its full log
(`campOwn`). -/
theorem ownLogGhost_leader_last (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ⌜s.role = .leader → γ.reBoot ≠ [] → 2 ≤ plogLastIndexZ s.base s.log⌝ ∗
      ownLogGhost γ id s kl W := by
  iintro Hlg
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  ihave %Hl : ⌜s.role = .leader → γ.reBoot ≠ [] → 2 ≤ plogLastIndexZ s.base s.log⌝ $$ []
  · cases Hr : s.role with
    | leader =>
      iunfold campOwn at Hcown
      rw [Hr]
      icases Hcown with ⟨%F0, #Hc, %HF⟩
      icases isCamp_boot γ id s.term F0 $$ Hc with %Hb
      ipureintro
      intro _ Hne
      have Hpl := Hb.1.length_le
      have Hbl : 1 ≤ γ.reBoot.length := List.length_pos_iff.mpr Hne
      have HF2 := HF.2.1
      rw [full_last_index _ _ _ Hfull.1] at HF2
      unfold plogLastIndexZ at HF2 ⊢
      rw [base0_index] at HF2
      have := uint_Z_nonneg s.base.index'
      have : uint.Z (W64 0) = 0 := rfl
      omega
    | _ => ipureintro; intro h; cases h
  isplitr
  · ipureintro; exact Hl
  iexists γm, terms, fp, γw, wins
  iframe % # ∗

variable [CrashGS GF] in
theorem ownRaftGhost_leader_last (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      ⌜s.role = .leader → γ.reBoot ≠ [] → 2 ≤ plogLastIndexZ s.base s.log⌝ ∗
      ownRaftGhost γ id s md := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases ownLogGhost_leader_last γ id s kl _ $$ Hlg with ⟨%Ht1, Hlg⟩
  isplitr
  · ipureintro; exact Ht1
  iapply ownRaftGhost_intro γ id s γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] Hout Htally Hlead Hlg [] [] [] Hlcm Hrd
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- (2026-11-30, #66 tier 2, T2 stage 2: F2) A leader's last entry is of its term: its full log's last
entry is (`campOwn`), and the full log ends as the log (`full_last`). -/
theorem ownLogGhost_leader_lastTerm (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ⌜s.role = .leader → (plogLast s.base s.log).term' = s.term⌝ ∗
      ownLogGhost γ id s kl W := by
  iintro Hlg
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  ihave %Hl : ⌜s.role = .leader → (plogLast s.base s.log).term' = s.term⌝ $$ []
  · cases Hr : s.role with
    | leader =>
      iunfold campOwn at Hcown
      rw [Hr]
      icases Hcown with ⟨%F0, #Hc, %HF⟩
      ipureintro
      intro _
      rw [← full_last s.base fp s.log Hfull.1]; exact HF.2.2
    | _ => ipureintro; intro h; cases h
  isplitr
  · ipureintro; exact Hl
  iexists γm, terms, fp, γw, wins
  iframe % # ∗

variable [CrashGS GF] in
theorem ownRaftGhost_leader_lastTerm (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      ⌜s.role = .leader → (plogLast s.base s.log).term' = s.term⌝ ∗
      ownRaftGhost γ id s md := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases ownLogGhost_leader_lastTerm γ id s kl _ $$ Hlg with ⟨%Ht1, Hlg⟩
  isplitr
  · ipureintro; exact Ht1
  iapply ownRaftGhost_intro γ id s γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] Hout Htally Hlead Hlg [] [] [] Hlcm Hrd
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- (stage II helper) The event history only grows with the pending list. -/
theorem virt_evs_prefix (W : DurMaps) (π : List Prom) : W.evs <+: (virt W π).evs := by
  induction π generalizing W with
  | nil => exact List.prefix_refl _
  | cons p π ih =>
    rw [virt_cons]
    refine List.IsPrefix.trans ?_ (ih _)
    cases p with
    | vote _ _ _ _ => exact List.prefix_append _ _
    | ack _ _ => exact List.prefix_append _ _
    | camp _ _ _ => exact List.prefix_refl _
    | close _ => exact List.prefix_refl _

variable [CrashGS GF] in
/-- (stage II helper) The event history's invariants, from the log ghost state. -/
theorem ownLogGhost_evs (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ ⌜EvsOk s.term W⌝ := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  ipureintro; exact Hevs

/-! ### Read-index: a node of term `T` dooms no record of `T` (2026-10-13) -/

variable [CrashGS GF] in
theorem ownLogGhost_ack_le (E : CoPset) (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64)
    (γs : SlotNames) (V : DurMaps) (πc : List Prom) (t i : w64) :
    γ.reSlot !! v = some γs → ↑(slotN γ v) ⊆ E → ↑(crashNs γ v) ⊆ E →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ v -∗ cview γ v CrashNames.v (1 : Qp).half V -∗
      ownLogGhost γ v s kl (virt V πc) -∗ ackEv γ v t i ={E}=∗
      notCrashed ∗ cview γ v CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ v s kl (virt V πc) ∗
      ⌜uint.Z t ≤ uint.Z s.term⌝ := by
  intro Hs HE HC
  unfold ackEv
  iintro Hnc #Hslot Hv Hlg ⟨%γe', %L, %HL, #Hlb, -⟩
  obtain ⟨Hγe', Hin, -⟩ := HL
  imod slot_openV E γ v γs V Hs HE HC $$ Hnc Hslot Hv with ⟨Hnc, Hv, %E0, %HEV, Hsh, Hcl⟩
  icases durShares_evs γ v _ E0 γe' L Hγe' $$ Hsh Hlb with ⟨%Hp, Hsh⟩
  imod Hcl $$ Hsh with -
  icases persistent_entails_right (wand_entails (ownLogGhost_evs (GF := GF) γ v s kl (virt V πc))) $$ Hlg
    with ⟨%Hevs, Hlg⟩
  imodintro
  iframe Hnc Hv Hlg
  ipureintro
  have Hp' : L <+: (virt V πc).evs := Hp.trans (HEV.2.2.2.2.trans (virt_evs_prefix V πc))
  have := Hevs.2.1 _ (Hp'.subset Hin)
  simpa [aevTerm] using this

variable [CrashGS GF] in
theorem ownLogGhost_not_doomed (E : CoPset) (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64)
    (γs : SlotNames) (V : DurMaps) (πc : List Prom) (r : RqRec) :
    γ.reSlot !! v = some γs → ↑(slotN γ v) ⊆ E → ↑(crashNs γ v) ⊆ E →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ v -∗ cview γ v CrashNames.v (1 : Qp).half V -∗
      ownLogGhost γ v s kl (virt V πc) -∗ rqRecOk γ s.term r ={E}=∗
      notCrashed ∗ cview γ v CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ v s kl (virt V πc) ∗
      ⌜∀ t' q, r.2 = some (t', q) → v ∉ q⌝ := by
  intro Hs HE HC
  iintro Hnc #Hslot Hv Hown #Hr
  rcases h : r.2 with _ | ⟨t', q⟩ <;> simp only [rqRecOk, h]
  · imodintro; iframe Hnc Hv Hown; ipureintro; intro t' q h'; cases h'
  · unfold doomed
    icases Hr with ⟨%n, %G, %a, %c, %q', %Hpq, -, #HU, -⟩
    by_cases hv : v ∈ q
    · ihave ⟨%t'', %i'', %Hti, #Ha⟩ := HU $$ %v %hv
      unfold isAcked
      icases Ha with (%H0 | ⟨-, #Hev⟩)
      · exfalso; have := Hti.2; omega
      · imod ownLogGhost_ack_le E γ v s kl γs V πc t'' i'' Hs HE HC $$ Hnc Hslot Hv Hown Hev
          with ⟨Hnc, Hv, Hown, %Hle⟩
        exfalso; have := Hti.1; omega
    · imodintro; iframe Hnc Hv Hown
      ipureintro
      intro t'' q' hh
      cases hh
      exact hv

variable [CrashGS GF] in
theorem ownLogGhost_not_doomed_list (E : CoPset) (γ : RaftNames) (v : w64) (s : PState)
    (kl : Option w64) (γs : SlotNames) (V : DurMaps) (πc : List Prom) (recs : List RqRec) :
    γ.reSlot !! v = some γs → ↑(slotN γ v) ⊆ E → ↑(crashNs γ v) ⊆ E →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ v -∗ cview γ v CrashNames.v (1 : Qp).half V -∗
      ownLogGhost γ v s kl (virt V πc) -∗ ([∗list] r ∈ recs, rqRecOk γ s.term r) ={E}=∗
      notCrashed ∗ cview γ v CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ v s kl (virt V πc) ∗
      ⌜∀ r ∈ recs, ∀ t' q, r.2 = some (t', q) → v ∉ q⌝ := by
  intro Hs HE HC
  induction recs with
  | nil => iintro Hnc _ Hv Hown _; imodintro; iframe Hnc Hv Hown; ipureintro; intro r hr; cases hr
  | cons r rs ih =>
    iintro Hnc #Hslot Hv Hown Hl
    icases (BigSepL.bigSepL_cons).1 $$ Hl with ⟨#Hr, #Hrs⟩
    imod ownLogGhost_not_doomed E γ v s kl γs V πc r Hs HE HC $$ Hnc Hslot Hv Hown Hr with ⟨Hnc, Hv, Hown, %H1⟩
    imod ih $$ Hnc Hslot Hv Hown Hrs with ⟨Hnc, Hv, Hown, %H2⟩
    imodintro; iframe Hnc Hv Hown
    ipureintro
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | h
    · exact H1
    · exact H2 r' h

variable [CrashGS GF] in
/-- A heartbeat's position, acknowledged by a node of the heartbeat's term. -/
theorem ownLogGhost_hbAck (E : CoPset) (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64)
    (γs : SlotNames) (V : DurMaps) (πc : List Prom)
    (q : Nat) (recs : List RqRec) (hq : q ≤ recs.length) :
    γ.reSlot !! v = some γs → ↑(slotN γ v) ⊆ E → ↑(crashNs γ v) ⊆ E →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ v -∗ cview γ v CrashNames.v (1 : Qp).half V -∗
      ownLogGhost γ v s kl (virt V πc) -∗ ([∗list] r ∈ recs, rqRecOk γ s.term r) ={E}=∗
      notCrashed ∗ cview γ v CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ v s kl (virt V πc) ∗
      ⌜HbAckOk v q recs⌝ := by
  intro Hs HE HC
  iintro Hnc #Hslot Hv Hown Hl
  imod ownLogGhost_not_doomed_list E γ v s kl γs V πc recs Hs HE HC $$ Hnc Hslot Hv Hown Hl
    with ⟨Hnc, Hv, Hown, %H⟩
  imodintro; iframe Hnc Hv Hown
  ipureintro
  exact ⟨hq, fun r hr => H r (List.mem_of_mem_take hr)⟩

variable [CrashGS GF] in
/-- A heartbeat's read-index part, at a node of its term, gives its response's. -/
theorem ownLogGhost_hbResp (E : CoPset) (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64)
    (γs : SlotNames) (V : DurMaps) (πc : List Prom)
    (L : w64) (ctx : List w8) :
    γ.reSlot !! v = some γs → ↑(slotN γ v) ⊆ E → ↑(crashNs γ v) ⊆ E →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ v -∗ cview γ v CrashNames.v (1 : Qp).half V -∗
      ownLogGhost γ v s kl (virt V πc) -∗
      (⌜ctx = []⌝ ∨ ∃ (q : w64) (recs : List RqRec),
         ⌜ctx = u64Le q ∧ uint.nat q ≤ recs.length⌝ ∗ rqLb γ L s.term recs ∗
         [∗list] r ∈ recs, rqRecOk γ s.term r) ={E}=∗
      notCrashed ∗ cview γ v CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ v s kl (virt V πc) ∗
      (⌜ctx = []⌝ ∨ ∃ (q : w64) (recs : List RqRec),
         ⌜ctx = u64Le q ∧ HbAckOk v (uint.nat q) recs⌝ ∗ rqLb γ L s.term recs) := by
  intro Hs HE HC
  iintro Hnc #Hslot Hv Hown (%H0 | ⟨%q, %recs, %Hq, #Hlb, #Hrs⟩)
  · imodintro; iframe Hnc Hv Hown; ileft; ipureintro; exact H0
  · imod ownLogGhost_hbAck E γ v s kl γs V πc (uint.nat q) recs Hq.2 Hs HE HC $$ Hnc Hslot Hv Hown Hrs
      with ⟨Hnc, Hv, Hown, %Hack⟩
    imodintro; iframe Hnc Hv Hown
    iright
    iexists q, recs
    iframe Hlb
    ipureintro; exact ⟨Hq.1, Hack⟩

variable [CrashGS GF] in
/-- `Step.heartbeat`: back to follower of `m.src`; the new commit index is the old one or
the heartbeat's, which carries `isCommittedIdx` and which the rule's premise puts within
the log. -/
theorem ownRaftGhost_step_heartbeat (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .heartbeat →
    m.dst = id →
    m.term = s.term →
    m.src ≠ id →
    s.role ≠ .leader →
    uint.Z m.commit ≤ plogLastIndexZ s.base s.log →
    ⊢ notCrashed -∗ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id
        (psendMsgs
           { padoptLeader s m.src with commit := plogCommitTo s.commit m.commit }
           [{ Msg.plain .heartbeatResp id m.src s.term false with ctx := m.ctx }]) md := by
  intro Hty Hto Hterm Hfid Hrole Hcm
  iintro Hnc #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases isMessage_heartbeat_inv γ m Hty $$ Hm with
    ⟨-, ⟨%Fl, #Hfl, #Hmc, #Hmcm⟩, ⟨%i, %Hi, #Hack⟩, %Hfnz, #Hctx⟩
  rw [Hto, Hterm] at *
  imod ownLogGhost_ack_agree _ γ id s kl γs V πc i Hsname slotN_sub_reg crashNs_sub_reg $$ Hnc Hslot Hvirt Hlg Hack
    with ⟨Hnc, Hvirt, Hlg, #Hagree⟩
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  imod ownLogGhost_hbResp _ γ id s kl γs V πc m.src m.ctx Hsname slotN_sub_reg crashNs_sub_reg $$ Hnc Hslot Hvirt Hlg Hctx
    with ⟨Hnc, Hvirt, Hlg, #Hctx'⟩
  imodintro
  iframe Hnc
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]; simp only [padoptLeader]
    iapply outbox_snoc $$ [] []
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outMsgOk_intro
    unfold isMessage
    simp only [Msg.plain]
    iexact Hctx'
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono' γ id s _ kl kl _ (by rfl) (by rfl) (by intro h; cases h)
      (by intro _ h; exact absurd h Hrole) (by intro h; cases h) (by exact Int.le_refl _)
      (by exact plogCommitTo_ge _ _)
      (by exact Or.inl ⟨rfl, rfl, fun h => h, fun h => by cases h⟩)
      (by
        show plogCommitTo s.commit m.commit = s.commit ∨
          uint.Z (plogCommitTo s.commit m.commit) ≤ plogLastIndexZ s.base s.log
        unfold plogCommitTo; split
        · exact Or.inr Hcm
        · exact Or.inl rfl)
      $$ Hlg [] [] []
    · imodintro; iintro %fp -
      iapply matchedOk_nonleader γ id _ fp (by intro h; cases h)
    · iintro %fp % ⟨Hf, Hw⟩ #Hfr #Hc
      simp only [psendMsgs, padoptLeader, plogCommitTo]
      split
      · rename_i Hlt
        have Hci : uint.Z s.commit < uint.Z i := by omega
        ihave #Ha := Hagree $$ %(⟨Hrole, Hci⟩)
        icases ackAgree_full γ s.base s.log fp s.term i Hf (by have := Hok.2.1; omega) $$ Ha with
          ⟨%X, #HX, %HsX, %HXi⟩
        ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
        have HwF := full_wf _ _ _ Hf Hw
        icases leadFull_wf γ s.term X $$ HX with ⟨%HwX, #HrX⟩
        ihave %Hmt := full_match γ X (fp ++ s.log) i HwX.1 HwF HsX HXi $$ HrX HrF
        icases leadFull_wf γ s.term Fl $$ Hfl with ⟨%HwFl, #HrFl⟩
        ihave #Hmcj := commitIn_j γ _ _ _ $$ Hmc
        iunfold commitJ at Hmcj
        icases Hmcj with (%H0 | ⟨%t, %n, %G, #Hq, %Hc', %Ht, %HG⟩)
        · -- (2026-10-16, stage R8b) a commit index within the bootstrap log, which both logs
          -- start with
          obtain ⟨Hcb, Hct⟩ := H0
          have HsFl : (plogTermAt base0 Fl m.commit).isSome := by
            rw [← Hct]
            exact plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by
              unfold plogLastIndexZ; rw [base0_index]; omega⟩
          obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp HsFl
          have HcFl := (plogTermAt_some_range _ _ _ _ Hx).2
          unfold plogLastIndexZ at HcFl; rw [base0_index] at HcFl
          have HcF : uint.Z m.commit ≤ (fp ++ s.log).length := by
            have HLF := full_last_index _ _ s.log Hf
            have Hcm' : uint.Z m.commit ≤ plogLastIndexZ s.base s.log := by omega
            rw [← HLF] at Hcm'
            unfold plogLastIndexZ at Hcm'; rw [base0_index] at Hcm'; omega
          icases boot_take_agree γ (fp ++ s.log) Fl m.commit HwF HwFl.1 Hcb HcF (by omega)
            $$ HrF HrFl with %Hag
          iapply commitIn_agree γ Fl (fp ++ s.log) m.commit s.term s.term (Int.le_refl _) Hag.2
            Hag.1 $$ Hmc
        ihave %Hn := cq_term _ _ _ _ $$ Hq
        have HsG : (plogTermAt base0 G m.commit).isSome :=
          full_term_at_some G m.commit n (by rw [Hn]; rfl) Hc'
        ihave %HXl := leadFull_agree γ s.term X Fl m.commit
          (full_term_at_some X m.commit i HsX (by omega)) (by rw [← HG]; exact HsG) $$ HX Hfl
        iapply commitIn_move γ Fl (fp ++ s.log) m.commit s.term s.term (Int.le_refl _) HwFl.1 HwF
          (by rw [← HG]; exact HsG) ((Hmt m.commit (by omega)).symm.trans HXl) $$ HrFl HrF Hmc
      · iexact Hc
    · iintro %fp % ⟨Hf, Hw⟩ #Hfr #Hcm0
      simp only [cprefix, psendMsgs, padoptLeader, plogCommitTo]
      split
      · rename_i Hlt
        have Hci : uint.Z s.commit < uint.Z i := by omega
        ihave #Ha := Hagree $$ %(⟨Hrole, Hci⟩)
        icases ackAgree_full γ s.base s.log fp s.term i Hf (by have := Hok.2.1; omega) $$ Ha with
          ⟨%X, #HX, %HsX, %HXi⟩
        ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
        have HwF := full_wf _ _ _ Hf Hw
        icases leadFull_wf γ s.term X $$ HX with ⟨%HwX, #HrX⟩
        icases leadFull_wf γ s.term Fl $$ Hfl with ⟨%HwFl, #HrFl⟩
        ihave %Hmt := full_match γ X (fp ++ s.log) i HwX.1 HwF HsX HXi $$ HrX HrF
        ihave #Hmcj := commitIn_j γ _ _ _ $$ Hmc
        iunfold commitJ at Hmcj
        icases Hmcj with (%H0 | ⟨%t, %n, %G, #Hq, %Hc', %Ht, %HG⟩)
        · -- (2026-10-16, stage R8b) a commit index within the bootstrap log, which both logs
          -- start with
          obtain ⟨Hcb, Hct⟩ := H0
          have HsFl : (plogTermAt base0 Fl m.commit).isSome := by
            rw [← Hct]
            exact plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by
              unfold plogLastIndexZ; rw [base0_index]; omega⟩
          obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp HsFl
          have HcFl := (plogTermAt_some_range _ _ _ _ Hx).2
          unfold plogLastIndexZ at HcFl; rw [base0_index] at HcFl
          have HcF : uint.Z m.commit ≤ (fp ++ s.log).length := by
            have HLF := full_last_index _ _ s.log Hf
            have Hcm' : uint.Z m.commit ≤ plogLastIndexZ s.base s.log := by omega
            rw [← HLF] at Hcm'
            unfold plogLastIndexZ at Hcm'; rw [base0_index] at Hcm'; omega
          icases boot_take_agree γ (fp ++ s.log) Fl m.commit HwF HwFl.1 Hcb HcF (by omega)
            $$ HrF HrFl with %Hag
          rw [Hag.1]; iexact Hmcm
        ihave %Hn := cq_term _ _ _ _ $$ Hq
        have HsG : (plogTermAt base0 G m.commit).isSome :=
          full_term_at_some G m.commit n (by rw [Hn]; rfl) Hc'
        have HsXc : (plogTermAt base0 X m.commit).isSome :=
          full_term_at_some X m.commit i HsX (by omega)
        ihave %HXl := leadFull_agree γ s.term X Fl m.commit HsXc (by rw [← HG]; exact HsG) $$ HX Hfl
        have HmX := Hmt m.commit (by omega)
        ihave %Htk := full_take_eq γ (fp ++ s.log) Fl m.commit HwF HwFl.1 (by rw [← HmX]; exact HsXc)
          (by rw [← HmX]; exact HXl) $$ HrF HrFl
        rw [Htk]; iexact Hmcm
      · iexact Hcm0
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- `Step.appAccept`. The new log is the old one cut at the first conflict, if any, and
the batch appended (`plogMaybeAppend_inv`); the batch is the leader's (`isMessage`'s
`leadPrefix`). So the new log has records (the old ones below the cut; the leader's
above, whose predecessor terms are the batch's, which the new log has:
`plogMaybeAppend_batch`, `plog_prefix_batch`); every justified acknowledgement of this
term is below the cut (`ackAgree_term`: the old log agrees with the leader there, and
the cut is where it does not); and the new acknowledgement of `lastnewi` is justified by
the batch itself. -/
theorem ownRaftGhost_step_app_accept (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (lastnewi : w64) (es' : List EntryM) :
    m.ty = .app →
    m.dst = id →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    uint.Z s.commit ≤ uint.Z m.index →
    plogMaybeAppend s.base s.log
      (entryID.mk m.logterm m.index) m.entries
      = some (lastnewi, es') →
    ⊢ notCrashed -∗ isMessage (GF := GF) γ m -∗ msgF3 γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id
        (psendMsgs
           { padoptLeader s m.src with
               log := es',
               commit := plogCommitTo s.commit
                           (if uint.Z m.commit < uint.Z lastnewi
                            then m.commit else lastnewi) }
           [Msg.mk .appResp id m.src s.term false lastnewi
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hdst Hfid Hterm Hrole Hcidx Happ
  iintro Hnc #Hm #Hf3 Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases isMessage_app_inv γ m Hty $$ Hm with
    ⟨%Hpay, #Hl, ⟨%bL, %l', %fpL, #Hp', %Hpl, #Hpf', #Hmc, #Hmcm, -⟩, %Hfnz⟩
  obtain ⟨Hprev', Hpre'⟩ := Hpl
  rw [Hterm]
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  icases leadFull_wf γ s.term (fpL ++ l') $$ HLf with ⟨%HwLf, #HrLf⟩
  icases lpfull_fp $$ Hpf' with ⟨-, %HfL⟩
  obtain ⟨Hwfb, Hnw⟩ := Hpay
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  ihave %Hwl := ownLogGhost_wf $$ Hlg
  obtain ⟨Hwf, Hbc, Hcl⟩ := Hok
  obtain ⟨Hmatch, Hli, Hcase⟩ := plogMaybeAppend_inv _ _ _ _ _ _ Hwfb Hnw Happ
  have Hmatch' : plogTermAt s.base s.log m.index = some m.logterm := Hmatch
  obtain ⟨Hwf', Hlast'⟩ := plogMaybeAppend_wfR _ _ _ _ _ _ Hwf Hwfb Hnw Happ
  have Hbatch := plogMaybeAppend_batch _ _ _ _ _ _ Hwfb Hnw Happ
  have Hlb := plog_prefix_batch bL l' (entryID.mk m.logterm m.index) m.entries Hnw Hprev' Hpre'
  simp only at Hli Hbatch Hlb Hnw
  have Hpb := (plogTermAt_some_range _ _ _ _ Hmatch').1
  have Hpl := (plogTermAt_some_range _ _ _ _ Hmatch').2
  have HbL := (plogTermAt_some_range _ _ _ _ Hprev').1
  have Hagree : ∀ j : w64, uint.Z m.index ≤ uint.Z j →
      uint.Z j ≤ uint.Z m.index + (m.entries.length : Int) →
      plogTermAt s.base es' j = plogTermAt bL l' j ∧ (plogTermAt bL l' j).isSome := by
    intro j Hj1 Hj2
    rw [Hbatch j Hj1 Hj2, Hlb j Hj1 Hj2]
    refine ⟨rfl, plogTermAt_in_range _ _ _ ⟨Hj1, ?_⟩⟩
    unfold plogLastIndexZ; exact Hj2
  have Hc'1 : uint.Z s.commit ≤ uint.Z (plogCommitTo s.commit
      (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi)) := plogCommitTo_ge _ _
  have Hc'2 : uint.Z (plogCommitTo s.commit
      (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi)) ≤ uint.Z lastnewi ∨
      plogCommitTo s.commit
      (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) = s.commit := by
    unfold plogCommitTo
    by_cases h : uint.Z s.commit <
        uint.Z (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi)
    · simp only [h, ↓reduceIte]; left; split <;> omega
    · simp only [h, ↓reduceIte]; right; trivial
  have HbZ := uint_Z_nonneg s.base.index'
  have HmZ := uint_Z_lt m.index
  -- the new log's records
  ihave #Hrecs' : logRecs γ s.base es' $$ []
  · rcases Hcase with ⟨rfl, -⟩ | ⟨d, e, Hd, Hnm, Hbefore, Hei, Hend, Hes'⟩
    · iexact Hrecs
    dsimp only at Hei
    icases leadPrefix_wf γ m.src s.term bL l' $$ Hp' with ⟨%Hwfl, #Hrl⟩
    have Hdlen : d < m.entries.length := (List.getElem?_eq_some_iff.mp Hd).1
    subst Hes'
    iapply logRecs_intro
    imodintro
    iintro %k %x Hk
    ipure Hk
    obtain ⟨Hk, Hr⟩ := Hk
    · have Hn : (uint.Z e.Index' - uint.Z s.base.index' - 1).toNat ≤ s.log.length := by
        unfold plogLastIndexZ at Hend; omega
      by_cases Hkn : k < (uint.Z e.Index' - uint.Z s.base.index' - 1).toNat
      · rw [List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take] at Hk
        simp only [Hkn, ↓reduceIte] at Hk
        icases logRecs_elem γ s.base s.log k x Hk (by omega) $$ Hrecs with ⟨%pt, %Hpt, #Hx⟩
        iexists pt
        iframe Hx
        ipureintro
        rw [← Hpt]
        apply plog_cut_keep _ _ _ _ _ ⟨by omega, by omega⟩
        unfold pidx
        rw [uint_Z_W64 _ (by omega) (by omega)]
        omega
      · have Hk' := Hk
        rw [List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
          Nat.min_eq_left Hn, List.getElem?_drop] at Hk'
        have Hkk := (List.getElem?_eq_some_iff.mp Hk').1
        have Hx' := prefix_lookup_Some Hk' Hpre'
        unfold plogFrom at Hx'
        rw [List.getElem?_drop] at Hx'
        have Hadd : uint.Z (m.index + W64 1) = uint.Z m.index + 1 := by word
        rw [Hadd] at Hx'
        icases logRecs_elem γ bL l' _ x Hx' (by omega) $$ Hrl with ⟨%pt, %Hpt, #Hx⟩
        iexists pt
        iframe Hx
        ipureintro
        have Hpj : pidx s.base k = W64 (uint.Z m.index +
            ((d + (k - (uint.Z e.Index' - uint.Z s.base.index' - 1).toNat) : Nat) : Int)) := by
          unfold pidx; congr 1; omega
        have Hpj' : pidx bL ((uint.Z m.index + 1 - uint.Z bL.index' - 1).toNat +
            (d + (k - (uint.Z e.Index' - uint.Z s.base.index' - 1).toNat))) =
            W64 (uint.Z m.index +
              ((d + (k - (uint.Z e.Index' - uint.Z s.base.index' - 1).toNat) : Nat) : Int)) := by
          unfold pidx; congr 1; omega
        rw [Hpj'] at Hpt
        rw [Hpj, ← Hpt]
        refine (Hagree _ ?_ ?_).1
        · rw [uint_Z_W64 _ (by omega) (by omega)]; omega
        · rw [uint_Z_W64 _ (by omega) (by omega)]; omega
  -- every justified acknowledgement of this term is below the cut
  ihave #Hkeep : □ (⌜s.term = s.term⌝ -∗ ∀ i,
      ⌜uint.Z (plogCommitTo s.commit
        (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi)) < uint.Z i⌝ -∗
      ackAgree γ s.base s.log s.term i -∗ ackAgree γ s.base es' s.term i) $$ []
  · imodintro
    iintro - %i %Hi #Ha
    rcases Hcase with ⟨rfl, -⟩ | ⟨d, e, Hd, Hnm, Hbefore, Hei, Hend, Hes'⟩
    · iexact Ha
    dsimp only at Hei
    have Hdlen : d < m.entries.length := (List.getElem?_eq_some_iff.mp Hd).1
    by_cases Hlt : uint.Z i < uint.Z e.Index'
    · iunfold ackAgree at Ha
      icases Ha with ⟨%Hil, %X0, #HX0, %Hs0⟩
      unfold ackAgree
      isplitr
      · ipureintro
        rw [Hes', plog_cut_last _ _ _ _ ⟨by omega, Hend⟩, List.length_drop]
        omega
      iexists X0
      iframe HX0
      ipureintro
      refine ⟨Hs0.1, Hs0.2.trans ?_⟩
      rw [Hes', plog_cut_keep _ _ _ _ _ ⟨by omega, Hend⟩ Hlt]
    · have Hj := Hagree e.Index' (by omega) (by omega)
      ihave %Hj' := ackAgree_term γ s.base s.log s.term i m.src bL l' e.Index' Hwf (by omega)
        (by omega) (by omega) Hj.2 $$ Hrecs Ha Hp'
      exfalso
      apply Hnm
      show plogTermAt s.base s.log e.Index' = some e.Term'
      rw [Hj', Hlb e.Index' (by omega) (by omega)]
      exact plogTermAt_lookup _ _ _ d e Hd (by simp only; omega)
  -- the new log's last index
  have Hlast'' : plogLastIndexZ s.base es' < 2 ^ 64 ∧
      (es' ≠ s.log → plogLastIndexZ s.base es' = uint.Z lastnewi) := by
    rcases Hcase with ⟨rfl, -⟩ | ⟨d, e, Hd, Hnm, Hbefore, Hei, Hend, Hes'⟩
    · exact ⟨PlogWf_range _ _ Hwl, fun h => absurd rfl h⟩
    · dsimp only at Hei
      have Hdlen : d < m.entries.length := (List.getElem?_eq_some_iff.mp Hd).1
      rw [Hes', plog_cut_last _ _ _ _ ⟨by omega, Hend⟩, List.length_drop]
      constructor
      · omega
      · intro _; omega
  have Hwl' : PlogWf s.base es' := PlogWfR_wf _ _ Hwf' Hlast''.1
  -- the new log, as a full log
  have Hfull_new : ∀ fp, FullOk s.base fp →
      (∀ j : w64, uint.Z j ≤ uint.Z m.index →
         plogTermAt base0 (fp ++ es') j = plogTermAt base0 (fp ++ s.log) j) ∧
      (∀ j : w64, uint.Z m.index ≤ uint.Z j → uint.Z j ≤ uint.Z lastnewi →
         plogTermAt base0 (fp ++ es') j = plogTermAt base0 (fpL ++ l') j ∧
         (plogTermAt base0 (fpL ++ l') j).isSome) := by
    intro fp Hf
    constructor
    · intro j Hj
      by_cases Hjb : uint.Z j < uint.Z s.base.index'
      · rw [full_term_at_le s.base fp es' j Hf (by omega),
          full_term_at_le s.base fp s.log j Hf (by omega)]
      · rw [full_term_at s.base fp es' j Hf (by omega), full_term_at s.base fp s.log j Hf (by omega)]
        by_cases Hjm : uint.Z j = uint.Z m.index
        · have : j = m.index := uint_Z_inj.mp Hjm
          rw [this, (Hagree m.index (Int.le_refl _) (by omega)).1, Hprev', Hmatch']
        · rcases Hcase with ⟨rfl, -⟩ | ⟨d, e, Hd, Hnm, Hbefore, Hei, Hend, Hes'⟩
          · rfl
          · dsimp only at Hei
            rw [Hes', plog_cut_keep _ _ _ _ _ ⟨by omega, Hend⟩ (by omega)]
    · intro j Hj1 Hj2
      obtain ⟨Heq, Hs⟩ := Hagree j Hj1 (by omega)
      rw [full_term_at s.base fp es' j Hf (by omega), full_term_at bL fpL l' j HfL.1 (by omega)]
      exact ⟨Heq, Hs⟩
  ihave #Hb := ownLogGhost_base $$ Hlg
  -- learn the leader
  ihave #Hl0 := Hl
  iunfold isLeader at Hl
  icases Hl with ⟨%qw, #Hwin⟩
  imod vote_excl _ γ id s γs V πc m.src qw Hsname slotN_sub_reg crashNs_sub_reg Hhist $$ Hnc Hslot Hvirt Hwin
    with ⟨Hnc, Hvirt, %Hex⟩
  ihave Hlg := ownLogGhost_learn γ id s kl (virt V πc) m.src qw Hrole $$ Hwin %Hex Hlg
  have HlastZ : uint.Z lastnewi < 2 ^ 64 := uint_Z_lt lastnewi
  ihave Hlg := ownLogGhost_upd γ id s
      { padoptLeader s m.src with
          log := es',
          commit := plogCommitTo s.commit
            (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) }
      (some m.src) (some m.src) (virt V πc)
      (by intro h; cases h) (by intro _ h; exact absurd h Hrole) (by intro h; cases h)
      (Int.le_refl _) Hc'1
      (Or.inl ⟨rfl, rfl, fun h => h, fun h => by cases h⟩)
      (by
        refine ⟨Hwf', ?_, ?_⟩ <;> dsimp only [padoptLeader]
        · omega
        · rcases Hc'2 with h | h
          · omega
          · rw [h]; omega)
      $$ Hlg [] [] [] [] []
  · imodintro
    iintro - %i %Hi #Ha
    simp only [padoptLeader] at Hi ⊢
    iapply Hkeep $$ [] %i [] Ha
    · ipureintro; trivial
    · ipureintro; exact Hi
  · simp only [padoptLeader]; iexact Hrecs'
  · imodintro; iintro %fp -
    iapply matchedOk_nonleader γ id _ fp (by intro h; cases h)
  · simp only [padoptLeader]; iexact Hb
  · iintro %fp %Hf3 #Hfr #Hc #Hcm0
    obtain ⟨Hf, Hw, Htle⟩ := Hf3
    obtain ⟨Hlow, Hmid⟩ := Hfull_new fp Hf
    ihave #HrF' := logRecs_full γ s.base fp es' Hf $$ Hfr Hrecs'
    ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
    have HwF' := full_wf _ _ _ Hf Hwl'
    have HwF := full_wf _ _ _ Hf Hw
    obtain ⟨Hli', Hsli⟩ := Hmid lastnewi (by omega) (Int.le_refl _)
    ihave %HmL := full_match γ (fpL ++ l') (fp ++ es') lastnewi HwLf.1 HwF' Hsli Hli'.symm $$ HrLf HrF'
    have HlastF' : plogLastIndexZ base0 (fp ++ es') = plogLastIndexZ s.base es' :=
      full_last_index _ _ _ Hf
    -- (2026-11-26, #33 parity B1) the new full log still reaches the bootstrap log's end: a cut
    -- below it would be at a boot entry, which the leader's log has too (`logRecs_boot_termAt`)
    icases logRecs_boot_termAt γ (fp ++ s.log) HwF $$ HrF with %HbtF
    icases logRecs_boot_termAt γ (fp ++ es') HwF' $$ HrF' with %HbtF'
    have Hblen : γ.reBoot <+: fp ++ s.log → γ.reBoot.length ≤ (fp ++ es').length := by
      intro Hbp
      have HbF := Hbp.length_le
      rcases Hcase with ⟨rfl, -⟩ | ⟨d, e, Hd, Hnm, Hbefore, Hei, Hend, Hes'⟩
      · exact HbF
      dsimp only at Hei
      have Hdlen : d < m.entries.length := (List.getElem?_eq_some_iff.mp Hd).1
      by_cases Hne : es' = s.log
      · rw [Hne]; exact HbF
      have HlenF' : ((fp ++ es').length : Int) = uint.Z lastnewi := by
        have := Hlast''.2 Hne
        rw [← HlastF'] at this
        unfold plogLastIndexZ at this; rw [base0_index] at this; omega
      apply Nat.le_of_not_lt
      intro Hlt
      have HeT : plogTermAt s.base es' e.Index' = some e.Term' := by
        rw [Hbatch e.Index' (by omega) (by omega)]
        exact plogTermAt_lookup _ _ _ d e Hd (by simp only; omega)
      apply Hnm
      show plogTermAt s.base s.log e.Index' = some e.Term'
      rw [← full_term_at s.base fp s.log e.Index' Hf (by omega),
        ← HbtF e.Index' (by omega) (by omega), HbtF' e.Index' (by omega) (by omega),
        full_term_at s.base fp es' e.Index' Hf (by omega)]
      exact HeT
    iexists fp
    isplitr
    · ipureintro
      refine ⟨⟨Hf, Hwl', ?_⟩, fun Hr => absurd rfl Hr, Hblen⟩
      intro j x Hx
      refine ⟨?_, fun h => by cases h⟩
      show uint.Z x ≤ uint.Z s.term
      by_cases Hjm : uint.Z j ≤ uint.Z m.index
      · rw [Hlow j Hjm] at Hx; exact (Htle j x Hx).1
      by_cases HjL : uint.Z j ≤ uint.Z lastnewi
      · rw [(Hmid j (by omega) HjL).1] at Hx; exact HwLf.2 j x Hx
      rcases Hcase with ⟨rfl, -⟩ | ⟨d, e, Hd, Hnm, Hbefore, Hei, Hend, Hes'⟩
      · exact (Htle j x Hx).1
      · exfalso
        have Hr := (plogTermAt_some_range _ _ _ _ Hx).2
        rw [HlastF'] at Hr
        have Hne : es' ≠ s.log := by
          intro Heq
          dsimp only at Hei
          have Hdlen : d < m.entries.length := (List.getElem?_eq_some_iff.mp Hd).1
          apply Hnm
          show plogTermAt s.base s.log e.Index' = some e.Term'
          rw [← Heq, Hbatch e.Index' (by omega) (by omega)]
          exact plogTermAt_lookup _ _ _ d e Hd (by simp only; omega)
        rw [Hlast''.2 Hne] at Hr
        omega
    isplitr
    · iexact Hfr
    have HXle : uint.Z (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) ≤ uint.Z lastnewi := by split <;> omega
    have HXm : uint.Z (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) ≤ uint.Z m.commit := by split <;> omega
    isplitr
    · simp only [padoptLeader, plogCommitTo]
      generalize (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) = X at HXle HXm ⊢
      split
      · iapply commitIn_move γ (fpL ++ l') (fp ++ es') X s.term s.term (Int.le_refl _)
          HwLf.1 HwF' (full_term_at_some _ _ lastnewi Hsli HXle) (HmL X HXle).symm $$ HrLf HrF'
        iapply commitIn_le γ (fpL ++ l') m.commit X s.term HwLf.1 HXm $$ HrLf Hmc
      · iapply commitIn_move γ (fp ++ s.log) (fp ++ es') s.commit s.term s.term (Int.le_refl _)
          HwF HwF' (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _,
            by rw [full_last_index _ _ _ Hf]; exact Hcl⟩)
          (Hlow s.commit Hcidx) $$ HrF HrF' Hc
    isplitr
    · simp only [cprefix, plogCommitTo]
      generalize (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) = X at HXle HXm ⊢
      split
      · ihave %Htk := full_take_eq γ (fpL ++ l') (fp ++ es') X HwLf.1 HwF'
          (full_term_at_some _ _ lastnewi Hsli HXle) (HmL X HXle) $$ HrLf HrF'
        rw [← Htk]
        iapply isCommitted_mono γ _ _ (take_prefix_le _ _ _ (by omega)) $$ Hmcm
      · ihave %Htk := full_take_eq γ (fp ++ s.log) (fp ++ es') s.commit HwF HwF'
          (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _,
            by rw [full_last_index _ _ _ Hf]; exact Hcl⟩)
          (Hlow s.commit Hcidx).symm $$ HrF HrF'
        rw [← Htk]; iexact Hcm0
    isplitr
    rotate_left
    · iright; iexists m.src
      isplitl; · first | iexact Hl0 | (rw [← Hterm]; iexact Hl0)
      ipureintro; exact Hfid
    · imodintro
      iintro %t %i %Ht #Hh
      simp only [bnd, padoptLeader]
      rcases Hcase with ⟨rfl, -⟩ | ⟨d, e, Hd, Hnm, Hbefore, Hei, Hend, Hes'⟩
      · iexact Hh
      dsimp only at Hei
      have Hdlen : d < m.entries.length := (List.getElem?_eq_some_iff.mp Hd).1
      iapply hist_replace γ (fp ++ s.log) (fp ++ es') (fpL ++ l') t i s.term
        (uint.Z s.term + 1) (uint.Z s.term + 1) (uint.Z e.Index') e.Index' lastnewi
        (Int.le_refl _) Ht (by omega) (by omega) ⟨Int.le_refl _, by omega⟩
        ?_ ?_ ?_ ?_ $$ HLf Hh
      · intro j Hj
        by_cases Hjb : uint.Z j < uint.Z s.base.index'
        · rw [full_term_at_le s.base fp es' j Hf (by omega),
            full_term_at_le s.base fp s.log j Hf (by omega)]
        · rw [full_term_at s.base fp es' j Hf (by omega),
            full_term_at s.base fp s.log j Hf (by omega), Hes',
            plog_cut_keep _ _ _ _ _ ⟨by omega, Hend⟩ Hj]
      · intro j Hj
        exact Hmid j (by omega) Hj.2
      · rw [full_term_at s.base fp s.log e.Index' Hf (by omega),
          full_term_at bL fpL l' e.Index' HfL.1 (by omega), Hlb e.Index' (by omega) (by omega),
          plogTermAt_lookup _ _ _ d e Hd (by simp only; omega)]
        exact Hnm
      · intro j Hj
        refine (plogTermAt_none_range _ _ _).mpr (Or.inr ?_)
        rw [HlastF', Hes', plog_cut_last _ _ _ _ ⟨by omega, Hend⟩, List.length_drop]
        omega
  icases ownLogGhost_ack_at γ id
      { padoptLeader s m.src with
          log := es',
          commit := plogCommitTo s.commit
            (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) }
      (some m.src) (virt V πc) lastnewi s.term rfl (by simp [padoptLeader])
      (by intro h; simp [padoptLeader] at h)
      $$ [] [] [] Hlg with ⟨Hlg, #Hj, #Hack⟩
  · iapply ackInF_intro γ m.src s.term bL l' fpL lastnewi
      (Hagree lastnewi (by omega) (by omega)).2 $$ Hp' Hpf'
  · unfold ackOk
    iintro %_
    simp only [padoptLeader]
    obtain ⟨Heq, Hs⟩ := Hagree lastnewi (by omega) (by omega)
    iapply ackAgree_intro γ s.base es' s.term lastnewi m.src bL l' fpL Hlast' Hs Heq.symm
      $$ Hp' Hpf'
  · iintro %fp %Hf2 #Hfr -
    obtain ⟨Hf, Hw⟩ := Hf2
    simp only [padoptLeader, bnd] at Hf Hw ⊢
    obtain ⟨-, Hmid⟩ := Hfull_new fp Hf
    ihave #HrF' := logRecs_full γ s.base fp es' Hf $$ Hfr Hrecs'
    obtain ⟨Hli', Hsli⟩ := Hmid lastnewi (by omega) (Int.le_refl _)
    iapply hist_of_agree γ (fp ++ es') (fpL ++ l') s.term lastnewi _ (full_wf _ _ _ Hf Hw) Hsli
      Hli'.symm $$ HrF'
    unfold okL
    ileft
    iexists s.term
    isplitr
    · ipureintro; omega
    · iexact HLf
  have Hsnoc := virt_snoc V πc (.ack s.term lastnewi)
  have Hfresh' : PromsFresh V (πc ++ [.ack s.term lastnewi]) :=
    PromsFresh_snoc V πc _ Hfresh trivial
  imodintro
  iframe Hnc
  iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.ack s.term lastnewi]) (some m.src) Hsname Hidnz
    Hmode Hfresh' $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · iapply promsJust_snoc $$ Hpend Hj
  · ipureintro; rw [Hsnoc]; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ [] []
    · iapply outbox_add_eq γ id s _ V πc (.ack s.term lastnewi) _ (by rfl) trivial
        (by role_tac) (by role_tac) $$ Hout
    iapply (outMsgOk_pend γ id (psendMsgs _ _) _ _ _ (fun _ => OutPend_follower _ _ _ rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))
    rw [Hsnoc]
    imodintro
    iintro #Hf
    iapply isMessage_appResp $$ [] []
    · iapply Hack $$ Hf
    -- `lastnewi` is within the leader's log: the batch's last entry is there (stage R8a)
    unfold ackIn; iright
    iexists m.src, bL, l'
    iframe Hp'
    ipureintro
    obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp (Hagree lastnewi (by omega) (by omega)).2
    exact (plogTermAt_some_range _ _ _ _ Hx).2
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · rw [Hsnoc]
    iapply ownLogGhost_mono γ id
      { padoptLeader s m.src with
          log := es',
          commit := plogCommitTo s.commit
            (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) } _ (some m.src) _
      (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_accept γ id s _ m Hty Hdst Hterm ?_ ?_ ?_ $$ Hdw Hm Hf3
    all_goals first | rfl | exact fun e he => plogMaybeAppend_mem _ _ _ _ _ _ Happ e he

/-- Freezing a batch of stamped entries into the leader's term log: their indices are
past everything in it (`leadLogOwn`'s bound) and do not wrap. Each is frozen with the
predecessor term `ptf k`. -/
theorem term_log_insert_stamped (γt : GName) (M : GMap w64 (EntryM × w64)) (T : w64)
    (L : Int) (ents : List EntryM) (ptf : Nat → w64) :
    0 ≤ L → L + (ents.length : Int) < 2 ^ 64 →
    (∀ i, (M !! i).isSome → uint.Z i ≤ L) →
    ⊢ ghostMapAuth (GF := GF) γt 1 M -∗ ([∗map] i ↦ e ∈ M, i ↪[γt]□ e) ==∗
      ∃ M' : GMap w64 (EntryM × w64),
        ghostMapAuth γt 1 M' ∗ ([∗map] i ↦ e ∈ M', i ↪[γt]□ e) ∗
        ⌜∀ i, (M' !! i).isSome → uint.Z i ≤ L + (ents.length : Int)⌝ ∗
        [∗list] k ↦ e ∈ ents.mapIdx (stamp T (W64 L)),
          e.Index' ↪[γt]□ ((e, ptf k) : EntryM × w64) := by
  intro HL Hnw Hdom
  obtain ⟨r, rfl⟩ : ∃ r, ents = r.reverse := ⟨ents.reverse, by simp⟩
  induction r with
  | nil =>
    iintro Hauth #Hfr
    imodintro
    iexists M
    iframe Hauth Hfr
    isplitr
    · ipureintro; intro i Hi; have := Hdom i Hi; simp only [List.reverse_nil, List.length_nil]; omega
    · rw [List.reverse_nil, List.mapIdx_nil]; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons x r IH =>
    rw [List.reverse_cons] at Hnw ⊢
    generalize r.reverse = ents at Hnw IH ⊢
    simp only [List.length_append, List.length_singleton] at Hnw
    iintro Hauth #Hfr
    imod IH (by omega) $$ Hauth Hfr with ⟨%M', Hauth, #Hfr', %Hdom', #Hents⟩
    have Hidx : uint.Z (stamp T (W64 L) ents.length x).Index' = L + 1 + ents.length := by
      simp only [stamp]; exact stamp_index_eq L ents.length HL (by omega)
    have Hfresh : M' !! (stamp T (W64 L) ents.length x).Index' = none := by
      cases Hm : M' !! (stamp T (W64 L) ents.length x).Index' with
      | none => rfl
      | some _ =>
        have := Hdom' _ (by rw [Hm]; rfl)
        omega
    imod ghost_map_insert_persist _ ((stamp T (W64 L) ents.length x), ptf ents.length) Hfresh $$ Hauth
      with ⟨Hauth, #Hnew⟩
    imodintro
    iexists M'.insert (stamp T (W64 L) ents.length x).Index' ((stamp T (W64 L) ents.length x), ptf ents.length)
    iframe Hauth
    isplitr
    · iapply (BigSepM.bigSepM_insert (Φ := fun i e => iprop(i ↪[γt]□ e)) Hfresh).2
      isplitr
      · iexact Hnew
      · iexact Hfr'
    isplitr
    · ipureintro
      intro i Hi
      simp only [List.length_append, List.length_singleton]
      by_cases Hie : i = (stamp T (W64 L) ents.length x).Index'
      · rw [Hie, Hidx]; omega
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm Hie)] at Hi
        have := Hdom' i Hi; omega
    · rw [List.mapIdx_concat]
      iapply (BigSepL.bigSepL_snoc (Φ := fun k (e : EntryM) =>
        iprop(e.Index' ↪[γt]□ ((e, ptf k) : EntryM × w64)))).2
      isplitr
      · iexact Hents
      · rw [List.length_mapIdx]; iexact Hnew

/-- Stamping a batch with its tickets gives the entries' data (2026-10-10; D21 M6: each client
operation's ticket becomes its index). -/
private theorem entData_mapIdx_stampF (γ : RaftNames) (ents : List EntryM)
    (f : Nat → EntryM → EntryM)
    (Hf : ∀ k e, ∃ t i, f k e = { e with Term' := t, Index' := i }) :
    ⊢ ([∗list] e ∈ ents, propData (GF := GF) γ e) -∗ ([∗list] e ∈ ents, entTk γ e) ==∗
      [∗list] x ∈ ents.mapIdx f, entData γ x := by
  induction ents generalizing f with
  | nil =>
    iintro _ _
    imodintro
    rw [List.mapIdx_nil]
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (e : EntryM) => entData (GF := GF) γ e)).2
    iempintro
  | cons e es ih =>
    iintro #Hd Htk
    icases (BigSepL.bigSepL_cons (Φ := fun _ (e : EntryM) => propData (GF := GF) γ e)).1 $$ Hd
      with ⟨#He, #Hes⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ (e : EntryM) => entTk (GF := GF) γ e)).1 $$ Htk
      with ⟨Ht, Hts⟩
    rw [List.mapIdx_cons]
    obtain ⟨t, i, Hfe⟩ := Hf 0 e
    rw [Hfe]
    imod propData_stampTk γ e t i $$ He Ht with #He'
    imod ih (fun k => f (k + 1)) (fun k e => Hf (k + 1) e) $$ Hes Hts with #Hes'
    imodintro
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (e : EntryM) => entData (GF := GF) γ e)).2
    iframe He' Hes'

variable [CrashGS GF] in
private theorem entData_mapIdx_stamp (γ : RaftNames) (t L : w64) (ents : List EntryM) :
    ⊢ ([∗list] e ∈ ents, propData (GF := GF) γ e) -∗ ([∗list] e ∈ ents, entTk γ e) ==∗
      [∗list] x ∈ ents.mapIdx (stamp t L), entData γ x :=
  entData_mapIdx_stampF γ ents (stamp t L) (fun k e => ⟨t, L + W64 1 + W64 k, rfl⟩)

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- `Step.propose`: the stamped entries go into the leader's term log
(`term_log_insert_stamped`), which gives each its `isEntryR` (the first after the old
last entry, the rest after each other); the self-acknowledgement is the node's own to
allocate. (Rocq's `let s' := pappend s (imap …) in` is inlined.) -/
theorem ownRaftGhost_step_propose (γ : RaftNames) (id : w64) (s : PState)
    (ents : List EntryM) (n : Nat) :
    s.role = .leader →
    plogLastIndexZ s.base s.log + (ents.length : Int) < 2 ^ 64 →
    -- (2026-10-18, D19b stage 5) the new entries' indices are covered by the receipt `⧖ n`
    plogLastIndexZ s.base s.log + (ents.length : Int) ≤ (n : Int) + γ.reBoot.length →
    -- (2026-11-12, trace-check's G3 (a)) at a traced cluster no conf entry (the proposal's,
    -- `isMessage`'s clause): each new record carries it (`ev2Rec`)
    (∀ e ∈ ents, TrNoConf γ e) →
    ⊢ ⧖ n -∗ ([∗list] e ∈ ents, propData (GF := GF) γ e) -∗ ([∗list] e ∈ ents, entTk γ e) -∗
      -- (2026-10-29, stage U5) an empty `ConfChangeV2` of the batch at a joint configuration
      (□ ∀ (fp' : List EntryM) (k : Nat) (x : EntryM),
        ⌜FullOk s.base fp' ∧ (ents.mapIdx (stamp s.term (plastIndex s)))[k]? = some x ∧
          γ.reDyn ≠ none ∧ IsEmptyV2 x⌝ -∗
        logRecs γ base0 fp' -∗
        ∃ (M : DecMap) (c : CfgM), decLb γ M ∗
          ⌜CfgAt γ M ((fp' ++ s.log) ++ (ents.mapIdx (stamp s.term (plastIndex s))).take k) c ∧
            c.joint = true⌝) -∗
      ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs (pappend s (ents.mapIdx (stamp s.term (plastIndex s))))
          [pselfAck id (pappend s (ents.mapIdx (stamp s.term (plastIndex s))))]) md := by
  intro Hrole Hnw Hrb Htrnc
  rw [show plastIndex s = W64 (plogLastIndexZ s.base s.log) from rfl]
  generalize HL : plogLastIndexZ s.base s.log = L at Hnw Hrb ⊢
  iintro #Hrcpt #Hed Htk #Hev Hown
  imod entData_mapIdx_stamp γ s.term (W64 L) ents $$ Hed Htk with #Hnwd
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · unfold leaderWit; rw [Hrole]; iexact Hlead
  iunfold ownLogGhost at Hlg
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  rw [leadLogOwn_leader γ s terms Hrole]
  icases Htlog with ⟨%γt, %M, %l0, %Hγt, Htauth, #Htel, %Hdom, %Hpre, #Hlf⟩
  rw [campOwn_leader γ id _ s _ Hrole]
  icases Hcown with ⟨%F0, #Hc0, %HF0⟩
  obtain ⟨Hwf, Hbc, Hcl⟩ := Hlog_ok
  obtain ⟨Hfp, Hwl, Htle⟩ := Hfull
  have HL0 : 0 ≤ L := by rw [← HL]; exact plogLastIndexZ_nonneg _ _
  have HLF : plogLastIndexZ base0 (fp ++ s.log) = L := by rw [← HL]; exact full_last_index _ _ _ Hfp
  have Hpt0 : (plogLast s.base s.log).term' = s.term := by
    rw [← full_last s.base fp s.log Hfp]; exact HF0.2.2
  imod term_log_insert_stamped γt M s.term L ents (fun _ => s.term) HL0 Hnw (by rw [← HL]; exact Hdom) $$ Htauth Htel with
    ⟨%M', Htauth, #Htel', %Hdom', #Hnew⟩
  ihave #Htl : isTermLog γ id s.term γt s.base l0 $$ []
  · unfold isTermLog
    iexists γm
    isplitr
    · ipureintro; exact Htname
    · icases BigSepM.bigSepM_lookup (Φ := fun t (x : TermRec) => iprop(t ↪[γm]□ x ∗ campKey γ id t))
        Hγt $$ Htfrags with ⟨#Hx, -⟩
      iexact Hx
  have Hnwk : ∀ (k : Nat) (x : EntryM), (ents.mapIdx (stamp s.term (W64 L)))[k]? = some x →
      uint.Z x.Index' = L + 1 + k ∧ x.Term' = s.term := by
    intro k x Hk
    rw [List.getElem?_mapIdx] at Hk
    cases Hy : ents[k]? with
    | none => rw [Hy] at Hk; cases Hk
    | some y =>
      rw [Hy] at Hk; cases Hk
      have := (List.getElem?_eq_some_iff.mp Hy).1
      exact ⟨stamp_index_eq L k HL0 (by omega), rfl⟩
  have Hlen : (ents.mapIdx (stamp s.term (W64 L))).length = ents.length := List.length_mapIdx
  have Hnwtr : ∀ (k : Nat) (x : EntryM), (ents.mapIdx (stamp s.term (W64 L)))[k]? = some x →
      TrNoConf γ x := by
    intro k x Hk
    rw [List.getElem?_mapIdx] at Hk
    cases Hy : ents[k]? with
    | none => rw [Hy] at Hk; cases Hk
    | some y =>
      rw [Hy] at Hk; cases Hk
      intro ht hc
      exact Htrnc y (List.mem_of_getElem? Hy) ht ((isConfEnt_stamp _ _ _ y).1 hc)
  generalize Hnwdef : ents.mapIdx (stamp s.term (W64 L)) = nw at Hnwk Hlen Hnwtr ⊢
  have HlenL : uint.Z s.base.index' + (s.log.length : Int) = L := by rw [← HL]; rfl
  have HbZ := uint_Z_nonneg s.base.index'
  have Hwl' : PlogWf s.base (s.log ++ nw) :=
    (PlogWf_app _ _ _).mpr ⟨Hwl, fun k e Hk => by have := (Hnwk k e Hk).1; push_cast; omega⟩
  ihave #HrecsOC := logRecs_core γ s.base s.log $$ Hrecs
  ihave #HfrecsC := logRecs_core γ base0 fp $$ Hfrecs
  ihave #HrecsC : logRecsC γ s.base (s.log ++ nw) $$ []
  · iapply logRecsC_intro'
    imodintro
    iintro %k %x Hk
    ipure Hk
    obtain ⟨Hk, Hr⟩ := Hk
    by_cases Hkl : k < s.log.length
    · rw [List.getElem?_append_left Hkl] at Hk
      icases logRecsC_elem γ s.base s.log k x Hk Hr $$ HrecsOC with ⟨%pt, %Hpt, #Hx⟩
      iexists pt
      iframe Hx
      ipureintro
      rw [plogTermAt_app_l]
      · exact Hpt
      · unfold pidx plogLastIndexZ; rw [uint_Z_W64 _ (by omega) (by omega)]; omega
    · rw [List.getElem?_append_right (by omega)] at Hk
      obtain ⟨Hxi, Hxt⟩ := Hnwk _ x Hk
      ihave #Hxe := BigSepL.bigSepL_lookup (Φ := fun k (e : EntryM) =>
        iprop(e.Index' ↪[γt]□ ((e, s.term) : EntryM × w64))) Hk $$ Hnew
      iexists s.term
      isplitr
      · ipureintro
        have Hp : pidx s.base k = W64 (L + ((k - s.log.length : Nat) : Int)) := by
          unfold pidx; congr 1; omega
        rw [Hp]
        by_cases Hk0 : k - s.log.length = 0
        · rw [Hk0, plogTermAt_app_l]
          · rw [show L + ((0 : Nat) : Int) = L by omega, ← HL, plogTermAt_last_r _ _ Hwf (by omega), Hpt0]
          · rw [uint_Z_W64 _ (by omega) (by omega), HL]; omega
        · rw [plogTermAt_app_r _ _ _ _ (by rw [uint_Z_W64 _ (by omega) (by omega), HL]; omega)]
          have Hy : (k - s.log.length - 1) < nw.length := by
            have := (List.getElem?_eq_some_iff.mp Hk).1; omega
          obtain ⟨y, Hy'⟩ : ∃ y, nw[k - s.log.length - 1]? = some y :=
            ⟨_, List.getElem?_eq_getElem Hy⟩
          have : (uint.Z (W64 (L + ((k - s.log.length : Nat) : Int))) -
              plogLastIndexZ s.base s.log - 1).toNat = k - s.log.length - 1 := by
            rw [uint_Z_W64 _ (by omega) (by omega), HL]; omega
          rw [this, Hy']
          simp only [Option.map_eq_map, Option.map_some]
          rw [(Hnwk _ y Hy').2]
      · unfold isEntryC
        ileft
        iexists id, γt, s.base, l0, F0
        rw [Hxt]
        iframe Hl Htl Hc0 Hxe
        isplitr
        · ipureintro
          rw [HLF] at HF0
          unfold PtOk
          refine ⟨by omega, Int.le_refl _, fun h => by omega, fun _ => rfl⟩
        isplitr
        · iapply BigSepL.bigSepL_lookup (Φ := fun _ (e : EntryM) => entData (GF := GF) γ e)
            Hk $$ Hnwd
        -- (2026-10-18, D19b stage 5) its index is covered by the receipt
        have Hkl : k - s.log.length < nw.length := (List.getElem?_eq_some_iff.mp Hk).1
        iapply (preceipt_mono (GF := GF)
          (show (uint.Z x.Index').toNat - γ.reBoot.length ≤ n by omega))
        iexact Hrcpt
  ihave #Hrecs' : logRecs γ s.base (s.log ++ nw) $$ []
  · iapply logRecs_intro
    imodintro
    iintro %k %x Hk
    ipure Hk
    obtain ⟨Hk, Hr⟩ := Hk
    by_cases Hkl : k < s.log.length
    · have Hk' := Hk
      rw [List.getElem?_append_left Hkl] at Hk'
      icases logRecs_elem γ s.base s.log k x Hk' Hr $$ Hrecs with ⟨%pt, %Hpt, #Hx⟩
      iexists pt
      iframe Hx
      ipureintro
      rw [plogTermAt_app_l]
      · exact Hpt
      · unfold pidx plogLastIndexZ; rw [uint_Z_W64 _ (by omega) (by omega)]; omega
    · icases logRecsC_elem γ s.base (s.log ++ nw) k x Hk Hr $$ HrecsC with ⟨%pt, %Hpt, #Hx⟩
      iexists pt
      isplitr; · ipureintro; exact Hpt
      iapply isEntryR_of_core_ev2 γ x pt $$ Hx
      have Hk' := Hk
      rw [List.getElem?_append_right (by omega)] at Hk'
      unfold ev2Rec
      isplitr; · ipureintro; exact Hnwtr _ x Hk'
      iintro %Hc
      icases Hev $$ %fp %(k - s.log.length) %x
        %(⟨Hfp, Hk', Hc.1, Hc.2⟩ : FullOk s.base fp ∧ nw[k - s.log.length]? = some x ∧
          γ.reDyn ≠ none ∧ IsEmptyV2 x) Hfrecs with ⟨%M0, %c, #HM0, %Hcf⟩
      have Htk : (fp ++ s.log) ++ nw.take (k - s.log.length) =
          (fp ++ (s.log ++ nw)).take (fp.length + k) := by
        have Hkk : fp.length + k = (fp ++ s.log).length + (k - s.log.length) := by
          simp only [List.length_append]; omega
        rw [Hkk, ← List.append_assoc, List.take_length_add_append]
      rw [Htk] at Hcf
      ihave #He2 := ev2Rec_of_prefix γ s.base fp (s.log ++ nw) k x pt M0 c Hfp Hwl' Hk Hpt
        Hcf.1 Hcf.2 (Hnwtr _ x Hk') $$ HfrecsC HrecsC HM0
      iunfold ev2Rec at He2
      icases He2 with ⟨-, #He2⟩
      iapply He2 $$ %Hc
  ihave #Hlf' : leadFrags γt l0 (s.log ++ nw) $$ []
  · unfold leadFrags
    iapply (BigSepL.bigSepL_append (Φ := fun k (e : EntryM) =>
      if l0.length ≤ k then iprop(∃ pt : w64, e.Index' ↪[γt]□ ((e, pt) : EntryM × w64))
      else iprop(True))).2
    isplitr
    · iexact Hlf
    iapply BigSepL.bigSepL_forall_elim
    iintro %k %x Hk
    ipure Hk
    have Hle : l0.length ≤ k + s.log.length := by have := Hpre.length_le; omega
    simp only [Hle, ↓reduceIte]
    iexists s.term
    iapply BigSepL.bigSepL_lookup (Φ := fun k (e : EntryM) =>
        iprop(e.Index' ↪[γt]□ ((e, s.term) : EntryM × w64))) Hk $$ Hnew
  have Hwl' : PlogWf s.base (s.log ++ nw) :=
    (PlogWf_app _ _ _).mpr ⟨Hwl, fun k e Hk => by have := (Hnwk k e Hk).1; push_cast; omega⟩
  have HkeepF : ∀ j : w64, (plogTermAt base0 (fp ++ s.log) j).isSome →
      plogTermAt base0 (fp ++ (s.log ++ nw)) j = plogTermAt base0 (fp ++ s.log) j := by
    intro j Hj
    rw [← List.append_assoc]
    apply plogTermAt_app_l
    cases Hx : plogTermAt base0 (fp ++ s.log) j with
    | none => rw [Hx] at Hj; cases Hj
    | some x => exact (plogTermAt_some_range _ _ _ _ Hx).2
  have HtF' : TermsLe (pappend s nw) (fp ++ (pappend s nw).log) := by
    intro j x Hx
    refine ⟨?_, fun h => by rw [show (pappend s nw).role = s.role from rfl, Hrole] at h; cases h⟩
    show uint.Z x ≤ uint.Z s.term
    have Hx' : plogTermAt base0 ((fp ++ s.log) ++ nw) j = some x := by
      rw [List.append_assoc]; exact Hx
    by_cases Hj : uint.Z j ≤ L
    · rw [plogTermAt_app_l _ _ _ _ (by rw [HLF]; exact Hj)] at Hx'
      exact (Htle j x Hx').1
    · rw [plogTermAt_app_r _ _ _ _ (by rw [HLF]; omega)] at Hx'
      cases Hy : nw[(uint.Z j - plogLastIndexZ base0 (fp ++ s.log) - 1).toNat]? with
      | none => rw [Hy] at Hx'; cases Hx'
      | some y =>
        rw [Hy] at Hx'
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at Hx'
        rw [← Hx', (Hnwk _ y Hy).2]; exact Int.le_refl _
  have Hlog_ok' : LogOk (pappend s nw) := by
    refine ⟨PlogWf_wfR _ _ Hwl', Hbc, ?_⟩
    show uint.Z s.commit ≤ plogLastIndexZ s.base (s.log ++ nw)
    unfold plogLastIndexZ at Hcl ⊢
    rw [List.length_append]; push_cast; omega
  have Hfull' : FullOk (pappend s nw).base fp ∧ PlogWf (pappend s nw).base (pappend s nw).log ∧
      TermsLe (pappend s nw) (fp ++ (pappend s nw).log) := ⟨Hfp, Hwl', HtF'⟩
  ihave #Hcown' : campOwn γ id (virt V πc).camps (pappend s nw) (fp ++ (pappend s nw).log) $$ []
  · rw [campOwn_leader γ id _ (pappend s nw) _ Hrole, show (pappend s nw).term = s.term from rfl]
    iexists F0
    iframe Hc0
    ipureintro
    refine ⟨HF0.1.trans (by rw [show (pappend s nw).log = s.log ++ nw from rfl,
      ← List.append_assoc]; exact List.prefix_append _ _), ?_, ?_⟩
    · have := HF0.2.1
      show _ < plogLastIndexZ base0 (fp ++ (s.log ++ nw))
      have Heq : plogLastIndexZ base0 (fp ++ (s.log ++ nw)) =
          plogLastIndexZ base0 (fp ++ s.log) + (nw.length : Int) := by
        unfold plogLastIndexZ; simp only [List.length_append]; push_cast; omega
      omega
    · show (plogLast base0 (fp ++ (s.log ++ nw))).term' = s.term
      unfold plogLast
      rw [← List.append_assoc, List.getLast?_append]
      cases Hy : nw.getLast? with
      | none =>
        simp only [Option.none_or]
        have := HF0.2.2
        unfold plogLast at this
        exact this
      | some y =>
        simp only [Option.some_or]
        exact (Hnwk _ y (getLast?_some_getElem? _ _ Hy)).2
  ihave #Hclink' : campLink γ id (virt V πc).camps (pappend s nw).term (fp ++ (pappend s nw).log) $$ []
  · rw [show (pappend s nw).term = s.term from rfl]
    iapply campLink_prefix γ id _ s.term _ _ (by
      rw [show (pappend s nw).log = s.log ++ nw from rfl, ← List.append_assoc]
      exact List.prefix_append _ _) $$ Hclink
  ihave #Hhists' : histsOk γ (pappend s nw) kl (fp ++ (pappend s nw).log) (virt V πc).acks $$ []
  · unfold histsOk
    iapply BigSepM.bigSepM_impl $$ Hhists
    imodintro
    iintro %k %u %Hk #Hk
    rw [show (pappend s nw).log = s.log ++ nw from rfl, show bnd (pappend s nw) kl = bnd s kl from rfl]
    iapply hist_keep γ (fp ++ s.log) _ k.1 k.2 (bnd s kl) (fun j _ hj => HkeepF j hj) $$ Hk
  ihave #Hcommit' : commitIn γ (fp ++ (pappend s nw).log) (pappend s nw).commit (pappend s nw).term $$ []
  · rw [show (pappend s nw).log = s.log ++ nw from rfl, show (pappend s nw).commit = s.commit from rfl,
      show (pappend s nw).term = s.term from rfl]
    have Hcl' : uint.Z s.commit ≤ plogLastIndexZ base0 (fp ++ s.log) := by rw [HLF, ← HL]; exact Hcl
    iapply commitIn_agree γ (fp ++ s.log) _ s.commit s.term s.term (Int.le_refl _)
      (HkeepF s.commit (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _,
        Hcl'⟩))
      (take_of_prefix (by rw [← List.append_assoc]; exact List.prefix_append _ _)
        (by unfold plogLastIndexZ at Hcl'; rw [base0_index] at Hcl'; omega)) $$ Hcommit
  ihave Htlog' : leadLogOwn γ (pappend s nw) terms $$ [Htauth]
  · rw [leadLogOwn_leader γ (pappend s nw) terms Hrole, show (pappend s nw).term = s.term from rfl,
      show (pappend s nw).base = s.base from rfl, show (pappend s nw).log = s.log ++ nw from rfl]
    iexists γt, M', l0
    iframe Htauth Htel' Hlf'
    ipureintro
    refine ⟨Hγt, fun i Hi => ?_, Hpre.trans (List.prefix_append _ _)⟩
    have := Hdom' i Hi
    show uint.Z i ≤ plogLastIndexZ s.base (s.log ++ nw)
    unfold plogLastIndexZ at HL ⊢
    rw [List.length_append]; push_cast; omega
  ihave #Hmatched' : matchedOk γ id (pappend s nw) fp $$ []
  · ihave #Hm2 := matchedOk_leader_elim γ id s fp Hrole $$ Hmatched
    iapply matchedOk_leader_intro γ id (pappend s nw) fp Hrole
    rw [show (pappend s nw).matched = s.matched from rfl, show (pappend s nw).term = s.term from rfl,
      show (pappend s nw).log = s.log ++ nw from rfl]
    iapply BigSepM.bigSepM_impl $$ Hm2
    imodintro
    iintro %v %i %Hvi (#Ha | %Hself)
    · ileft; iexact Ha
    · iright; ipureintro
      obtain ⟨Hv, Hil, Hlt⟩ := Hself
      have HiL : uint.Z i ≤ plogLastIndexZ base0 (fp ++ s.log) := Hil
      refine ⟨Hv, ?_, fun j x Hj Hx => Hlt j x Hj ?_⟩
      · have : plogLastIndexZ base0 (fp ++ (s.log ++ nw)) =
            plogLastIndexZ base0 (fp ++ s.log) + (nw.length : Int) := by
          unfold plogLastIndexZ; simp only [List.length_append]; push_cast; omega
        omega
      · have Hs : (plogTermAt base0 (fp ++ s.log) j).isSome :=
          plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by omega⟩
        rw [← HkeepF j Hs]; exact Hx
  ihave #Hacks_ok' : acksOk γ (pappend s nw) (virt V πc).acks $$ []
  · iapply acksOk_leader γ (pappend s nw) (virt V πc).acks Hrole
  ihave #Hkl' := klOk_step γ id s (pappend s nw) kl kl (Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩) $$ Hkl
  ihave %Hkls : ⌜kl.isSome⌝ $$ []
  · cases kl with
    | some _ => ipureintro; rfl
    | none =>
      iunfold klOk at Hkl
      icases Hkl with %H
      exact absurd Hrole H
  have Hterms_ok' : TermsOk terms (pappend s nw) := Hterms_ok
  have Hacks_term' : AcksTerm (pappend s nw) (virt V πc).acks := Hacks_term
  have Hlacks' : LeadAcksOk (pappend s nw) (virt V πc).acks := by
    refine ⟨fun hc => absurd hc (by show s.role ≠ .candidate; rw [Hrole]; decide),
      fun _ i hi => ?_⟩
    have := Hlacks.2 Hrole i hi
    show uint.Z i ≤ plogLastIndexZ s.base (s.log ++ nw)
    unfold plogLastIndexZ at this ⊢
    rw [List.length_append]; push_cast; omega
  have Hcamps_ok' : ∀ T, ((virt V πc).camps !! T).isSome → uint.Z T ≤ uint.Z (pappend s nw).term := Hcamps_ok
  have Hwins_ok' : WinsOk wins (pappend s nw) := Hwins_ok
  ihave #Hrecs'' : logRecs γ (pappend s nw).base (pappend s nw).log $$ []
  · rw [show (pappend s nw).base = s.base from rfl, show (pappend s nw).log = s.log ++ nw from rfl]
    iexact Hrecs'
  ihave #Hbase'' : baseOk γ (pappend s nw).base $$ []
  · rw [show (pappend s nw).base = s.base from rfl]; iexact Hbase
  ihave #Hvlogs_ok' : vlogsOk γ (pappend s nw) (virt V πc).acks (virt V πc).vlogs $$ []
  · rw [show vlogsOk (GF := GF) γ (pappend s nw) (virt V πc).acks (virt V πc).vlogs = vlogsOk γ s (virt V πc).acks (virt V πc).vlogs from rfl]
    iexact Hvlogs_ok
  have Hevs' : EvsOk (pappend s nw).term (virt V πc) := Hevs
  ihave #Hcmt' : isCommitted γ (cprefix fp (pappend s nw)) $$ []
  · rw [show cprefix fp (pappend s nw) = (fp ++ s.log ++ nw).take (uint.Z s.commit).toNat by
        simp only [cprefix, pappend, List.append_assoc]]
    rw [cprefix_app fp s nw (by
      have := Hfp.1
      unfold plogLastIndexZ at Hcl
      rw [List.length_append]; push_cast; omega)]
    iexact Hcmt
  icases bootIn_nonfol γ id s _ (by rw [Hrole]; decide) $$ Hboot with %Hboot0
  ihave #Hboot' : bootIn (GF := GF) γ id (pappend s nw) (fp ++ (pappend s nw).log) $$ []
  · unfold bootIn; ileft; ipureintro
    rw [show (pappend s nw).log = s.log ++ nw from rfl, ← List.append_assoc]
    exact ⟨Hboot0.1.trans (List.prefix_append _ _), Hboot0.2⟩
  ihave Hlg : ownLogGhost γ id (pappend s nw) kl (virt V πc) $$ [Hterms Htlog' Hwins]
  · unfold ownLogGhost
    iexists γm, terms, fp, γw, wins
    iframe % # ∗
  -- the self-acknowledgement
  ihave #Hl' : isLeader γ id (pappend s nw).term $$ []
  · rw [show (pappend s nw).term = s.term from rfl]; iexact Hl
  icases ownLogGhost_lead_full γ id (pappend s nw) kl _ Hrole $$ Hl' Hlg with
    ⟨⟨%fp', #Hp', #Hpf', -⟩, Hlg⟩
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  have HLs' : plogLastIndexZ (pappend s nw).base (pappend s nw).log = L + (ents.length : Int) := by
    show plogLastIndexZ s.base (s.log ++ nw) = _
    unfold plogLastIndexZ at HL ⊢
    rw [List.length_append, Hlen]; push_cast; omega
  have Hpl : uint.Z (plastIndex (pappend s nw)) = L + (ents.length : Int) := by
    unfold plastIndex; rw [HLs', uint_Z_W64 _ (by omega) (by omega)]
  icases ownLogGhost_ack_at γ id (pappend s nw) kl (virt V πc) (plastIndex (pappend s nw)) s.term rfl
      (by show s.role ≠ .candidate; rw [Hrole]; decide)
      (fun _ => by rw [Hpl, HLs']; exact Int.le_refl _) $$ [] [] [] Hlg with
    ⟨Hlg, #Hj, #Hack⟩
  · rw [show s.term = (pappend s nw).term from rfl]
    iapply ackInF_intro γ id (pappend s nw).term (pappend s nw).base (pappend s nw).log fp' _
      (plogTermAt_in_range _ _ _ ⟨by show uint.Z s.base.index' ≤ _; rw [Hpl]; omega,
        by rw [Hpl, HLs']; exact Int.le_refl _⟩) $$ Hp' Hpf'
  · unfold ackOk
    iintro %_
    iapply ackAgree_intro γ (pappend s nw).base (pappend s nw).log (pappend s nw).term
      (plastIndex (pappend s nw)) id (pappend s nw).base (pappend s nw).log fp'
      (by show uint.Z (plastIndex (pappend s nw)) ≤ _; rw [Hpl, HLs']; exact Int.le_refl _)
      (plogTermAt_in_range _ _ _ ⟨by show uint.Z s.base.index' ≤ _; rw [Hpl]; omega,
        by rw [Hpl, HLs']; exact Int.le_refl _⟩) rfl $$ Hp' Hpf'
  · iintro %fp2 %Hf2 #Hfr2 -
    obtain ⟨Hf2, Hw2⟩ := Hf2
    icases lpfull_fp $$ Hpf' with ⟨#Hfr', %Hf'⟩
    ihave %Hfpeq := FullOk_unique γ (pappend s nw).base fp2 fp' Hf2 Hf'.1 $$ Hfr2 Hfr'
    subst Hfpeq
    icases leadFull_wf γ _ _ $$ HLf with ⟨%HwL, #HrL⟩
    iapply hist_of_agree γ (fp2 ++ (pappend s nw).log) (fp2 ++ (pappend s nw).log) _ _ _ HwL.1
      (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _,
        by rw [full_last_index _ _ _ Hf2, HLs', Hpl]; exact Int.le_refl _⟩) rfl $$ HrL
    unfold okL
    ileft
    iexists (pappend s nw).term
    isplitr
    · ipureintro
      refine ⟨Int.le_refl _, ?_⟩
      cases kl with
      | none => cases Hkls
      | some _ => show uint.Z s.term < uint.Z s.term + 1; omega
    · iexact HLf
  have Hsnoc := virt_snoc V πc (.ack s.term (plastIndex (pappend s nw)))
  have Hfresh' : PromsFresh V (πc ++ [.ack s.term (plastIndex (pappend s nw))]) :=
    PromsFresh_snoc V πc _ Hfresh trivial
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.ack s.term (plastIndex (pappend s nw))]) kl Hsname
    Hidnz Hmode Hfresh' $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · iapply promsJust_snoc $$ Hpend Hj
  · ipureintro; rw [Hsnoc]; exact Hhist
  · rw [psendMsgs_outbox, show (pappend s nw).outbox = s.outbox from rfl]
    iapply outbox_snoc $$ [] []
    · iapply outbox_add_eq γ id s _ V πc (.ack s.term (plastIndex (pappend s nw))) _ (by rfl) trivial
        (by role_tac) (by role_tac) $$ Hout
    iapply outMsgOk_self γ id _ _ _ _ rfl (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    rw [Hsnoc]
    imodintro
    iintro #Hf
    unfold pselfAck
    rw [show (pappend s nw).term = s.term from rfl]
    iapply isMessage_appResp $$ [] []
    · iapply Hack $$ Hf
    -- the leader's own log after the append (stage R8a)
    unfold ackIn; iright
    iexists id, (pappend s nw).base, (pappend s nw).log
    iframe Hp'
    ipureintro; rw [Hpl, HLs']; exact Int.le_refl _
  · iapply tally_eq γ id s _ (by rfl) (by rfl) $$ Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · rw [Hsnoc]
    iapply ownLogGhost_mono γ id (pappend s nw) _ kl _ (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · icases lpfull_fp $$ Hpf' with ⟨-, %Hfp'⟩
    have Hes : ∀ e ∈ nw, e.Term' = (pappend s nw).term ∧
        plogTermAt base0 (fp' ++ (pappend s nw).log) e.Index' = some e.Term' := by
      intro e he
      obtain ⟨k, Hk⟩ := List.getElem?_of_mem he
      exact ⟨(Hnwk k e Hk).2, plogTermAt_full_mem s.base fp' (s.log ++ nw) e Hfp'.1 Hwl'
        (List.mem_append_right _ he)⟩
    iapply durWit_append_self γ id s _ nw (fp' ++ (pappend s nw).log) (pappend s nw).term ?_ ?_ ?_ ?_
      Hes $$ Hdw HLf
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `Step.snapStale`: back to follower of `m.src`, acknowledging the commit index --
`Step.appStale`'s update. -/
theorem ownRaftGhost_step_snap_stale (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .snap →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    ⊢ notCrashed -∗ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id
        (psendMsgs (padoptLeader s m.src)
           [Msg.mk .appResp id m.src s.term false s.commit
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole
  exact ownRaftGhost_step_stale γ id s m (Or.inr Hty) Hfid Hterm Hrole

variable [CrashGS GF] in
/-- `Step.snapFastfwd`: the new commit index is the snapshot's, which the message carries
the commit fact for and the log reaches (it has the snapshot's last entry, which the
leader's log has too). -/
theorem ownRaftGhost_step_snap_fastfwd (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .snap →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    uint.Z s.commit < uint.Z m.index →
    PlogMatches s.base s.log
      (entryID.mk m.logterm m.index) →
    ⊢ notCrashed -∗ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id
        (psendMsgs
           { padoptLeader s m.src with commit := m.index }
           [Msg.mk .appResp id m.src s.term false m.index
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole Hlt Hmt
  iintro Hnc #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases isMessage_snap_inv γ m Hty $$ Hm with
    ⟨#Hl, -, ⟨%bL, %l', %fpL, #Hp', %Hidx', #Hpf', #Hmc, #Hmcm⟩, %Hfnz⟩
  rw [Hterm]
  iunfold isLeader at Hl
  icases Hl with ⟨%q, #Hwin⟩
  imod vote_excl _ γ id s γs V πc m.src q Hsname slotN_sub_reg crashNs_sub_reg Hhist $$ Hnc Hslot Hvirt Hwin
    with ⟨Hnc, Hvirt, %Hex⟩
  ihave Hlg := ownLogGhost_learn γ id s kl (virt V πc) m.src q Hrole $$ Hwin %Hex Hlg
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  icases leadFull_wf γ s.term (fpL ++ l') $$ HLf with ⟨%HwLf, #HrLf⟩
  icases lpfull_fp $$ Hpf' with ⟨-, %HfL⟩
  have HbL := (plogTermAt_some_range _ _ _ _ Hidx').1
  have Hmt' : plogTermAt s.base s.log m.index = some m.logterm := Hmt
  have Hb := (plogTermAt_some_range _ _ _ _ Hmt').1
  have Hle := (plogTermAt_some_range _ _ _ _ Hmt').2
  have HFeq : ∀ fp, FullOk s.base fp →
      plogTermAt base0 (fp ++ s.log) m.index = plogTermAt base0 (fpL ++ l') m.index := by
    intro fp Hf
    rw [full_term_at s.base fp s.log m.index Hf Hb, full_term_at bL fpL l' m.index HfL.1 HbL,
      Hidx']
    exact Hmt'
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  ihave Hlg := ownLogGhost_mono' γ id s { padoptLeader s m.src with commit := m.index }
      (some m.src) (some m.src) (virt V πc) rfl rfl (by intro h; cases h)
      (by intro _ h; exact absurd h Hrole) (by intro h; cases h) (Int.le_refl _)
      (by show uint.Z s.commit ≤ uint.Z m.index; omega)
      (Or.inl ⟨rfl, rfl, fun h => h, fun h => by cases h⟩) (Or.inr Hle)
      $$ Hlg [] [] []
  · imodintro; iintro %fp -
    iapply matchedOk_nonleader γ id _ fp (by intro h; cases h)
  · iintro %fp % ⟨Hf, Hw⟩ #Hfr -
    simp only [padoptLeader]
    ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
    iapply commitIn_move γ (fpL ++ l') (fp ++ s.log) m.index s.term s.term (Int.le_refl _)
      HwLf.1 (full_wf _ _ _ Hf Hw)
      (by rw [← HFeq fp Hf, full_term_at s.base fp s.log m.index Hf Hb, Hmt']; rfl)
      (HFeq fp Hf) $$ HrLf HrF Hmc
  · iintro %fp % ⟨Hf, Hw⟩ #Hfr -
    simp only [cprefix, padoptLeader]
    ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
    ihave %Htk := full_take_eq γ (fp ++ s.log) (fpL ++ l') m.index (full_wf _ _ _ Hf Hw) HwLf.1
      (by rw [full_term_at s.base fp s.log m.index Hf Hb, Hmt']; rfl) (HFeq fp Hf) $$ HrF HrLf
    rw [Htk]; iexact Hmcm
  icases ownLogGhost_ack_at γ id { padoptLeader s m.src with commit := m.index } (some m.src) (virt V πc) m.index s.term rfl
    (by simp [padoptLeader]) (by intro h; simp [padoptLeader] at h)
    $$ [] [] [] Hlg with ⟨Hlg, #Hj, #Hack⟩
  · iapply ackInF_intro γ m.src s.term bL l' fpL m.index (by rw [Hidx']; rfl) $$ Hp' Hpf'
  · unfold ackOk
    iintro %H
    exfalso; exact absurd H.2 (Int.lt_irrefl _)
  · iintro %fp % ⟨Hf, Hw⟩ #Hfr #Hc
    simp only [padoptLeader] at Hf Hw ⊢
    iapply hist_of_commit γ _ _ _ _ (full_wf _ _ _ Hf Hw)
      (by show uint.Z s.term < uint.Z s.term + 1; omega) $$ [] Hc
    iapply logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
  have Hsnoc := virt_snoc V πc (.ack s.term m.index)
  have Hfresh' : PromsFresh V (πc ++ [.ack s.term m.index]) :=
    PromsFresh_snoc V πc _ Hfresh trivial
  imodintro
  iframe Hnc
  iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.ack s.term m.index]) (some m.src) Hsname Hidnz
    Hmode Hfresh' $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · iapply promsJust_snoc $$ Hpend Hj
  · ipureintro; rw [Hsnoc]; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ [] []
    · iapply outbox_add_eq γ id s _ V πc (.ack s.term m.index) _ (by rfl) trivial
        (by role_tac) (by role_tac) $$ Hout
    iapply (outMsgOk_pend γ id (psendMsgs _ _) _ _ _ (fun _ => OutPend_follower _ _ _ rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))
    rw [Hsnoc]
    imodintro
    iintro #Hf
    iapply isMessage_appResp $$ [] []
    · iapply Hack $$ Hf
    -- the snapshot's index is in the leader's log (stage R8a)
    unfold ackIn; iright
    iexists m.src, bL, l'
    iframe Hp'
    ipureintro; exact (plogTermAt_some_range _ _ _ _ Hidx').2
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · rw [Hsnoc]
    iapply ownLogGhost_mono γ id { padoptLeader s m.src with commit := m.index } _ (some m.src) _
      (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- A snapshot message shows its prefix (2026-10-14, reconfiguration stage B8): some prefix of
the full log, recorded (`logRecs`), ends at the snapshot's entry id -- the sender's committed
prefix up to it (its leader prefix, `isMessage_snap_inv`, taken to the index), committed
(2026-10-28, stage U3). This is the prefix a receiver's restore takes (`StepR.snapRestore`'s `fp'`, which records make unique). -/
theorem isMessage_snap_prefix (γ : RaftNames) (m : Msg) (Hty : m.ty = .snap) :
    ⊢ isMessage (GF := GF) γ m -∗
      ∃ fp, ⌜FullOk (entryID.mk m.logterm m.index) fp⌝ ∗ logRecs γ base0 fp ∗ isCommitted γ fp := by
  iintro #Hm
  icases isMessage_snap_inv γ m Hty $$ Hm with
    ⟨-, -, ⟨%bL, %l', %fpL, #Hp', %Hidx', #Hpf', -, #Hcm⟩, -⟩
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  icases leadFull_wf γ m.term (fpL ++ l') $$ HLf with ⟨%HwLf, #HrLf⟩
  icases lpfull_fp $$ Hpf' with ⟨-, %HfL⟩
  have HbL := (plogTermAt_some_range _ _ _ _ Hidx').1
  have HLidx : plogTermAt base0 (fpL ++ l') m.index = some m.logterm := by
    rw [full_term_at bL fpL l' m.index HfL.1 HbL]; exact Hidx'
  iexists (fpL ++ l').take (uint.Z m.index).toNat
  isplitr
  · ipureintro; exact FullOk_take _ _ _ HwLf.1 HLidx
  iframe Hcm
  iapply logRecs_take $$ HrLf

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- `Step.snapRestore`: the log is replaced by the snapshot -- no entries after the new
base, so no records to keep; the compacted prefix is the leader's full log up to the
snapshot -- and the commit index becomes the snapshot's, which the message carries the
commit fact for. No justified acknowledgement of this term is above the snapshot: the
log would then agree with the leader at the snapshot's index (`ackAgree_term`), where
the leader has the snapshot's last entry -- but the rule's premise is that the log does
not have it. Histories move to the leader's log (`hist_replace`), which disagrees with
the old log at the snapshot's index. -/
theorem ownRaftGhost_step_snap_restore (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .snap →
    m.dst = id →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    uint.Z s.commit < uint.Z m.index →
    ¬ PlogMatches s.base s.log
        (entryID.mk m.logterm m.index) →
    ⊢ notCrashed -∗ isMessage (GF := GF) γ m -∗ msgF3 γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id
        (psendMsgs
           { padoptLeader s m.src with
               base := entryID.mk m.logterm m.index,
               log := [],
               commit := m.index }
           [Msg.mk .appResp id m.src s.term false m.index
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hdst Hfid Hterm Hrole Hlt Hnm
  iintro Hnc #Hm #Hf3 Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases isMessage_snap_inv γ m Hty $$ Hm with
    ⟨#Hl, #Hmeta, ⟨%bL, %l', %fpL, #Hp', %Hidx', #Hpf', #Hmc, #Hmcm⟩, %Hfnz⟩
  rw [Hterm]
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  icases leadFull_wf γ s.term (fpL ++ l') $$ HLf with ⟨%HwLf, #HrLf⟩
  icases lpfull_fp $$ Hpf' with ⟨-, %HfL⟩
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  obtain ⟨Hwf, Hbc, Hcl⟩ := Hok
  have HbL := (plogTermAt_some_range _ _ _ _ Hidx').1
  have HLidx : plogTermAt base0 (fpL ++ l') m.index = some m.logterm := by
    rw [full_term_at bL fpL l' m.index HfL.1 HbL]; exact Hidx'
  have Hfp' : FullOk (entryID.mk m.logterm m.index) ((fpL ++ l').take (uint.Z m.index).toNat) :=
    FullOk_take _ _ _ HwLf.1 HLidx
  have Hfp'j : ∀ j : w64, uint.Z j ≤ uint.Z m.index →
      plogTermAt base0 ((fpL ++ l').take (uint.Z m.index).toNat ++ []) j =
        plogTermAt base0 (fpL ++ l') j := by
    intro j Hj
    rw [List.append_nil]
    exact plogTermAt_take_full _ _ _ (by omega)
  have Hfp'last : plogLastIndexZ base0 ((fpL ++ l').take (uint.Z m.index).toNat ++ []) =
      uint.Z m.index := by
    unfold plogLastIndexZ; rw [List.append_nil, base0_index, Hfp'.1]; simp
  -- learn the leader
  ihave #Hl0 := Hl
  iunfold isLeader at Hl
  icases Hl with ⟨%q, #Hwin⟩
  imod vote_excl _ γ id s γs V πc m.src q Hsname slotN_sub_reg crashNs_sub_reg Hhist $$ Hnc Hslot Hvirt Hwin
    with ⟨Hnc, Hvirt, %Hex⟩
  ihave Hlg := ownLogGhost_learn γ id s kl (virt V πc) m.src q Hrole $$ Hwin %Hex Hlg
  have Hbase_le : uint.Z s.base.index' ≤ uint.Z m.index := by omega
  ihave Hlg := ownLogGhost_upd γ id s
      { padoptLeader s m.src with
          base := entryID.mk m.logterm m.index, log := [], commit := m.index }
      (some m.src) (some m.src) (virt V πc)
      (by intro h; cases h) (by intro _ h; exact absurd h Hrole) (by intro h; cases h)
      (Int.le_refl _) (by show uint.Z s.commit ≤ uint.Z m.index; omega)
      (Or.inl ⟨rfl, rfl, fun h => h, fun h => by cases h⟩)
      ⟨fun k e Hk => by simp at Hk, Int.le_refl _,
        by show uint.Z m.index ≤ uint.Z m.index + (([] : List EntryM).length : Int); simp⟩
      $$ Hlg [] [] [] [Hmeta] []
  · imodintro
    iintro - %i %Hi #Ha
    ihave %Hj := ackAgree_term γ s.base s.log s.term i m.src bL l' m.index Hwf Hbase_le HbL
      (by show uint.Z m.index ≤ uint.Z i; exact Int.le_of_lt Hi) (by rw [Hidx']; rfl) $$ Hrecs Ha Hp'
    exfalso
    exact Hnm (Hj.trans Hidx')
  · unfold logRecs
    iapply BigSepL.bigSepL_nil.2; iempintro
  · imodintro; iintro %fp -
    iapply matchedOk_nonleader γ id _ fp (by intro h; cases h)
  · unfold baseOk; iright; iexact Hmeta
  · iintro %fp %Hf3 #Hfr #Hc -
    obtain ⟨Hf, Hw, Htle⟩ := Hf3
    -- (2026-11-26, #33 parity B1) the snapshot is past the bootstrap log: below its end the log
    -- has the leader's entry (both boot entries, `logRecs_boot_termAt`), which the rule excludes
    ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
    icases logRecs_boot_termAt γ (fp ++ s.log) (full_wf _ _ _ Hf Hw) $$ HrF with %HbtF
    icases logRecs_boot_termAt γ (fpL ++ l') HwLf.1 $$ HrLf with %HbtL
    have Hblen : γ.reBoot <+: fp ++ s.log →
        γ.reBoot.length ≤ ((fpL ++ l').take (uint.Z m.index).toNat ++ []).length := by
      intro Hbp
      have HbF := Hbp.length_le
      have HlenT : (((fpL ++ l').take (uint.Z m.index).toNat ++ []).length : Int) = uint.Z m.index := by
        have := Hfp'last; unfold plogLastIndexZ at this; rw [base0_index] at this; omega
      have HmL := (plogTermAt_some_range _ _ _ _ HLidx).2
      unfold plogLastIndexZ at HmL; rw [base0_index] at HmL
      apply Nat.le_of_not_lt
      intro Hlt'
      apply Hnm
      show plogTermAt s.base s.log m.index = some m.logterm
      rw [← full_term_at s.base fp s.log m.index Hf Hbase_le,
        ← HbtF m.index (by omega) (by omega), HbtL m.index (by omega) (by omega)]
      exact HLidx
    iexists (fpL ++ l').take (uint.Z m.index).toNat
    isplitr
    · ipureintro
      refine ⟨⟨Hfp', fun k e Hk => by simp at Hk, ?_⟩, fun Hr => absurd rfl Hr, Hblen⟩
      intro j x Hx
      refine ⟨?_, fun h => by cases h⟩
      have Hjr := (plogTermAt_some_range _ _ _ _ Hx).2
      rw [Hfp'last] at Hjr
      have Hx' : plogTermAt base0 ((fpL ++ l').take (uint.Z m.index).toNat ++ []) j = some x := Hx
      rw [Hfp'j j Hjr] at Hx'
      exact HwLf.2 j x Hx'
    isplitr
    · iapply logRecs_take $$ HrLf
    isplitr
    · simp only [padoptLeader]
      iapply commitIn_agree γ (fpL ++ l') _ m.index s.term s.term (Int.le_refl _)
        (Hfp'j m.index (Int.le_refl _)) (by simp [List.take_take]) $$ Hmc
    isplitr
    · simp only [cprefix, List.append_nil, List.take_take, Nat.min_self]
      iexact Hmcm
    isplitr
    rotate_left
    · iright; iexists m.src
      isplitl; · first | iexact Hl0 | (rw [← Hterm]; iexact Hl0)
      ipureintro; exact Hfid
    · imodintro
      iintro %t %i %Ht #Hh
      simp only [bnd, padoptLeader]
      iapply hist_replace γ (fp ++ s.log) ((fpL ++ l').take (uint.Z m.index).toNat ++ []) (fpL ++ l')
        t i s.term (uint.Z s.term + 1) (uint.Z s.term + 1) 1 m.index m.index
        (Int.le_refl _) Ht (by show uint.Z s.term < uint.Z s.term + 1; omega)
        (by have := uint_Z_nonneg s.commit; omega)
        ⟨by have := uint_Z_nonneg s.commit; omega, Int.le_refl _⟩
        ?_ ?_ ?_ ?_ $$ HLf Hh
      · intro j Hj
        have Hj0 : uint.Z j = 0 := by have := uint_Z_nonneg j; omega
        simp only [plogTermAt, base0_index, Hj0, Int.lt_irrefl, ↓reduceIte]
      · intro j Hj
        refine ⟨Hfp'j j Hj.2, ?_⟩
        exact full_term_at_some (fpL ++ l') j m.index (by rw [HLidx]; rfl) Hj.2
      · rw [HLidx, full_term_at s.base fp s.log m.index Hf Hbase_le]
        exact fun h => Hnm h
      · intro j Hj
        exact (plogTermAt_none_range _ _ _).mpr (Or.inr (by rw [Hfp'last]; exact Hj))
  icases ownLogGhost_ack_at γ id
      { padoptLeader s m.src with
          base := entryID.mk m.logterm m.index, log := [], commit := m.index }
      (some m.src) (virt V πc) m.index s.term rfl (by simp [padoptLeader]) (by intro h; simp [padoptLeader] at h)
      $$ [] [] [] Hlg with ⟨Hlg, #Hj, #Hack⟩
  · iapply ackInF_intro γ m.src s.term bL l' fpL m.index (by rw [Hidx']; rfl) $$ Hp' Hpf'
  · unfold ackOk
    iintro %H
    exfalso; exact absurd H.2 (Int.lt_irrefl _)
  · iintro %fp %Hf2 #Hfr #Hc
    obtain ⟨Hf, Hw⟩ := Hf2
    iapply hist_of_commit γ _ _ _ _ (full_wf _ _ _ Hf Hw)
      (by show uint.Z s.term < uint.Z s.term + 1; omega) $$ [] Hc
    iapply logRecs_full γ _ fp [] Hf $$ Hfr []
    unfold logRecs
    iapply BigSepL.bigSepL_nil.2; iempintro
  have Hsnoc := virt_snoc V πc (.ack s.term m.index)
  have Hfresh' : PromsFresh V (πc ++ [.ack s.term m.index]) :=
    PromsFresh_snoc V πc _ Hfresh trivial
  imodintro
  iframe Hnc
  iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.ack s.term m.index]) (some m.src) Hsname Hidnz
    Hmode Hfresh' $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · iapply promsJust_snoc $$ Hpend Hj
  · ipureintro; rw [Hsnoc]; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ [] []
    · iapply outbox_add_eq γ id s _ V πc (.ack s.term m.index) _ (by rfl) trivial
        (by role_tac) (by role_tac) $$ Hout
    iapply (outMsgOk_pend γ id (psendMsgs _ _) _ _ _ (fun _ => OutPend_follower _ _ _ rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))
    rw [Hsnoc]
    imodintro
    iintro #Hf
    iapply isMessage_appResp $$ [] []
    · iapply Hack $$ Hf
    -- the snapshot's index is in the leader's log (stage R8a)
    unfold ackIn; iright
    iexists m.src, bL, l'
    iframe Hp'
    ipureintro; exact (plogTermAt_some_range _ _ _ _ Hidx').2
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · rw [Hsnoc]
    iapply ownLogGhost_mono γ id
        { padoptLeader s m.src with
            base := entryID.mk m.logterm m.index, log := [], commit := m.index } _ (some m.src) _
      (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_restore γ id s _ m Hty Hdst Hterm ?_ ?_ ?_ $$ Hdw Hm Hf3
    all_goals rfl

/-! ### The refinement obligation -/

/-! ### Read-index rules (2026-10-13) -/

variable [CrashGS GF] in
/-- `Step.drain` with the drained messages' read credits handed out (2026-10-13): what
`Ready` gives the transport with each `MsgReadIndex`. -/
theorem ownRaftGhost_drain (γ : RaftNames) (id : w64) (s : PState) (o' out : List Msg)
    (Hp : (o' ++ out).Perm s.outbox) :
    ⊢ ownRaftGhost (GF := GF) γ id s md ==∗
      ownRaftGhost γ id { s with outbox := o' } md ∗ rdCred γ (rdCount s.outbox - rdCount o') ∗
        msgsTks γ out := by
  have Hsub : o'.Subperm s.outbox := (List.sublist_append_left o' out).subperm.trans Hp.subperm
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases rdOwn_drain γ id s o' out Hp $$ Hrd with ⟨Hrd, Hcr, Htk⟩
  imodintro
  iframe Hcr Htk
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · iapply BigSepL.bigSepL_forall_elim
    iintro %k %x %Hk
    obtain ⟨j, Hj⟩ := List.mem_iff_getElem?.mp (Hsub.subset (List.mem_of_getElem? Hk))
    iapply outMsgOk_mono γ id s _ πc πc _ _ _ (DurLe_refl _)
      (OutPend_step id s _ πc (by role_tac) (by role_tac))
    iapply BigSepL.bigSepL_lookup (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc (virt V πc) m) Hj
      $$ Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono γ id s _ kl _ (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- A step that changes only the outbox (growing by `ms`) and the read state: the read
ghost state is updated by `Hupd`, which may consult the log ghost state. -/
theorem ownRaftGhost_rd (γ : RaftNames) (id : w64) (s s' : PState) (ms : List Msg)
    (Hs' : s' = { s with outbox := s.outbox ++ ms, rd := s'.rd }) :
    ⊢ ([∗list] m ∈ ms, isMessage (GF := GF) γ m) -∗ ownRaftGhost γ id s md -∗
      (∀ kl (γs : SlotNames) (V : DurMaps) (πc : List Prom), ⌜γ.reSlot !! id = some γs⌝ -∗
        slotInv γ id -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
        ownLogGhost γ id s kl (virt V πc) -∗ rdOwn γ id s ={⊤ \ ↑(raftRegN γ)}=∗
        cview γ id CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ id s kl (virt V πc) ∗ rdOwn γ id s') ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id s' md := by
  generalize Hr : s'.rd = rd' at Hs'
  subst Hs'
  iintro #Hms Hown Hupd
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imod Hupd $$ %kl %γs %V %πc %Hsname Hslot Hvirt Hlg Hrd with ⟨Hvirt, Hlg, Hrd⟩
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [show ({ s with outbox := s.outbox ++ ms, rd := rd' } : PState).outbox = s.outbox ++ ms
      from rfl]
    iapply outbox_app $$ [] [Hms]
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outbox_intro $$ Hms
  · iapply tally_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with outbox := s.outbox ++ ms, rd := rd' } kl _ rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- (2026-11-21) With the generation running (`notCrashed`, for an update that reads
the slot against the view of the virtual maps).  A step that changes only the outbox (growing by `ms`) and the read state: the read
ghost state is updated by `Hupd`, which may consult the log ghost state. -/
theorem ownRaftGhost_rdN (γ : RaftNames) (id : w64) (s s' : PState) (ms : List Msg)
    (Hs' : s' = { s with outbox := s.outbox ++ ms, rd := s'.rd }) :
    ⊢ notCrashed -∗ ([∗list] m ∈ ms, isMessage (GF := GF) γ m) -∗ ownRaftGhost γ id s md -∗
      (∀ kl (γs : SlotNames) (V : DurMaps) (πc : List Prom), ⌜γ.reSlot !! id = some γs⌝ -∗
        notCrashed -∗ slotInv γ id -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
        ownLogGhost γ id s kl (virt V πc) -∗ rdOwn γ id s ={⊤ \ ↑(raftRegN γ)}=∗
        notCrashed ∗ cview γ id CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ id s kl (virt V πc) ∗ rdOwn γ id s') ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id s' md := by
  generalize Hr : s'.rd = rd' at Hs'
  subst Hs'
  iintro Hnc #Hms Hown Hupd
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imod Hupd $$ %kl %γs %V %πc %Hsname Hnc Hslot Hvirt Hlg Hrd with ⟨Hnc, Hvirt, Hlg, Hrd⟩
  imodintro
  iframe Hnc
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [show ({ s with outbox := s.outbox ++ ms, rd := rd' } : PState).outbox = s.outbox ++ ms
      from rfl]
    iapply outbox_app $$ [] [Hms]
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outbox_intro $$ Hms
  · iapply tally_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with outbox := s.outbox ++ ms, rd := rd' } kl _ rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem isMessage_readIndex_tr (γ : RaftNames) (m m' : Msg) :
    m.ty = .readIndex → m'.ty = .readIndex → m'.entries = m.entries →
    ⊢ isMessage (GF := GF) γ m -∗ isMessage γ m' := by
  intro H H' He
  unfold isMessage; rw [H, H', He]; iintro H; iexact H

variable [CrashGS GF] in
theorem ownRaftGhost_step_read_fwd (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .readIndex → s.role ≠ .leader → s.lead ≠ W64 0 →
    ⊢ isMessage (GF := GF) γ m -∗ rdCred γ 1 -∗ ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id (psendMsgs s [{ m with
        src := if m.src = W64 0 then id else m.src
        dst := s.lead
        term := W64 0 }]) md := by
  intro Hty Hrole Hlead
  iintro #Hm Hcr Hown
  iapply ownRaftGhost_rd γ id s _ [{ m with
        src := if m.src = W64 0 then id else m.src
        dst := s.lead
        term := W64 0 }] rfl $$ [] Hown
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => isMessage (GF := GF) γ m)).2
    iapply isMessage_readIndex_tr γ m _ Hty (by exact Hty) (by rfl)
    iexact Hm
  iintro %kl %γs %V %πc %Hsn #Hslot Hvirt Hlg Hrd
  iframe Hvirt Hlg
  imodintro
  iapply rdOwn_update γ id s _ [] [] _ (by rfl) (by rfl) (by rfl) (by simp) (by simp) (by rfl)
    (by simp [Hty]) $$ Hrd [] [] [Hcr]
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · rw [List.length_nil, rdCount_singleton, ite_eq_left Hty]; iexact Hcr

variable [CrashGS GF] in
theorem ownRaftGhost_step_read_pend (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (pm : MessageM) :
    m.ty = .readIndex → s.role = .leader →
    ⊢ isMessage (GF := GF) γ m -∗ rdCred γ 1 -∗ ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id ({ s with rd := { s.rd with pend := s.rd.pend ++ [(pm, m.entries)] } }) md := by
  intro Hty Hrole
  iintro #Hm Hcr Hown
  iapply ownRaftGhost_rd γ id s _ [] (by cases s; simp) $$ [] Hown
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  iintro %kl %γs %V %πc %Hsn #Hslot Hvirt Hlg Hrd
  iframe Hvirt Hlg
  imodintro
  iapply rdOwn_update γ id s _ [] [(pm, m.entries)] [] (by rfl) (by rfl) (by rfl) (by simp)
    (by rfl) (by simp) (by simp) $$ Hrd [] [] [Hcr]
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ (p : MessageM × List EntryM) =>
      iprop(∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc))).2
    iunfold isMessage at Hm
    rw [Hty]
    iexact Hm
  · rw [show [(pm, m.entries)].length + rdCount ([] : List Msg) = 1 from rfl]
    iexact Hcr

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- A request arriving at the leader, read at its commit index (its record `((c, commit),
d)`, `rqRecOk`): appended to the term's registry with its credit (which bounds the new
position), queued, and acknowledged by the leader itself, which is in no doom quorum of
its own term (`ownLogGhost_not_doomed_list`).
(2026-11-01, stage II(a): with the node's slot, through which the leader's own acknowledgements
are read.) -/
theorem rdOwn_arrive (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64)
    (γs : SlotNames) (V : DurMaps) (πc : List Prom) (q : ReadReq)
    (e : EntryM) (c : List w8) (d : Option (w64 × GSet w64)) :
    γ.reSlot !! id = some γs →
    s.role = .leader → q.index = s.commit → q.ents = [e] →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ id -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
      ownLogGhost γ id s kl (virt V πc) -∗ rdOwn γ id s -∗ ⌜e.Data' = c⌝ -∗
      rqRecOk γ s.term ((c, s.commit), d) -∗ rdCred γ 1 ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ cview γ id CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ id s kl (virt V πc) ∗
      rdOwn γ id { s with rd := { s.rd with ro := readonlyArrive s.rd.ro id q } } := by
  intro Hsn Hr Hqi Hqe
  iintro Hnc #Hslot Hvirt Hlg Hrd #Hpd #Hrec Hc1
  unfold rdOwn
  icases Hrd with ⟨%γl, %rqm, %Hγl, Ha, #Hf, %Hok, Hl, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩
  unfold rdLead
  rw [Hr]
  icases Hl with ⟨%γq, %recs, %Hq, Hauth, #Hrs, %Hlen, #Hpq, %Hacks, Hcrs⟩
  ihave Hcrs : rdCred (GF := GF) γ (recs.length + 1) $$ [Hcrs Hc1]
  · iapply (rdCred_split γ recs.length 1).2
    iframe Hcrs Hc1
  imod rdCred_bound γ (recs.length + 1) _ rdCredN_sub $$ Hinv Hcrs with ⟨Hcrs, %Hbnd⟩
  ihave #Hrs' : ([∗list] r ∈ recs ++ [((c, s.commit), d)], rqRecOk (GF := GF) γ s.term r) $$ []
  · iapply (BigSepL.bigSepL_append (Φ := fun _ r => rqRecOk (GF := GF) γ s.term r)).2
    iframe Hrs
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ r => rqRecOk (GF := GF) γ s.term r)).2
    iexact Hrec
  imod ownLogGhost_not_doomed_list _ γ id s kl γs V πc (recs ++ [((c, s.commit), d)]) Hsn slotN_sub_reg crashNs_sub_reg $$ Hnc Hslot Hvirt Hlg Hrs'
      with ⟨Hnc, Hvirt, Hlg, %Hnd⟩
  imod monoListAuthOwn_update_app [((c, s.commit), d)] $$ Hauth with ⟨Hauth, -⟩
  imodintro
  iframe Hnc Hvirt Hlg
  iexists γl, rqm
  isplitr; · ipureintro; exact Hγl
  isplitl [Ha]; · iexact Ha
  isplitr; · iexact Hf
  isplitr
  · ipureintro
    intro t Ht
    rcases Hok t Ht with h | ⟨h1, -⟩
    · left; exact h
    · right; exact ⟨h1, by simp⟩
  isplitl [Hauth Hcrs]
  · simp only [readonlyArrive_eq]
    iexists γq, recs ++ [((c, s.commit), d)]
    isplitr; · ipureintro; exact Hq
    isplitl [Hauth]; · iexact Hauth
    isplitr; · iexact Hrs'
    isplitr
    · ipureintro; simp only [List.length_append, List.length_singleton]; omega
    isplitr
    · iapply (BigSepL.bigSepL_append (Φ := fun k (q' : ReadReq) => iprop(∃ r e',
        ⌜(recs ++ [((c, s.commit), d)])[uint.nat s.rd.ro.confirmed + k]? = some r ∧
          q'.index = r.1.2 ∧ q'.ents = [e']⌝ ∗ ⌜e'.Data' = r.1.1⌝))).2
      isplitr
      · iapply BigSepL.bigSepL_impl $$ Hpq
        imodintro
        iintro %k %x %Hk ⟨%r, %e', %Hx, #Hd⟩
        iexists r, e'
        iframe Hd
        ipureintro
        refine ⟨?_, Hx.2⟩
        have Hlt : uint.nat s.rd.ro.confirmed + k < recs.length := by
          have := (List.getElem?_eq_some_iff.mp Hk).1
          omega
        rw [List.getElem?_append_left Hlt]
        exact Hx.1
      · iapply (BigSepL.bigSepL_singleton (Φ := fun k (q' : ReadReq) => iprop(∃ r e',
          ⌜(recs ++ [((c, s.commit), d)])[uint.nat s.rd.ro.confirmed +
              (k + s.rd.ro.pending.length)]? = some r ∧
            q'.index = r.1.2 ∧ q'.ents = [e']⌝ ∗ ⌜e'.Data' = r.1.1⌝))).2
        iexists ((c, s.commit), d), e
        iframe Hpd
        ipureintro
        refine ⟨?_, Hqi, Hqe⟩
        rw [List.getElem?_append_right (by omega)]
        simp only [show uint.nat s.rd.ro.confirmed + (0 + s.rd.ro.pending.length) - recs.length = 0
          by omega]
        rfl
    isplitr
    · ipureintro
      intro v a Hva
      by_cases Hv : v = id
      · subst Hv
        rw [GMap.lookup_insert] at Hva
        cases Hva
        have Hold : uint.Z ((s.rd.ro.acks !! v).getD (W64 0)) ≤ (recs.length : Int) := by
          cases Hx : s.rd.ro.acks !! v with
          | none => simp
          | some a0 =>
            have := (Hacks v a0 Hx).1
            have := uint_nat_eq a0
            simp only [Option.getD_some]
            omega
        have Hpos : uint.Z (s.rd.ro.confirmed + W64 (s.rd.ro.pending ++ [q]).length) =
            (recs.length : Int) + 1 := by
          simp only [List.length_append, List.length_singleton]
          have := uint_nat_eq s.rd.ro.confirmed
          word
        refine ⟨?_, fun r hr => Hnd r (List.mem_of_mem_take hr)⟩
        generalize (s.rd.ro.acks !! v).getD (W64 0) = o at Hold ⊢
        generalize s.rd.ro.confirmed + W64 (s.rd.ro.pending ++ [q]).length = P at Hpos ⊢
        have hmax := w64Max_spec o P
        have h1 := uint_nat_eq (w64Max o P)
        have hlen : (recs ++ [((c, s.commit), d)]).length = recs.length + 1 := by simp
        rw [hlen]
        rw [Int.max_def] at hmax
        split at hmax <;> omega
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm Hv)] at Hva
        exact HbAckOk_app v _ recs _ (Hacks v a Hva)
    · rw [List.length_append, List.length_singleton]
      iexact Hcrs
  isplitr; · iexact Hst0
  isplitr; · iexact Hpd0
  isplitl [Hcr]; · iexact Hcr
  iframe Hinv
  iexact Htk

variable [CrashGS GF] in
/-- `ownRaftGhost_rd`, with a resource `R` taken out of the update. -/
theorem ownRaftGhost_rdR (γ : RaftNames) (id : w64) (s s' : PState) (ms : List Msg)
    (R : IProp GF) (Hs' : s' = { s with outbox := s.outbox ++ ms, rd := s'.rd }) :
    ⊢ ([∗list] m ∈ ms, isMessage (GF := GF) γ m) -∗ ownRaftGhost γ id s md -∗
      (∀ kl (γs : SlotNames) (V : DurMaps) (πc : List Prom), ⌜γ.reSlot !! id = some γs⌝ -∗
        slotInv γ id -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
        ownLogGhost γ id s kl (virt V πc) -∗ rdOwn γ id s ={⊤ \ ↑(raftRegN γ)}=∗
        cview γ id CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ id s kl (virt V πc) ∗ rdOwn γ id s' ∗ R) ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id s' md ∗ R := by
  generalize Hr : s'.rd = rd' at Hs'
  subst Hs'
  iintro #Hms Hown Hupd
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imod Hupd $$ %kl %γs %V %πc %Hsname Hslot Hvirt Hlg Hrd with ⟨Hvirt, Hlg, Hrd, HR⟩
  imodintro
  iframe HR
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [show ({ s with outbox := s.outbox ++ ms, rd := rd' } : PState).outbox = s.outbox ++ ms
      from rfl]
    iapply outbox_app $$ [] [Hms]
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outbox_intro $$ Hms
  · iapply tally_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with outbox := s.outbox ++ ms, rd := rd' } kl _ rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- (2026-11-21) With the generation running (`notCrashed`, for an update that reads
the slot against the view of the virtual maps).  `ownRaftGhost_rd`, with a resource `R` taken out of the update. -/
theorem ownRaftGhost_rdRN (γ : RaftNames) (id : w64) (s s' : PState) (ms : List Msg)
    (R : IProp GF) (Hs' : s' = { s with outbox := s.outbox ++ ms, rd := s'.rd }) :
    ⊢ notCrashed -∗ ([∗list] m ∈ ms, isMessage (GF := GF) γ m) -∗ ownRaftGhost γ id s md -∗
      (∀ kl (γs : SlotNames) (V : DurMaps) (πc : List Prom), ⌜γ.reSlot !! id = some γs⌝ -∗
        notCrashed -∗ slotInv γ id -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
        ownLogGhost γ id s kl (virt V πc) -∗ rdOwn γ id s ={⊤ \ ↑(raftRegN γ)}=∗
        notCrashed ∗ cview γ id CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ id s kl (virt V πc) ∗ rdOwn γ id s' ∗ R) ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id s' md ∗ R := by
  generalize Hr : s'.rd = rd' at Hs'
  subst Hs'
  iintro Hnc #Hms Hown Hupd
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imod Hupd $$ %kl %γs %V %πc %Hsname Hnc Hslot Hvirt Hlg Hrd with ⟨Hnc, Hvirt, Hlg, Hrd, HR⟩
  imodintro
  iframe Hnc
  iframe HR
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [show ({ s with outbox := s.outbox ++ ms, rd := rd' } : PState).outbox = s.outbox ++ ms
      from rfl]
    iapply outbox_app $$ [] [Hms]
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outbox_intro $$ Hms
  · iapply tally_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with outbox := s.outbox ++ ms, rd := rd' } kl _ rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- A request with its facts and credit arriving at the leader whose commit index is at an
entry of its term. -/
theorem ownRaftGhost_arrive (γ : RaftNames) (id : w64) (t : PState) (src : w64)
    (ents : List EntryM) (t' : PState) :
    t.role = .leader → plogTermAt t.base t.log t.commit = some t.term →
    t' = { t with rd := { t.rd with ro := readonlyArrive t.rd.ro id ⟨t.commit, src, ents⟩ } } →
    ⊢ notCrashed -∗ ownRaftGhost (GF := GF) γ id t md -∗
      (∃ e c Lc, ⌜ents = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) -∗ rdCred γ 1 ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id t' md := by
  intro Hr Hct Ht'
  subst Ht'
  iintro Hnc Hown ⟨%e, %c, %Lc, %He, #Hpd, #Hrq⟩ Hc1
  imod ownRaftGhost_read_arrive γ id t c Lc Hr Hct $$ Hown Hrq with ⟨Hown, %d, #Hrec⟩
  iapply ownRaftGhost_rdN γ id t _ [] (by cases t; simp) $$ Hnc [] Hown
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  iintro %kl %γs %V %πc %Hsn Hnc #Hslot Hvirt Hlg Hrd
  iapply rdOwn_arrive γ id t kl γs V πc ⟨t.commit, src, ents⟩ e c d Hsn Hr rfl He $$ Hnc Hslot Hvirt Hlg Hrd Hpd Hrec Hc1

variable [CrashGS GF] in
theorem ownRaftGhost_step_read_arrive (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .readIndex → s.role = .leader →
    plogTermAt s.base s.log s.commit = some s.term →
    ⊢ notCrashed -∗ isMessage (GF := GF) γ m -∗ rdCred γ 1 -∗ ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id ({ s with rd := { s.rd with
        ro := readonlyArrive s.rd.ro id ⟨s.commit, m.src, m.entries⟩ } }) md := by
  intro Hty Hrole Hct
  iintro Hnc #Hm Hcr Hown
  iunfold isMessage at Hm
  rw [Hty]
  iapply ownRaftGhost_arrive γ id s m.src m.entries _ Hrole Hct (by rfl) $$ Hnc Hown Hm Hcr

variable [CrashGS GF] in
theorem ownRaftGhost_step_read_release (γ : RaftNames) (id : w64) (s : PState) :
    s.role = .leader → plogTermAt s.base s.log s.commit = some s.term →
    ⊢ notCrashed -∗ ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id ({ s with rd := { s.rd with
        pend := []
        ro := readonlyRelease s.rd.ro id s.commit s.rd.pend } }) md := by
  intro Hrole Hct
  iintro Hnc Hown
  imod ownRaftGhost_rdR γ id s ({ s with rd := { s.rd with pend := [] } }) []
    (iprop(([∗list] p ∈ s.rd.pend, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗
      readReq γ c Lc) ∗ rdCred γ s.rd.pend.length)) (by cases s; simp) $$ [] Hown [] with
    ⟨Hown, Hps, Hcr⟩
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · iintro %kl %γs %V %πc %Hsn #Hslot Hvirt Hlg Hrd
    iframe Hvirt Hlg
    imodintro
    iapply rdOwn_takePend $$ Hrd
  -- the pending requests arrive one by one
  have key : ∀ (l : List (MessageM × List EntryM)) (r : ReadOnly),
      ⊢ notCrashed -∗ ownRaftGhost (GF := GF) γ id ({ s with rd := { s.rd with pend := [], ro := r } }) md -∗
        ([∗list] p ∈ l, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) -∗
        rdCred γ l.length ={⊤ \ ↑(raftRegN γ)}=∗
        notCrashed ∗ ownRaftGhost γ id ({ s with rd := { s.rd with
          pend := []
          ro := l.foldl (fun r p => readonlyArrive r id ⟨s.commit, p.1.From', p.2⟩) r } }) md := by
    intro l
    induction l with
    | nil =>
      intro r
      iintro Hnc Hown - -
      rw [List.foldl_nil]
      imodintro; iframe Hnc; iexact Hown
    | cons p l ih =>
      intro r
      iintro Hnc Hown Hps Hcr
      icases (BigSepL.bigSepL_cons).1 $$ Hps with ⟨Hp, Hps⟩
      rw [List.length_cons]
      icases (rdCred_split γ l.length 1).1 $$ Hcr with ⟨Hcr, Hc1⟩
      imod ownRaftGhost_arrive γ id ({ s with rd := { s.rd with pend := [], ro := r } })
        p.1.From' p.2 ({ s with rd := { s.rd with
          pend := []
          ro := readonlyArrive r id ⟨s.commit, p.1.From', p.2⟩ } })
        Hrole Hct (by rfl) $$ Hnc Hown Hp Hc1 with ⟨Hnc, Hown⟩
      rw [List.foldl_cons]
      iapply ih $$ Hnc Hown Hps Hcr
  unfold readonlyRelease
  iapply key s.rd.pend s.rd.ro $$ Hnc [Hown] Hps Hcr
  iexact Hown

theorem HbAckOk_prefix (v : w64) (k : Nat) (recs0 recs : List RqRec) :
    recs0 <+: recs → HbAckOk v k recs0 → HbAckOk v k recs := by
  intro ⟨more, h⟩ hk
  subst h
  exact HbAckOk_app v k recs0 more hk

variable [CrashGS GF] in
/-- Confirming every record of a list at once, given a confirmation of one from a resource `X`
that the confirmations keep (2026-10-14, stage B5: in the dynamic mode `X` holds the vote table,
which `lc_core` reads). -/
theorem confirm_all (γ : RaftNames) (T : w64) (Q : GSet w64) (X : IProp GF)
    (Hconf : ∀ (r : RqRec), (∀ v ∈ Q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq) →
      ⊢ X -∗ rqRecOk γ T r -∗ readOk γ r.1.1 r.1.2) :
    ∀ (rs : List RqRec), ⊢ X -∗ ([∗list] r ∈ rs, rqRecOk γ T r) -∗
      [∗list] r ∈ rs, ∀ (_ : ∀ v ∈ Q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq),
        readOk γ r.1.1 r.1.2
  | [] => by iintro _ _; iapply (BigSepL.bigSepL_nil).2; iempintro
  | r :: rs => by
    iintro HX Hl
    icases (BigSepL.bigSepL_cons).1 $$ Hl with ⟨#Hr, #Hrs⟩
    have H1 : ⊢ X -∗ rqRecOk γ T r -∗
        ∀ (_ : ∀ v ∈ Q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq), readOk γ r.1.1 r.1.2 := by
      iintro HX #Hr %Hc
      iapply Hconf r Hc $$ HX Hr
    ihave #Hok1 := H1 $$ HX Hr
    ihave #Hoks := confirm_all γ T Q X Hconf rs $$ HX Hrs
    iapply (BigSepL.bigSepL_cons).2
    iframe Hok1 Hoks

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- An acknowledgement of position `q` by `src` (a heartbeat response's, `HbAckOk` of a
prefix of the term's registry), then the requests up to a position `N` a quorum
acknowledged confirmed: each of their records is not doomed (`Hconf`: static,
`rqRecOk_confirm`; dynamic, `rqRecOk_confirm_dyn`, from the resource `X`, kept), so each
confirmed request has its answer's facts. -/
theorem rdOwn_ack (γ : RaftNames) (id : w64) (s : PState) (src q N : w64)
    (recs0 : List RqRec) (P : List EntryM) (c : CfgM) (X : IProp GF) {M : DecMap}
    (Hconf : ∀ (Q : GSet w64) (r : RqRec), JQuorum c Q →
      (∀ v ∈ Q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq) →
      ⊢ X -∗ rqRecOk γ s.term r -∗ readOk γ r.1.1 r.1.2) :
    s.role = .leader →
    -- (2026-10-14, reconfiguration stage B4) a joint quorum of a recorded configuration, the
    -- reader's (was `QuorumAcked γ.reCfg`)
    CfgAt γ M P c →
    JQuorumAcked c
      (fun v => ((readonlyRecvAck s.rd.ro src (u64Le q)).acks !! v).getD (W64 0)) N →
    HbAckOk src (uint.nat q) recs0 →
    ⊢ X -∗ rdOwn (GF := GF) γ id s -∗ rqLb γ id s.term recs0 -∗ X ∗
      rdOwn γ id { s with rd := { s.rd with
        ro := (readonlyAdvance (readonlyRecvAck s.rd.ro src (u64Le q)) N).1 } } ∗
      [∗list] q' ∈ (readonlyAdvance (readonlyRecvAck s.rd.ro src (u64Le q)) N).2, respFacts γ q' := by
  intro Hr HcP HQ Hq0
  rw [readonlyRecvAck_eq] at HQ ⊢
  unfold rdOwn
  iintro HX ⟨%γl, %rqm, %Hγl, Ha, #Hf, %Hok, Hl, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩ #Hlb
  unfold rdLead
  rw [Hr]
  icases Hl with ⟨%γq, %recs, %Hq, Hauth, #Hrs, %Hlen, #Hpq, %Hacks, Hcrs⟩
  unfold rqLb
  icases Hlb with ⟨%γl', %γq', %Hγl', #Hel, #Hlb⟩
  rw [Hγl] at Hγl'
  cases Hγl'
  -- the term's fragment, the node's own (2026-11-21: the authority is in the crash invariant)
  ihave ⟨#Hown, -⟩ := BigSepM.bigSepM_lookup (Φ := fun t γq => iprop(t ↪[γl]□ γq ∗ campKey γ id t)) Hq $$ Hf
  icases ghostMapElem_agree _ _ _ _ _ _ $$ Hown Hel with %Hqq
  subst Hqq
  icases mono_list_auth_lb_valid $$ Hauth Hlb with %Hpre
  -- the acknowledgements after `src`'s
  have Hacks' : ∀ v a,
      (<[src := w64Max ((s.rd.ro.acks !! src).getD (W64 0)) q]> s.rd.ro.acks) !! v = some a →
      HbAckOk v (uint.nat a) recs := by
    intro v a Hva
    by_cases Hv : v = src
    · subst Hv
      rw [GMap.lookup_insert] at Hva
      cases Hva
      apply HbAckOk_w64Max
      · cases Hx : s.rd.ro.acks !! v with
        | none => exact HbAckOk_zero v recs
        | some a0 => exact Hacks v a0 Hx
      · exact HbAckOk_prefix v _ recs0 recs Hpre.2 Hq0
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm Hv)] at Hva
      exact Hacks v a Hva
  rw [readonlyAdvance_acks]
  split
  · -- nothing confirmed
    rename_i Hle
    iframe HX
    isplitl
    · iexists γl, rqm
      isplitr; · ipureintro; exact Hγl
      isplitl [Ha]; · iexact Ha
      isplitr; · iexact Hf
      isplitr
      · ipureintro
        intro t Ht
        rcases Hok t Ht with h | ⟨h1, -⟩
        · left; exact h
        · right; exact ⟨h1, by simp⟩
      isplitl [Hauth Hcrs]
      · iexists γq, recs
        isplitr; · ipureintro; exact Hq
        isplitl [Hauth]; · iexact Hauth
        isplitr; · iexact Hrs
        isplitr; · ipureintro; exact Hlen
        isplitr; · iexact Hpq
        isplitr; · ipureintro; exact Hacks'
        iexact Hcrs
      isplitr; · iexact Hst0
      isplitr; · iexact Hpd0
      isplitl [Hcr]; · iexact Hcr
      iframe Hinv
      iexact Htk
    · iapply (BigSepL.bigSepL_nil).2; iempintro
  · rename_i Hgt
    obtain ⟨Q, HQq, HQv⟩ := HQ
    have Hpos : 0 < uint.Z N := by have := uint_Z_nonneg s.rd.ro.confirmed; omega
    have hc : uint.nat s.rd.ro.confirmed ≤ uint.nat N := uint_nat_le_of_Z_le (by omega)
    have HQN : ∀ v ∈ Q, HbAckOk v (uint.nat N) recs := by
      intro v hv
      have h := HQv v hv
      cases Hx : (<[src := w64Max ((s.rd.ro.acks !! src).getD (W64 0)) q]> s.rd.ro.acks) !! v with
      | none =>
        simp only [Hx, Option.getD_none] at h
        exfalso
        have h0 : uint.Z (W64 0 : w64) = 0 := by decide
        omega
      | some a =>
        simp only [Hx, Option.getD_some] at h
        exact HbAckOk_le v _ _ recs (uint_nat_le_of_Z_le h) (Hacks' v a Hx)
    obtain ⟨v0, Hv0⟩ := CfgAt.member HcP HQq
    have HNle : uint.nat N ≤ recs.length := (HQN v0 Hv0).1
    have Hk : uint.nat (N - s.rd.ro.confirmed) = uint.nat N - uint.nat s.rd.ro.confirmed := by
      have := uint_nat_eq N
      have := uint_nat_eq s.rd.ro.confirmed
      have := uint_nat_eq (N - s.rd.ro.confirmed)
      word
    have HkP : uint.nat N - uint.nat s.rd.ro.confirmed ≤ s.rd.ro.pending.length := by
      omega
    rw [Hk]
    generalize HK : uint.nat N - uint.nat s.rd.ro.confirmed = k at HkP ⊢
    have Hsplit : s.rd.ro.pending = s.rd.ro.pending.take k ++ s.rd.ro.pending.drop k :=
      (List.take_append_drop k _).symm
    ihave Hpq2 := (BigSepL.bigSepL_append (Φ := fun j (q' : ReadReq) => iprop(∃ r e',
        ⌜recs[uint.nat s.rd.ro.confirmed + j]? = some r ∧ q'.index = r.1.2 ∧ q'.ents = [e']⌝ ∗
        ⌜e'.Data' = r.1.1⌝))).1 $$ [Hpq]
    · rw [← Hsplit]; iexact Hpq
    icases Hpq2 with ⟨#Hpq1, #Hpq2⟩
    have Htk : (s.rd.ro.pending.take k).length = k := by simp; omega
    ihave #Hoks := confirm_all γ s.term Q X (fun r Hc => Hconf Q r HQq Hc) recs $$ HX Hrs
    iframe HX
    isplitl
    · iexists γl, rqm
      isplitr; · ipureintro; exact Hγl
      isplitl [Ha]; · iexact Ha
      isplitr; · iexact Hf
      isplitr
      · ipureintro
        intro t Ht
        rcases Hok t Ht with h | ⟨h1, -⟩
        · left; exact h
        · right; exact ⟨h1, by simp⟩
      isplitl [Hauth Hcrs]
      · iexists γq, recs
        isplitr; · ipureintro; exact Hq
        isplitl [Hauth]; · iexact Hauth
        isplitr; · iexact Hrs
        isplitr
        · ipureintro
          simp only [List.length_drop]
          omega
        isplitr
        · iapply BigSepL.bigSepL_impl $$ Hpq2
          imodintro
          iintro %j %x %Hj ⟨%r, %e', %Hx, #Hd⟩
          iexists r, e'
          iframe Hd
          ipureintro
          refine ⟨?_, Hx.2⟩
          rw [← Hx.1]
          congr 1
          simp only at *
          omega
        isplitr; · ipureintro; exact Hacks'
        iexact Hcrs
      isplitr; · iexact Hst0
      isplitr; · iexact Hpd0
      isplitl [Hcr]; · iexact Hcr
      iframe Hinv
      iexact Htk
    · iapply BigSepL.bigSepL_impl $$ Hpq1
      imodintro
      iintro %j %x %Hj ⟨%r, %e', %Hx, #Hd⟩
      have Hjk : j < k := by
        have := (List.getElem?_eq_some_iff.mp Hj).1
        rw [Htk] at this; exact this
      have HiN : uint.nat s.rd.ro.confirmed + j < uint.nat N := by omega
      have Hmem : r ∈ recs.take (uint.nat N) := by
        rw [List.mem_iff_getElem?]
        exact ⟨uint.nat s.rd.ro.confirmed + j, by rw [List.getElem?_take_of_lt HiN]; exact Hx.1⟩
      ihave #Hok0 := BigSepL.bigSepL_lookup (Φ := fun _ r => iprop(
          ∀ (_ : ∀ v ∈ Q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq), readOk (GF := GF) γ r.1.1 r.1.2))
        Hx.1 $$ Hoks
      ihave #Hok := Hok0 $$ %(fun v hv t' qq h => (HQN v hv).2 r Hmem t' qq h)
      unfold respFacts
      iexists e', r.1.1
      iframe Hd
      isplitr; · ipureintro; exact Hx.2.2
      rw [Hx.2.1]
      iexact Hok

variable [CrashGS GF] in
/-- An answer, given its facts. -/
theorem ownRaftGhost_respond (γ : RaftNames) (id : w64) (t : PState) (q : ReadReq) :
    ⊢ ownRaftGhost (GF := GF) γ id t md -∗ respFacts γ q ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id (preadRespond id t q) md := by
  iintro Hown #Hq
  iunfold respFacts at Hq
  icases Hq with ⟨%e, %c, %He, #Hpd, #Hok⟩
  unfold preadRespond
  split
  · rw [He]
    simp only []
    iapply ownRaftGhost_rd γ id t _ [] (by cases t; simp) $$ [] Hown
    · iapply (BigSepL.bigSepL_nil).2; iempintro
    iintro %kl %γs %V %πc %Hsn #Hslot Hvirt Hlg Hrd
    iframe Hvirt Hlg
    imod rdCred_zero_upd (GF := GF) γ with Hz
    imodintro
    iapply rdOwn_update γ id t _ [⟨q.index, e.Data'⟩] [] [] (by rfl) (by rfl) (by rfl) (by rfl)
      (by simp) (by simp) (by simp) $$ Hrd [] [] [Hz]
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ st => readStateRaw (GF := GF) γ st)).2
      unfold readStateRaw
      iexists c
      iframe Hpd Hok
    · iapply (BigSepL.bigSepL_nil).2; iempintro
    · rw [show ([] : List (MessageM × List EntryM)).length + rdCount ([] : List Msg) = 0
        from rfl]
      iexact Hz
  · iapply ownRaftGhost_rd γ id t _ [Msg.mk .readIndexResp id q.src t.term false q.index (W64 0)
        (W64 0) (W64 0) q.ents] (by rfl) $$ [] Hown
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => isMessage (GF := GF) γ m)).2
      unfold isMessage
      iexists e, c
      iframe Hpd Hok
      ipureintro; exact He
    iintro %kl %γs %V %πc %Hsn #Hslot Hvirt Hlg Hrd
    iframe Hvirt Hlg
    imod rdCred_zero_upd (GF := GF) γ with Hz
    imodintro
    iapply rdOwn_update γ id t _ [] [] _ (by rfl) (by rfl) (by rfl) (by simp) (by simp) (by rfl)
      (by simp) $$ Hrd [] [] [Hz]
    · iapply (BigSepL.bigSepL_nil).2; iempintro
    · iapply (BigSepL.bigSepL_nil).2; iempintro
    · rw [List.length_nil, rdCount_singleton]
      simp only [reduceCtorEq, ↓reduceIte, Nat.zero_add]
      iexact Hz

variable [CrashGS GF] in
theorem ownRaftGhost_respondAll (γ : RaftNames) (id : w64) (qs : List ReadReq) :
    ∀ t, ⊢ ownRaftGhost (GF := GF) γ id t md -∗ ([∗list] q ∈ qs, respFacts γ q) ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id (preadRespondAll id t qs) md := by
  induction qs with
  | nil =>
    intro t
    iintro Hown -
    rw [preadRespondAll_nil]
    imodintro; iexact Hown
  | cons q qs ih =>
    intro t
    iintro Hown Hqs
    icases (BigSepL.bigSepL_cons).1 $$ Hqs with ⟨#Hq, Hqs⟩
    rw [preadRespondAll_cons]
    imod ownRaftGhost_respond γ id t q $$ Hown Hq with Hown
    iapply ih $$ Hown Hqs

variable [CrashGS GF] in
theorem ownRaftGhost_step_read_ack (γ : RaftNames) (c : CfgM) (id : w64)
    (s : PState) (m : Msg) (N : w64) :
    m.ty = .heartbeatResp → m.dst = id → m.term = s.term → s.role = .leader → m.ctx ≠ [] →
    JQuorumAcked c
      (fun v => ((readonlyRecvAck s.rd.ro m.src m.ctx).acks !! v).getD (W64 0)) N →
    ⊢ dynEnv γ id c s -∗ isMessage (GF := GF) γ m -∗ ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id (preadRespondAll id
        ({ s with rd := { s.rd with
             ro := (readonlyAdvance (readonlyRecvAck s.rd.ro m.src m.ctx) N).1 } })
        (readonlyAdvance (readonlyRecvAck s.rd.ro m.src m.ctx) N).2) md := by
  intro Hty Hto Hterm Hrole Hctx HQ
  iintro #Henv #Hm Hown
  -- (2026-10-14, stage B5) what the dynamic confirmation reads of the leader
  ihave #Hnl := node_leader γ id s Hrole $$ Hown
  icases Hnl with ⟨%fpL, %F0L, %HnL, #HfrL, #HrL, #Hl, #Hc0, #HflL⟩
  iunfold isMessage at Hm
  rw [Hty]
  icases Hm with (%H0 | ⟨%q, %recs0, %Hq, #Hlb⟩)
  · exact absurd H0 Hctx
  obtain ⟨Hcq, Hack⟩ := Hq
  rw [Hto, Hterm]
  rw [Hcq] at HQ ⊢
  imod ownRaftGhost_rdR γ id s ({ s with rd := { s.rd with
      ro := (readonlyAdvance (readonlyRecvAck s.rd.ro m.src (u64Le q)) N).1 } }) []
    (iprop([∗list] q' ∈ (readonlyAdvance (readonlyRecvAck s.rd.ro m.src (u64Le q)) N).2,
      respFacts (GF := GF) γ q')) (by cases s; simp) $$ [] Hown [] with ⟨Hown, Hresp⟩
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · iintro %kl %γs %V %πc %Hsn #Hslot Hvirt Hlg Hrd
    iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %MR, %HR, #HrR, #HMR⟩)
    · -- static: the reader's configuration is the ghost state's
      iframe Hvirt Hlg
      imodintro
      icases rdOwn_ack γ id s m.src q N recs0 [] c iprop(emp)
        (fun Q r HQ' Hc => by
          iintro -
          exact rqRecOk_confirm γ s.term r [] c Q HC.2.2 ∅ (CfgAt.of_static _ _ HC) HQ' Hc)
        Hrole (CfgAt.of_static ∅ _ HC) HQ Hack $$ [] Hrd Hlb with ⟨-, Hrd', Hresp⟩
      · iempintro
      iframe Hrd' Hresp
    · -- dynamic: the reader's configuration is its prefix's at its configuration index; the
      -- confirmation (`rqRecOk_confirm_dyn`) reads the vote table, inside the invariant
      icases FullOk_unique γ s.base fpR fpL HR.1 HnL.1 $$ HrR HfrL with %Heq
      subst Heq
      ihave #HrFL := logRecs_full γ s.base fpR s.log HR.1 $$ HfrL HrL
      have HwFL : PlogWf base0 (fpR ++ s.log) := full_wf _ _ _ HR.1 HnL.2.1
      icases isCamp_ok γ id s.term F0L $$ Hc0 with %Hcok
      ihave #HcI := ownLogGhost_commitIn γ id s kl _ $$ Hlg
      icases HcI with ⟨%fpw, %Hfw, #Hfrw, -, #Hcomw⟩
      icases FullOk_unique γ s.base fpw fpR Hfw.1 HR.1 $$ Hfrw HfrL with %Heqw
      ihave #Hcom : commitIn γ (fpR ++ s.log) s.commit s.term $$ []
      · rw [← Heqw]; iexact Hcomw
      ihave #Hcm := ownLogGhost_cmt γ id s kl _ $$ Hlg
      icases Hcm with ⟨%fpc, %Hfpc, #Hfrc, #Hcmtc⟩
      ihave #Hcmt0 := cprefix_transfer γ fpc fpR s Hfpc HR.1 $$ Hfrc HfrL Hcmtc
      ihave #HcFL : isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) $$ []
      · iapply isCommitted_mono γ _ (cprefix fpR s) (take_prefix_le _ _ _ (Int.toNat_le_toNat HR.2.2.1))
          $$ Hcmt0
      have Hconf : ∀ (Q : GSet w64) (r : RqRec), JQuorum c Q →
          (∀ v ∈ Q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq) →
          ⊢ (votesTbl γ ∗ ownLogGhost γ id s kl (virt V πc) ∗
            (isLeader γ id s.term ∗ isCamp γ id s.term F0L ∗ logRecs γ base0 (fpR ++ s.log) ∗
            isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) ∗
            commitIn γ (fpR ++ s.log) s.commit s.term ∗ leadFull γ s.term (fpR ++ s.log) ∗ decLb γ MR)) -∗
            rqRecOk γ s.term r -∗ readOk γ r.1.1 r.1.2 := by
        intro Q r HQ' Hc
        iintro ⟨HS, HY, #Hl, #Hc0, #HrFL, #HcFL, #Hcom, #HflL, #HMR'⟩ #Hr
        iapply rqRecOk_confirm_dyn γ s.term id r (fpR ++ s.log) F0L aR s.commit c Q Hdyn
          (iprop(ownLogGhost γ id s kl (virt V πc) ∗ isLeader γ id s.term))
          (fun G => by
            iintro ⟨HY, #Hl⟩ #HG
            ihave %h := ownLogGhost_within γ id s kl _ G Hrole $$ Hl HG HY
            ipureintro; rw [full_last_index _ _ _ HR.1]; exact h)
          MR HR.2.2.2.1 HQ' (HR.2.2.2.2.1 Hrole) HR.2.2.1 HwFL Hcok HnL.2.2 Hc
          $$ HS Hl Hc0 HrFL HcFL Hcom HflL [HY] HMR' Hr
        iframe HY Hl
      ihave #Hinv := ownLogGhost_inv γ id s kl _ $$ Hlg
      ihave #Hli := raftCommitInv_log γ $$ Hinv
      unfold raftLogInv raftLogInvBody
      iinv Hli with ⟨%P, HP, Hjust, >Htbl, Hwt, Hpo⟩ Hclose
      icases rdOwn_ack γ id s m.src q N recs0 ((fpR ++ s.log).take (uint.Z aR).toNat) c
        (iprop(votesTbl γ ∗ ownLogGhost γ id s kl (virt V πc) ∗
            (isLeader γ id s.term ∗ isCamp γ id s.term F0L ∗ logRecs γ base0 (fpR ++ s.log) ∗
            isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) ∗
            commitIn γ (fpR ++ s.log) s.commit s.term ∗ leadFull γ s.term (fpR ++ s.log) ∗ decLb γ MR))) Hconf Hrole HR.2.2.2.1 HQ Hack
        $$ [Htbl Hlg] Hrd Hlb with ⟨⟨Htbl, Hlg, -⟩, Hrd', Hresp⟩
      · iframe Htbl Hlg Hl Hc0 HrFL HcFL Hcom HflL HMR
      imod Hclose $$ [HP Hjust Htbl Hpo Hwt] with -
      · inext
        iexists P
        iframe
      imodintro
      iframe Hvirt Hlg Hrd' Hresp
  iapply ownRaftGhost_respondAll γ id _ _ $$ Hown Hresp

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- A request at a leader whose commit index is at an entry of its term, at a configuration whose
only voter is the leader itself (2026-10-14, the single-voter read-index fix,
`issues/raft-readindex-singleton-stale.md`): read at the commit index, confirmed by the leader's
own acknowledgement -- `{id}` is a joint quorum there (`JQuorum_single`), and the leader is in no
doom quorum of its own term (`ownLogGhost_not_doomed`) -- in either mode (`rqRecOk_confirm`,
`rqRecOk_confirm_dyn`, as the heartbeat path's `ownRaftGhost_step_read_ack`). -/
theorem ownRaftGhost_single_confirm (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (cx : List w8) (Lc : List EntryM) :
    s.role = .leader → plogTermAt s.base s.log s.commit = some s.term → CfgSingle c id →
    ⊢ notCrashed -∗ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md -∗ readReq γ cx Lc ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id s md ∗ readOk γ cx s.commit := by
  intro Hrole Hct Hsg
  iintro Hnc #Henv Hown #Hrq
  ihave #Hnl := node_leader γ id s Hrole $$ Hown
  icases Hnl with ⟨%fpL, %F0L, %HnL, #HfrL, #HrL, #Hl, #Hc0, #HflL⟩
  imod ownRaftGhost_read_arrive γ id s cx Lc Hrole Hct $$ Hown Hrq with ⟨Hown, %d, #Hrec⟩
  have HQ := JQuorum_single Hsg
  iapply ownRaftGhost_rdRN γ id s s [] (readOk γ cx s.commit) (by cases s; simp) $$ Hnc [] Hown
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  iintro %kl %γs %V %πc %Hsn Hnc #Hslot Hvirt Hlg Hrd
  imod ownLogGhost_not_doomed _ γ id s kl γs V πc ((cx, s.commit), d) Hsn slotN_sub_reg crashNs_sub_reg
      $$ Hnc Hslot Hvirt Hlg Hrec with ⟨Hnc, Hvirt, Hlg, %Hnd⟩
  have Hc : ∀ v ∈ ({[id]} : GSet w64), ∀ t' qq, ((cx, s.commit), d).2 = some (t', qq) →
      v ∉ qq := by
    intro v hv
    rw [GMap.elem_of_singleton] at hv
    subst hv
    exact Hnd
  iunfold dynEnv at Henv
  icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %MR, %HR, #HrR, #HMR⟩)
  · -- static: the reader's configuration is the ghost state's
    iframe Hnc Hvirt Hlg Hrd
    imodintro
    iapply rqRecOk_confirm γ s.term ((cx, s.commit), d) [] c {[id]} HC.2.2 ∅
      (CfgAt.of_static _ _ HC) HQ Hc $$ Hrec
  · -- dynamic: as `ownRaftGhost_step_read_ack`'s, with the quorum `{id}`
    icases FullOk_unique γ s.base fpR fpL HR.1 HnL.1 $$ HrR HfrL with %Heq
    subst Heq
    ihave #HrFL := logRecs_full γ s.base fpR s.log HR.1 $$ HfrL HrL
    have HwFL : PlogWf base0 (fpR ++ s.log) := full_wf _ _ _ HR.1 HnL.2.1
    icases isCamp_ok γ id s.term F0L $$ Hc0 with %Hcok
    ihave #HcI := ownLogGhost_commitIn γ id s kl _ $$ Hlg
    icases HcI with ⟨%fpw, %Hfw, #Hfrw, -, #Hcomw⟩
    icases FullOk_unique γ s.base fpw fpR Hfw.1 HR.1 $$ Hfrw HfrL with %Heqw
    ihave #Hcom : commitIn γ (fpR ++ s.log) s.commit s.term $$ []
    · rw [← Heqw]; iexact Hcomw
    ihave #Hcm := ownLogGhost_cmt γ id s kl _ $$ Hlg
    icases Hcm with ⟨%fpc, %Hfpc, #Hfrc, #Hcmtc⟩
    ihave #Hcmt0 := cprefix_transfer γ fpc fpR s Hfpc HR.1 $$ Hfrc HfrL Hcmtc
    ihave #HcFL : isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) $$ []
    · iapply isCommitted_mono γ _ (cprefix fpR s)
        (take_prefix_le _ _ _ (Int.toNat_le_toNat HR.2.2.1)) $$ Hcmt0
    have Hconf : ⊢ (votesTbl γ ∗ ownLogGhost γ id s kl (virt V πc) ∗
          (isLeader γ id s.term ∗ isCamp γ id s.term F0L ∗ logRecs γ base0 (fpR ++ s.log) ∗
          isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) ∗
          commitIn γ (fpR ++ s.log) s.commit s.term ∗ leadFull γ s.term (fpR ++ s.log) ∗ decLb γ MR)) -∗
          rqRecOk γ s.term ((cx, s.commit), d) -∗ readOk γ cx s.commit := by
      iintro ⟨HS, HY, #Hl, #Hc0, #HrFL, #HcFL, #Hcom, #HflL, #HMR'⟩ #Hr
      iapply rqRecOk_confirm_dyn γ s.term id ((cx, s.commit), d) (fpR ++ s.log) F0L aR s.commit c
        {[id]} Hdyn (iprop(ownLogGhost γ id s kl (virt V πc) ∗ isLeader γ id s.term))
        (fun G => by
          iintro ⟨HY, #Hl⟩ #HG
          ihave %h := ownLogGhost_within γ id s kl _ G Hrole $$ Hl HG HY
          ipureintro; rw [full_last_index _ _ _ HR.1]; exact h)
        MR HR.2.2.2.1 HQ (HR.2.2.2.2.1 Hrole) HR.2.2.1 HwFL Hcok HnL.2.2 Hc
        $$ HS Hl Hc0 HrFL HcFL Hcom HflL [HY] HMR' Hr
      iframe HY Hl
    ihave #Hinv := ownLogGhost_inv γ id s kl _ $$ Hlg
    ihave #Hli := raftCommitInv_log γ $$ Hinv
    unfold raftLogInv raftLogInvBody
    iinv Hli with ⟨%P, HP, Hjust, >Htbl, Hwt, Hpo⟩ Hclose
    ihave HX : iprop(votesTbl (GF := GF) γ ∗ ownLogGhost γ id s kl (virt V πc) ∗
        (isLeader γ id s.term ∗ isCamp γ id s.term F0L ∗ logRecs γ base0 (fpR ++ s.log) ∗
        isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) ∗
        commitIn γ (fpR ++ s.log) s.commit s.term ∗ leadFull γ s.term (fpR ++ s.log) ∗ decLb γ MR))
      $$ [Htbl Hlg]
    · iframe Htbl Hlg Hl Hc0 HrFL HcFL Hcom HflL HMR
    ihave #Hok := Hconf $$ HX Hrec
    icases HX with ⟨Htbl, Hlg, -⟩
    imod Hclose $$ [HP Hjust Htbl Hpo Hwt] with -
    · inext
      iexists P
      iframe
    imodintro
    iframe Hnc Hvirt Hlg Hrd Hok

variable [CrashGS GF] in
/-- `StepC.readSingle`: the request confirmed at once (`ownRaftGhost_single_confirm`) and
answered; its read credit is dropped. -/
theorem ownRaftGhost_step_read_single (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (m : Msg) :
    m.ty = .readIndex → s.role = .leader → plogTermAt s.base s.log s.commit = some s.term →
    CfgSingle c id →
    ⊢ notCrashed -∗ dynEnv γ id c s -∗ isMessage (GF := GF) γ m -∗ rdCred γ 1 -∗ ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id (preadRespondAll id s [⟨s.commit, m.src, m.entries⟩]) md := by
  intro Hty Hrole Hct Hsg
  iintro Hnc #Henv #Hm - Hown
  iunfold isMessage at Hm
  rw [Hty]
  icases Hm with ⟨%e, %cx, %Lc, %He, #Hpd, #Hrq⟩
  imod ownRaftGhost_single_confirm γ c id s cx Lc Hrole Hct Hsg $$ Hnc Henv Hown Hrq with ⟨Hnc, Hown, #Hok⟩
  rw [preadRespondAll_cons, preadRespondAll_nil]
  iframe Hnc
  iapply ownRaftGhost_respond γ id s _ $$ Hown []
  unfold respFacts
  iexists e, cx
  iframe Hpd Hok
  ipureintro; exact He

variable [CrashGS GF] in
/-- `StepC.readReleaseSingle`: the pending requests taken out with their facts, each confirmed
at once (`ownRaftGhost_single_confirm`), then all answered; their credits are dropped. -/
theorem ownRaftGhost_step_read_release_single (γ : RaftNames) (c : CfgM) (id : w64)
    (s : PState) :
    s.role = .leader → plogTermAt s.base s.log s.commit = some s.term → CfgSingle c id →
    ⊢ notCrashed -∗ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ ownRaftGhost γ id (preadRespondAll id { s with rd := { s.rd with pend := [] } }
        (s.rd.pend.map (fun p => ⟨s.commit, p.1.From', p.2⟩))) md := by
  intro Hrole Hct Hsg
  iintro Hnc #Henv Hown
  imod ownRaftGhost_rdR γ id s ({ s with rd := { s.rd with pend := [] } }) []
    (iprop(([∗list] p ∈ s.rd.pend, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗
      readReq γ c Lc) ∗ rdCred γ s.rd.pend.length)) (by cases s; simp) $$ [] Hown [] with
    ⟨Hown, Hps, -⟩
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · iintro %kl %γs %V %πc %Hsn #Hslot Hvirt Hlg Hrd
    iframe Hvirt Hlg
    imodintro
    iapply rdOwn_takePend $$ Hrd
  -- every pending request confirmed, at the state without them
  have key : ∀ (l : List (MessageM × List EntryM)),
      ⊢ notCrashed -∗ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id ({ s with rd := { s.rd with pend := [] } }) md -∗
        ([∗list] p ∈ l, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) ={⊤ \ ↑(raftRegN γ)}=∗
        notCrashed ∗ ownRaftGhost γ id ({ s with rd := { s.rd with pend := [] } }) md ∗
        [∗list] q ∈ l.map (fun p => (⟨s.commit, p.1.From', p.2⟩ : ReadReq)), respFacts γ q := by
    intro l
    induction l with
    | nil =>
      iintro Hnc _ Hown -
      imodintro
      iframe Hnc Hown
      rw [List.map_nil]
      iapply (BigSepL.bigSepL_nil).2; iempintro
    | cons p l ih =>
      iintro Hnc #Henv Hown Hps
      icases (BigSepL.bigSepL_cons).1 $$ Hps with ⟨⟨%e, %cx, %Lc, %He, #Hpd, #Hrq⟩, Hps⟩
      have Henv_eq : dynEnv (GF := GF) γ id c ({ s with rd := { s.rd with pend := [] } }) =
          dynEnv γ id c s := rfl
      ihave #Henv1 : dynEnv (GF := GF) γ id c ({ s with rd := { s.rd with pend := [] } }) $$ []
      · rw [Henv_eq]; iexact Henv
      imod ownRaftGhost_single_confirm γ c id ({ s with rd := { s.rd with pend := [] } }) cx Lc
        Hrole Hct Hsg $$ Hnc Henv1 Hown Hrq with ⟨Hnc, Hown, #Hok⟩
      imod ih $$ Hnc Henv Hown Hps with ⟨Hnc, Hown, Hrs⟩
      imodintro
      iframe Hnc Hown
      rw [List.map_cons]
      iapply (BigSepL.bigSepL_cons).2
      iframe Hrs
      unfold respFacts
      iexists e, cx
      iframe Hpd Hok
      ipureintro; exact He
  imod key s.rd.pend $$ Hnc Henv Hown Hps with ⟨Hnc, Hown, Hrs⟩
  iframe Hnc
  iapply ownRaftGhost_respondAll γ id _ _ $$ Hown Hrs

variable [CrashGS GF] in
theorem ownRaftGhost_step_read_state (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (e : EntryM) :
    m.ty = .readIndexResp → m.entries = [e] →
    ⊢ isMessage (GF := GF) γ m -∗ ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id ({ s with rd := { s.rd with
        states := s.rd.states ++ [⟨m.index, e.Data'⟩] } }) md := by
  intro Hty He
  iintro #Hm Hown
  iapply ownRaftGhost_rd γ id s _ [] (by cases s; simp) $$ [] Hown
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  iintro %kl %γs %V %πc %Hsn #Hslot Hvirt Hlg Hrd
  iframe Hvirt Hlg
  imod rdCred_zero_upd (GF := GF) γ with Hz
  imodintro
  iapply rdOwn_update γ id s _ [⟨m.index, e.Data'⟩] [] [] (by rfl) (by rfl) (by rfl) (by rfl)
    (by simp) (by simp) (by simp) $$ Hrd [] [] [Hz]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ st => readStateRaw (GF := GF) γ st)).2
    iunfold isMessage at Hm
    rw [Hty]
    icases Hm with ⟨%e', %c, %He', #Hpd, #Hok⟩
    rw [He] at He'
    cases He'
    unfold readStateRaw
    iexists c
    iframe Hpd Hok
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · rw [show ([] : List (MessageM × List EntryM)).length + rdCount ([] : List Msg) = 0
      from rfl]
    iexact Hz

variable [CrashGS GF] in
theorem ownRaftGhost_step_higherTerm (γ : RaftNames) (id : w64) (m : Msg) (s : PState)
    (Hlt : uint.Z s.term < uint.Z m.term) (Hto : m.dst = id)
    (Hfl : fromLeader m.ty = true → m.src ≠ id) :
    ⊢ ([∗list] m ∈ ([m] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([m] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id (pbecomeFollower s m.term (if fromLeader m.ty then m.src else W64 0)) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  have Hne : m.term ≠ s.term := by intro Heq; rw [Heq] at Hlt; omega
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc none Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro
    refine ⟨fun t Ht => ?_, ?_⟩
    · have := Hhist.1 t Ht; show uint.Z t ≤ uint.Z m.term; omega
    · rw [pbecomeFollower_vote_ne s _ _ Hne]
      simp only [pbecomeFollower, ↓reduceIte]
      exact vote_hist_fresh (virt V πc).voted s m.term Hhist Hlt
  · iapply outbox_eq' γ id s _ πc _ (by rfl) (by role_tac) (by role_tac) $$ Hout
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono_up γ id s _ kl _ (by rfl) (by rfl) (by rfl) (by rfl) (by exact Hlt) $$ Hlg
  · ipureintro; intro _
    show (if fromLeader m.ty then m.src else W64 0) ≠ id
    split
    · rename_i h; exact Hfl h
    · exact fun h => Hidnz h.symm
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_of_lt Hlt

variable [CrashGS GF] in
theorem ownRaftGhost_step_grantVote (γ : RaftNames) (id : w64) (m : Msg) (s : PState)
    (Hty : m.ty = .vote) (Hto : m.dst = id) (Hfrom : m.src ≠ W64 0) (Hterm : m.term = s.term)
    (Hcan : PCanVote s m.src)
    (Hutd : plogUpToDate s.base s.log (entryID.mk m.logterm m.index) = true) :
    ⊢ ([∗list] m ∈ ([m] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([m] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id (psendMsgs { s with vote := m.src } [Msg.plain .voteResp id m.src s.term false]) md := by
  iintro Hrecv - Hown
  ihave #Hm := recv_one $$ Hrecv
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases isMessage_vote_inv γ m Hty $$ Hm with ⟨%Fc, #Hcamp, %HFc, #Hcd⟩
  rw [Hterm]
  -- the grant's R9 condition: a non-follower grants only itself
  have Hdst : ∀ (s' : PState) (π : List Prom), s'.role = s.role →
      (Msg.plain .voteResp id m.src s.term false).dst ≠ id → OutPend id s' π := by
    intro s' π Hr' Hd
    have Hfol : s.role = .follower := by
      by_cases Hnf : s.role = .follower
      · exact Hnf
      exfalso
      apply Hd
      show m.src = id
      rcases Hcan with Hs | ⟨Hn, -⟩
      · rw [← Hs]; exact Hrole_ok.1 Hnf
      · exfalso; apply Hidnz; rw [← Hn]; exact (Hrole_ok.1 Hnf).symm
    exact OutPend_follower _ _ _ (Hr'.trans Hfol)
  rcases Hcan with Hsame | ⟨Hnovote, Hnolead⟩
  · -- a re-grant: the vote is in the virtual maps
    have Hlook : (virt V πc).voted !! s.term = some m.src := by
      rw [Hhist.2, Hsame]; simp only [Hfrom, ↓reduceIte]
    imodintro
    iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
    · ipureintro
      refine ⟨Hhist.1, ?_⟩
      show (virt V πc).voted !! s.term = if m.src = W64 0 then none else some m.src
      rw [Hhist.2, Hsame]
    · rw [psendMsgs_outbox]
      iapply outbox_snoc $$ [] []
      · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
      iapply (outMsgOk_pend γ id _ _ _ _ (by exact Hdst _ _ rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))
      imodintro
      iintro #Hf
      unfold durFrags
      icases Hf with ⟨#Hfv, -⟩
      iapply isMessage_grant
      iapply (BigSepM.bigSepM_lookup (Φ := fun t c => isVote (GF := GF) γ id t c) Hlook) $$ Hfv
    · iapply tally_eq γ id s _ (by rfl) (by rfl) $$ Htally
    · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
    · iapply ownLogGhost_mono γ id s _ kl _ (by rfl) (by rfl) (by rfl)
        (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
        (by intro h; exact absurd h Hfrom) $$ Hlg
    · ipureintro; exact Hlead_ok
    · ipureintro; exact Hfollower_votes
    · ipureintro
      refine ⟨fun Hr => ?_, Hrole_ok.2⟩
      show m.src = id
      rw [← Hsame]; exact Hrole_ok.1 Hr
    · lcm_mono
    · rd_mono
    · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
      all_goals first | rfl | exact Int.le_refl _
  · -- a first vote: a pending promise, with its justification
    have Hfree : (virt V πc).voted !! s.term = none := by
      rw [Hhist.2]; simp only [Hnovote, ↓reduceIte]
    icases ownLogGhost_vote γ id s kl (virt V πc) m.src $$ Hlg with
      ⟨%Fv, Hlg, #HrFv, #Hklv, %HFv, #Hvh⟩
    have Hsnoc := virt_snoc V πc (.vote s.term m.src kl.isSome Fv)
    have Hfresh' : PromsFresh V (πc ++ [.vote s.term m.src kl.isSome Fv]) :=
      PromsFresh_snoc V πc _ Hfresh Hfree
    have Hvoted' : (virt V (πc ++ [.vote s.term m.src kl.isSome Fv])).voted =
        <[s.term := m.src]> (virt V πc).voted := by rw [Hsnoc]; rfl
    ihave #Hj : promJust γ id (virt V πc) (.vote s.term m.src kl.isSome Fv) $$ []
    · unfold promJust promNeed
      imodintro
      iintro -
      iexists Fc
      isplitr; · iexact Hcamp
      isplitr; · iexact HrFv
      isplitr
      · ipureintro; exact ⟨HFv.1, by rw [HFv.2, HFc]; exact Hutd⟩
      isplitr
      · cases kl with
        | none => ileft; ipureintro; rfl
        | some ldr =>
          iright
          iunfold klOk at Hklv
          icases Hklv with ⟨⟨%qw, #Hw, %Hq⟩, -⟩
          iexists ldr, qw
          iframe Hw
          ipureintro; exact Hq Hnovote
      isplitr
      · rw [← Hterm]; iexact Hcd
      iexact Hvh
    imodintro
    iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.vote s.term m.src kl.isSome Fv]) kl Hsname Hidnz
      Hmode Hfresh' $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
    · iapply promsJust_snoc $$ Hpend Hj
    · ipureintro
      rw [Hvoted']
      refine ⟨fun t Ht => ?_, ?_⟩
      · show uint.Z t ≤ uint.Z s.term
        by_cases htt : t = s.term
        · subst htt; exact Int.le_refl _
        · rw [GMap.lookup_insert_ne _ _ (Ne.symm htt)] at Ht; exact Hhist.1 t Ht
      · show (<[s.term := m.src]> (virt V πc).voted) !! s.term = (if m.src = W64 0 then none else some m.src)
        rw [GMap.lookup_insert_eq]; simp only [Hfrom, ↓reduceIte]
    · rw [psendMsgs_outbox]
      iapply outbox_snoc $$ [] []
      · iapply outbox_add_eq γ id s _ V πc (.vote s.term m.src kl.isSome Fv) _ (by rfl) Hfree
          (by role_tac) (by role_tac) $$ Hout
      iapply (outMsgOk_pend γ id _ _ _ _ (by exact Hdst _ _ rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))
      imodintro
      iintro #Hf
      unfold durFrags
      icases Hf with ⟨#Hfv, -⟩
      rw [Hvoted']
      iapply isMessage_grant
      iapply (BigSepM.bigSepM_lookup (Φ := fun t c => isVote (GF := GF) γ id t c)
        (GMap.lookup_insert_eq (virt V πc).voted s.term m.src)) $$ Hfv
    · iapply tally_eq γ id s _ (by rfl) (by rfl) $$ Htally
    · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
    · rw [Hsnoc]
      iapply ownLogGhost_mono γ id s _ kl _ (by rfl) (by rfl) (by rfl)
        (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
        (by intro h; exact absurd h Hfrom) $$ Hlg
    · ipureintro; exact Hlead_ok
    · ipureintro; exact Hfollower_votes
    · ipureintro
      refine ⟨fun Hr => ?_, Hrole_ok.2⟩
      exfalso; apply Hidnz; rw [← Hnovote]; exact (Hrole_ok.1 Hr).symm
    · lcm_mono
    · rd_mono
    · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
      all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem ownRaftGhost_step_rejectVote (γ : RaftNames) (id : w64) (m : Msg) (s : PState) (Hty : m.ty = .vote) (Hto : m.dst = id) :
    ⊢ ([∗list] m ∈ ([m] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([m] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id (psendMsgs s [Msg.plain .voteResp id m.src s.term true]) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ [] []
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outMsgOk_intro
    iapply isMessage_reject
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl _ rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem ownRaftGhost_step_recordVote (γ : RaftNames) (id : w64) (m : Msg) (s : PState)
    (Hty : m.ty = .voteResp) (Hto : m.dst = id) (Hterm : m.term = s.term)
    (Hrole : s.role = .candidate) :
    ⊢ ([∗list] m ∈ ([m] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([m] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id ({ s with votes := recordVote s.votes m.src (!m.reject) }) md := by
  iintro Hrecv - Hown
  ihave #Hm := recv_one $$ Hrecv
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
  · iapply BigSepM.bigSepM_forall_elim
    iintro %v %u %Hv
    have Hv' : v ∈ granted (recordVote s.votes m.src (!m.reject)) :=
      (GMap.elem_of_gset _ _).mpr (by cases u; exact Hv)
    rcases elem_of_granted_recordVote _ _ _ _ Hv' with Hv'' | ⟨rfl, Hb⟩
    · iapply BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v s.term id)
        ((GMap.elem_of_gset _ _).mp Hv'') $$ Htally
    · have Hrej : m.reject = false := by cases h : m.reject <;> simp_all
      ihave #Hg := isMessage_grant_inv γ m Hty Hrej $$ Hm
      rw [Hterm, Hto] at *
      iexact Hg
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono γ id s _ kl _ (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; intro h; rw [Hrole] at h; cases h
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem ownRaftGhost_step_lose (γ : RaftNames) (c : CfgM) (id : w64) (s : PState) (Hrole : s.role = .candidate) (Hnq : JLost c s.votes) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id (pbecomeFollower s s.term (W64 0)) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  have Hlead0 := Hrole_ok.2 Hrole
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro
    exact VoteHistOk_eq (virt V πc).voted s _ Hhist rfl (pbecomeFollower_vote_same s _)
  · iapply outbox_eq' γ id s _ πc _ (by rfl) (by role_tac) (by role_tac) $$ Hout
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id s _ kl _ (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; rw [Hrole] at h; cases h) (by rfl)
      (by intro h; rw [← pbecomeFollower_vote_same s (W64 0)]; exact h) $$ Hlg
  · ipureintro; intro _; exact fun h => Hidnz h.symm
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `StepR.stepDown` (2026-10-14, stage B5): a leader becomes a follower at its term. Its
term log, commit lower bound and read registry are dropped (`ownLogGhost_stepDown`,
`lcmOwn_mono'`, `rdOwn_mono'`); its known leader (itself) stays known. -/
theorem ownRaftGhost_step_stepDown (γ : RaftNames) (id : w64) (s : PState)
    (Hrole : s.role = .leader) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id (pbecomeFollower s s.term (W64 0)) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · rw [← leaderWit_leader γ id s Hrole]; iexact Hlead
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro
    exact VoteHistOk_eq (virt V πc).voted s _ Hhist rfl (pbecomeFollower_vote_same s _)
  · iapply outbox_eq' γ id s _ πc _ (by rfl) (by role_tac) (by role_tac) $$ Hout
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_stepDown γ id s (pbecomeFollower s s.term (W64 0)) kl _ Hrole rfl rfl (pbecomeFollower_vote_same s _) rfl rfl rfl
      $$ Hl Hlg
  · ipureintro; intro _; exact fun h => Hidnz h.symm
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · iapply lcmOwn_mono' γ id s (pbecomeFollower s s.term (W64 0)) (fun h => by cases h) (Int.le_refl _) (Int.le_refl _)
      (fun h => by cases h) $$ Hlcm
  · iapply rdOwn_mono' γ id s (pbecomeFollower s s.term (W64 0)) (fun h => by cases h) (fun _ => Or.inl rfl) (Int.le_refl _) rfl rfl
      (Nat.le_refl _) (List.Subperm.refl _) (fun h => by cases h) $$ Hrd
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem ownRaftGhost_step_drain (γ : RaftNames) (id : w64) (s : PState) (o' : List Msg) (Hsub : o'.Subperm s.outbox) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id ({ s with outbox := o' }) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · iapply BigSepL.bigSepL_forall_elim
    iintro %k %x %Hk
    obtain ⟨j, Hj⟩ := List.mem_iff_getElem?.mp (Hsub.subset (List.mem_of_getElem? Hk))
    iapply outMsgOk_mono γ id s _ πc πc _ _ _ (DurLe_refl _)
      (OutPend_step id s _ πc (by role_tac) (by role_tac))
    iapply BigSepL.bigSepL_lookup (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc (virt V πc) m) Hj
      $$ Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono γ id s _ kl _ (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem ownRaftGhost_step_takeReads {E : CoPset} (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={E}=∗ ownRaftGhost γ id ({ s with rd := { s.rd with states := [] } }) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases rdOwn_takeReads γ id s $$ Hrd with ⟨Hrd, -⟩
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · iapply outbox_eq' γ id s _ πc _ (by rfl) (by role_tac) (by role_tac) $$ Hout
  · iapply tally_eq γ id s _ rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with rd := { s.rd with states := [] } } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with rd := { s.rd with states := [] } } kl _ rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem ownRaftGhost_step_sendFree (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (Hfree : m.ty = .preVote ∨ m.ty = .preVoteResp) (Hfrom : m.src = id) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id (psendMsgs s [m]) md := by
  have Hcnt : rdCount [m] = 0 := by
    rw [rdCount_singleton]; rcases Hfree with h | h <;> simp [h]
  have Hpo : propsOf [m] = [] := by
    rw [propsOf_cons]; rcases Hfree with h | h <;> simp [h]
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ [] []
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outMsgOk_intro
    iapply isMessage_free
    rcases Hfree with h | h <;> rw [h] <;> rfl
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl _ rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem ownRaftGhost_step_abandon (γ : RaftNames) (id : w64) (s : PState) (Hrole : s.role ≠ .leader) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id (pbecomeFollower s s.term (W64 0)) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro
    exact VoteHistOk_eq (virt V πc).voted s _ Hhist rfl (pbecomeFollower_vote_same s _)
  · iapply outbox_eq' γ id s _ πc _ (by rfl) (by role_tac) (by role_tac) $$ Hout
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id s _ kl _ (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; exact absurd h Hrole) (by rfl)
      (by intro h; rw [← pbecomeFollower_vote_same s (W64 0)]; exact h) $$ Hlg
  · ipureintro; intro _; exact fun h => Hidnz h.symm
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
theorem ownRaftGhost_step_zeroAck (γ : RaftNames) (id : w64) (s : PState) (dst : w64) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗ ownRaftGhost γ id (psendMsgs s [Msg.mk .appResp id dst s.term false
                                (W64 0) (W64 0) (W64 0) (W64 0) []]) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ [] []
    · iapply outbox_re γ id s _ πc _ _ (by role_tac) (by role_tac) $$ Hout
    iapply outMsgOk_intro
    iapply isMessage_appResp
    · unfold isAcked; ileft; ipureintro; rfl
    · iapply ackIn_zero γ s.term (W64 0) rfl
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl _ rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
/-- `Step.campaign` (extracted from `ownRaftGhost_stepC` on 2026-10-14, stage B5, with the step's
environment `dynEnv`; it also returns the campaign record of the full log at the commit index, which
the dynamic refinement keeps for a candidate). (2026-11-29, #64) The campaign's I1 is `campI1`, from
the campaign guard: `dynEnv` gives none at a follower. -/
theorem ownRaftGhost_step_campaign (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (peers : List w64) (cl : List w8) (Hrole : s.role ≠ .leader) (Hin : id ∈ c.voters)
    (Hnw : uint.Z s.term + 1 < 2 ^ 64) (Hperm : peers ≡ₚ elements (c.voters \ {[id]})) :
    ⊢ dynEnv γ id c s -∗ campI1 γ s -∗
      ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      ownRaftGhost γ id (psendMsgs (pbecomeCandidate id s)
          ([Msg.plain .voteResp id id (pbecomeCandidate id s).term false] ++
           peers.map (fun dst => pvoteReq id dst (pbecomeCandidate id s).term
                                   (plogLast s.base s.log) cl))) md := by
  have Hcnt : rdCount ([Msg.plain .voteResp id id (pbecomeCandidate id s).term false] ++
      List.map (fun dst => pvoteReq id dst (pbecomeCandidate id s).term (plogLast s.base s.log) cl)
        peers) = 0 := by
    rw [rdCount_append, rdCount_singleton]
    unfold rdCount
    simp [List.countP_eq_zero, pvoteReq, Msg.plain]
  have Hpo : propsOf ([Msg.plain .voteResp id id (pbecomeCandidate id s).term false] ++
      List.map (fun dst => pvoteReq id dst (pbecomeCandidate id s).term (plogLast s.base s.log) cl)
        peers) = [] := propsOf_eq_nil _ (by simp [pvoteReq, Msg.plain])
  iintro #Henv #HcI1 _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  icases ownLogGhost_campaign γ id s kl (virt V πc) Hrole Hnw c Hin $$ Henv Hlg with
    ⟨%F, %Hcf, Hlg, #Hjc, #HrF, %HF, #Hvh, %fp0, %HF0, #Hfr0, #Hcm0⟩
  obtain ⟨Hcfree, Hcne⟩ := Hcf
  have Ht' : uint.Z (s.term + W64 1) = uint.Z s.term + 1 := by word
  have Hfree : (virt V πc).voted !! (s.term + W64 1) = none :=
    vote_hist_fresh (virt V πc).voted s _ Hhist (by omega)
  -- the new pending promises: the campaign record, then the self-vote
  have Happ : virt V (πc ++ [.camp (s.term + W64 1) F s.commit, .vote (s.term + W64 1) id false F]) =
      DurMaps.mk (<[s.term + W64 1 := id]> (virt V πc).voted) (virt V πc).acks
        (<[s.term + W64 1 := (F, s.commit)]> (virt V πc).camps)
        (<[vlogKey (virt V πc).vlogs := ((s.term + W64 1, false), F)]> (virt V πc).vlogs)
        ((virt V πc).evs ++ [Aev.vote (s.term + W64 1) false F]) := by
    rw [virt_append]; rfl
  have Hfresh' : PromsFresh V (πc ++ [.camp (s.term + W64 1) F s.commit,
      .vote (s.term + W64 1) id false F]) := by
    rw [show πc ++ [Prom.camp (s.term + W64 1) F s.commit, Prom.vote (s.term + W64 1) id false F] =
      (πc ++ [Prom.camp (s.term + W64 1) F s.commit]) ++ [Prom.vote (s.term + W64 1) id false F] by simp]
    refine PromsFresh_snoc _ _ _ (PromsFresh_snoc _ _ _ Hfresh Hcfree) ?_
    rw [virt_snoc]; exact Hfree
  -- the campaign's dynamic facts, from its record once entered
  ihave #Hcdw : □ (isCampK γ id (s.term + W64 1) F s.commit -∗
      dynOn γ (campDyn γ id (s.term + W64 1) F)) $$ []
  · imodintro
    iintro #HcK
    iunfold campI1 at HcI1
    icases HcI1 with (%HC | ⟨%fpR, %HR, #HrR⟩)
    · iapply dynOn_static γ _ HC
    · unfold dynOn; iright
      icases FullOk_unique γ s.base fpR fp0 HR.1 HF0.1 $$ HrR Hfr0 with %Heq
      subst Heq
      unfold campDyn
      iexists s.commit, s.term
      iframe HcK HrF Hcm0
      ipureintro
      refine ⟨by word, by rw [HF0.2]; exact HR.2, HF.1⟩
  -- the self-vote's justification, given the campaign record
  ihave #Hjv : promJust γ id ((virt V πc).add (.camp (s.term + W64 1) F s.commit))
      (.vote (s.term + W64 1) id false F) $$ []
  · unfold promJust promNeed campFrags
    imodintro
    iintro #Hcs
    ihave #HcF := BigSepM.bigSepM_lookup (Φ := fun (t : w64) (x : List EntryM × w64) =>
      campFrag (GF := GF) γ id t x)
      (GMap.lookup_insert_eq (virt V πc).camps (s.term + W64 1) (F, s.commit)) $$ Hcs
    ihave #HcK := campFrag_campK γ id (s.term + W64 1) (F, s.commit) Hcne $$ HcF
    iexists F
    isplitr; · iapply isCampK_camp $$ HcK
    isplitr; · iexact HrF
    isplitr
    · ipureintro; exact ⟨HF.1, by simp [plogUpToDate]⟩
    isplitr; · ileft; ipureintro; rfl
    isplitr; · iapply Hcdw $$ HcK
    simp only [DurMaps.add]
    iexact Hvh
  imodintro
  iapply ownRaftGhost_intro γ id _ γs V (πc ++ [.camp (s.term + W64 1) F s.commit,
      .vote (s.term + W64 1) id false F]) none Hsname Hidnz Hmode Hfresh' $$
    Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · rw [show πc ++ [Prom.camp (s.term + W64 1) F s.commit, Prom.vote (s.term + W64 1) id false F] =
      (πc ++ [Prom.camp (s.term + W64 1) F s.commit]) ++ [Prom.vote (s.term + W64 1) id false F] by simp]
    iapply promsJust_snoc $$ [] []
    · iapply promsJust_snoc $$ Hpend Hjc
    · rw [virt_snoc]; iexact Hjv
  · ipureintro
    rw [Happ]
    refine ⟨fun t Ht => ?_, ?_⟩
    · show uint.Z t ≤ uint.Z (s.term + W64 1)
      by_cases htt : t = s.term + W64 1
      · subst htt; omega
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm htt)] at Ht
        have := Hhist.1 t Ht; omega
    · show (<[s.term + W64 1 := id]> (virt V πc).voted) !! (s.term + W64 1) =
        (if id = W64 0 then none else some id)
      rw [GMap.lookup_insert_eq]; simp only [Hidnz, ↓reduceIte]
  · have HOP : OutPend id (psendMsgs (pbecomeCandidate id s)
        ([Msg.plain .voteResp id id (pbecomeCandidate id s).term false] ++
          peers.map (fun dst => pvoteReq id dst (pbecomeCandidate id s).term
            (plogLast s.base s.log) cl)))
        (πc ++ [.camp (s.term + W64 1) F s.commit, .vote (s.term + W64 1) id false F]) :=
      by refine ⟨?_, fun _ => ⟨F, s.commit, by simp; right; rfl⟩⟩; show Role.candidate ≠ Role.leader; decide
    have HLe : DurLe (virt V πc) (virt V (πc ++ [.camp (s.term + W64 1) F s.commit,
        .vote (s.term + W64 1) id false F])) := by
      rw [virt_append]
      exact DurLe_virt _ _ ((PromsFresh_cons _ _ _).mpr ⟨Hcfree,
        (PromsFresh_cons _ _ _).mpr ⟨Hfree, PromsFresh_nil _⟩⟩)
    rw [psendMsgs_outbox, show (pbecomeCandidate id s).outbox = s.outbox from rfl]
    iapply outbox_app $$ [] []
    · iapply outbox_mono γ id s _ πc _ _ _ _ HLe (fun _ => HOP) $$ Hout
    iapply outbox_app $$ [] []
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => outMsgOk (GF := GF) γ id _ _ _ m)).2
      iapply outMsgOk_self γ id _ _ _ _ rfl (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      imodintro
      iintro #Hf
      rw [Happ]
      unfold durFrags
      icases Hf with ⟨#Hfv, -⟩
      iapply isMessage_grant γ id id _
      iapply (BigSepM.bigSepM_lookup (Φ := fun t c => isVote (GF := GF) γ id t c)
        (GMap.lookup_insert_eq (virt V πc).voted (s.term + W64 1) id)) $$ Hfv
    · iapply BigSepL.bigSepL_forall_elim
      iintro %k %x %Hk
      rw [List.getElem?_map] at Hk
      cases Hd : peers[k]? with
      | none => rw [Hd] at Hk; cases Hk
      | some dst =>
        rw [Hd] at Hk; cases Hk
        iapply outMsgOk_pend γ id _ _ _ _ (fun _ => HOP) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
        imodintro
        iintro #Hf
        rw [Happ]
        unfold durFrags
        icases Hf with ⟨-, -, #Hcs, -⟩
        ihave #HcF := BigSepM.bigSepM_lookup (Φ := fun (t : w64) (x : List EntryM × w64) =>
          campFrag (GF := GF) γ id t x)
          (GMap.lookup_insert_eq (virt V πc).camps (s.term + W64 1) (F, s.commit)) $$ Hcs
        ihave #HcK := campFrag_campK γ id (s.term + W64 1) (F, s.commit) Hcne $$ HcF
        ihave #Hcamp := isCampK_camp γ id (s.term + W64 1) F s.commit $$ HcK
        ihave #Hcd := Hcdw $$ HcK
        simp only [pbecomeCandidate]
        iapply isMessage_voteReq γ id dst _ _ F cl HF.2 $$ Hcamp Hcd
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · rw [virt_append]
    iapply ownLogGhost_mono γ id (pbecomeCandidate id s) _ none _ (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; exact ⟨h, rfl⟩) (by intro h; cases h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; intro _; exact fun h => Hidnz h.symm
  · ipureintro; intro h; cases h
  · ipureintro; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · lcm_mono
  · iapply rdOwn_mono _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hrd <;>
      first
        | (intro _; right; dsimp only [psendMsgs, pbecomeCandidate]; omega)
        | (rw [psendMsgs_outbox, rdCount_append, Hcnt]; simp [pbecomeCandidate]; done)
        | (rw [psendMsgs_outbox, propsOf_append, Hpo]; simp [pbecomeCandidate, list_subperm_self]; done)
        | (intro h; simp_all [psendMsgs, pbecomeCandidate]; done)
        | (intro h; simp [psendMsgs, pbecomeCandidate, rdNL])
        | (intro h h'; simp_all [psendMsgs, pbecomeCandidate]; done)
        | (simp [psendMsgs, pbecomeCandidate]; omega)
        | (dsimp only [psendMsgs, pbecomeCandidate]; word)
        | rfl
  · iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | (dsimp only [psendMsgs, pbecomeCandidate]; word)

/-- A ghost step with the commit invariant's registry half open (2026-10-14, stage R): its
contents `regsOwn` are threaded through, for the commits (`ownRaftGhost_step_commit`). -/
theorem regs_frame {A B C D : IProp GF} (γ : RaftNames)
    (h : ⊢ A -∗ B -∗ C ={⊤ \ ↑(raftRegN γ)}=∗ D) :
    ⊢ regsOwn γ -∗ A -∗ B -∗ C ={⊤ \ ↑(raftRegN γ)}=∗ regsOwn γ ∗ D := by
  iintro Hregs Ha Hb Hc
  imod h $$ Ha Hb Hc with Hd
  imodintro
  iframe Hregs Hd

variable [CrashGS GF] in
/-- Opening the commit invariant's registry half around a ghost step, with one later credit
(2026-10-14, stage R): the step may commit several times (a derivation of the transitive
closure), each commit firing updates that live under the invariant's later, so the half stays
open across the whole step. -/
theorem regs_open (γ : RaftNames) (P Q : IProp GF) :
    ⊢ raftCommitInv γ -∗ £ 1 -∗ (regsOwn γ -∗ P ={⊤ \ ↑(raftRegN γ)}=∗ regsOwn γ ∗ Q) -∗ P ={⊤}=∗ Q := by
  iintro #Hinv Hlc Hstep HP
  ihave #Hri := raftCommitInv_reg γ $$ Hinv
  unfold raftRegInv
  iinv Hri with Hregs Hclose
  imod lc_fupd_elim_later $$ Hlc Hregs with Hregs
  imod Hstep $$ Hregs HP with ⟨Hregs, HQ⟩
  imod Hclose $$ [Hregs] with -
  · inext; iexact Hregs
  imodintro
  iexact HQ

variable [CrashGS GF] in
theorem ownRaftGhost_inv_md (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ raftCommitInv γ := by
  unfold ownRaftGhost
  iintro ⟨%γv, %voted, %kl, H⟩
  iNamed H
  iapply ownLogGhost_inv $$ Hlg

/-- The receipt of the bound `0`, for a step that creates no entry (2026-10-18, D19b stage 5). -/
theorem preceipt_zero_bound (n : Nat) : ⊢ |==> ⧖ ((0 : Int).toNat - n) := by
  rw [show (0 : Int).toNat - n = 0 by simp]
  exact preceipt_zero (GF := GF)

/-- What covers a log's last index `L` (2026-10-18, D19b stage 5): `L` is `0`, or an entry with a
record sits there (persistent). -/
def lastRec (γ : RaftNames) (L : Int) : IProp GF :=
  iprop(⌜L = 0⌝ ∨ ∃ e, isEntry γ e ∗ ⌜uint.Z e.Index' = L⌝)

instance lastRec_persistent (γ : RaftNames) (L : Int) : Persistent (lastRec (GF := GF) γ L) := by
  unfold lastRec; infer_instance

variable [CrashGS GF] in
/-- The time receipt of a last index past the bootstrap log (`isEntry_receipt`). -/
theorem lastRec_receipt (γ : RaftNames) (L : Int) :
    ⊢ lastRec (GF := GF) γ L ==∗ ⧖ (L.toNat - γ.reBoot.length) := by
  unfold lastRec
  iintro (%H0 | ⟨%e, #He, %Hi⟩)
  · rw [H0, show (0 : Int).toNat - γ.reBoot.length = 0 by simp]
    iapply (preceipt_zero (GF := GF))
  · rw [← Hi]; iapply isEntry_receipt γ e $$ He

variable [CrashGS GF] in
/-- The node's last index is `0` or has a record (2026-10-18, D19b stage 5): the last entry's
(`logRecs`), or the base's, a snapshot's entry (`isSnapMeta`); and it fits a word. What
`raft.Step` starts a step's receipt from (`lastRec_receipt`). -/
theorem ownRaftGhost_lastRec (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      lastRec γ (plogLastIndexZ s.base s.log) ∗ ⌜plogLastIndexZ s.base s.log < 2 ^ 64⌝ := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  iunfold ownLogGhost at Hlg
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  obtain ⟨-, Hwl, -⟩ := Hfull
  have Hr := PlogWf_range _ _ Hwl
  isplitl
  rotate_left
  · ipureintro; exact Hr
  unfold lastRec plogLastIndexZ
  by_cases Hnil : s.log = []
  · rw [Hnil]
    iunfold baseOk at Hbase
    icases Hbase with (%H0 | #Hsm)
    · ileft; ipureintro; simp [H0]
    · iunfold isSnapMeta at Hsm
      icases Hsm with ⟨%e, #He, %Hte⟩
      iright; iexists e; iframe He; ipureintro; rw [Hte.2]; simp
  · have Hlen : 0 < s.log.length := List.length_pos_iff.mpr Hnil
    obtain ⟨x, Hx⟩ : ∃ x, s.log[s.log.length - 1]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hxi := Hwl _ _ Hx
    unfold plogLastIndexZ at Hr
    icases logRecs_elem γ s.base s.log (s.log.length - 1) x Hx (by omega) $$ Hrecs
      with ⟨%pt, -, #Hx⟩
    iright; iexists x
    isplitl
    · unfold isEntry; iexists pt; iexact Hx
    ipureintro; rw [Hxi]; push_cast; omega

/-- A node's durable state's last index is `0` or has a record (2026-11-27, for `raftState_lastFits`):
`ownRaftGhost_lastRec`'s argument over the durable state's persistent facts (`durPers`): the last entry's
record (`logRecs`), or the base's (`baseOk`: index `0`, or an `isSnapMeta` record). -/
theorem durPers_lastRec (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) :
    ⊢ durPers (GF := GF) γ id S E -∗ lastRec γ (plogLastIndexZ S.base S.ents) := by
  iintro Hd
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %hf, #Hrecs, #Hbase, -⟩
  obtain ⟨-, -, -, -, -, Hwl, -⟩ := hf
  have Hr := PlogWf_range _ _ Hwl
  unfold lastRec plogLastIndexZ
  by_cases Hnil : S.ents = []
  · rw [Hnil]
    iunfold baseOk at Hbase
    icases Hbase with (%H0 | #Hsm)
    · ileft; ipureintro; simp [H0]
    · iunfold isSnapMeta at Hsm
      icases Hsm with ⟨%e, #He, %Hte⟩
      iright; iexists e; iframe He; ipureintro; rw [Hte.2]; simp
  · have Hlen : 0 < S.ents.length := List.length_pos_iff.mpr Hnil
    obtain ⟨x, Hx⟩ : ∃ x, S.ents[S.ents.length - 1]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hxi := Hwl _ _ Hx
    unfold plogLastIndexZ at Hr
    icases logRecs_elem γ S.base S.ents (S.ents.length - 1) x Hx (by omega) $$ Hrecs
      with ⟨%pt, -, #Hx⟩
    iright; iexists x
    isplitl
    · unfold isEntry; iexists pt; iexact Hx
    ipureintro; rw [Hxi]; push_cast; omega

/-- A step that creates no entry needs no receipt (2026-10-18, D19b stage 5). -/
theorem rcpt_frame {P : IProp GF} {k : Nat} (h : ⊢ P) : ⊢ ⧖ k -∗ P := by
  iintro -
  iapply h

variable [CrashGS GF] in
/-- A step that consumes no proposal drops the received messages' tickets (D21 M6). -/
theorem tks_drop {k : Nat} {R A B T C D : IProp GF} {E : CoPset}
    (h : ⊢ ⧖ k -∗ R -∗ A -∗ B -∗ C ={E}=∗ D) : ⊢ ⧖ k -∗ R -∗ A -∗ B -∗ T -∗ C ={E}=∗ D := by
  iintro Hk Hr Ha Hb - Hc
  iapply h $$ Hk Hr Ha Hb Hc

variable [CrashGS GF] in
/-- A step that needs no crash token keeps it. -/
theorem nc_frame {k : Nat} {R A B T C D : IProp GF} {E : CoPset}
    (h : ⊢ ⧖ k -∗ R -∗ A -∗ B -∗ T -∗ C ={E}=∗ D) :
    ⊢ notCrashed -∗ ⧖ k -∗ R -∗ A -∗ B -∗ T -∗ C ={E}=∗ notCrashed ∗ D := by
  iintro Hnc Hk Hr Ha Hb Ht Hc
  imod h $$ Hk Hr Ha Hb Ht Hc with Hd
  imodintro
  iframe

variable [CrashGS GF] in
/-- (2026-12-01, T2 phase 4b) A step that reads only the received messages' `isMessage`s. -/
theorem recv_frame (γ : RaftNames) {k : Nat} {l : List Msg} {R B T C D : IProp GF} {E : CoPset}
    (h : ⊢ notCrashed -∗ ⧖ k -∗ R -∗ ([∗list] m ∈ l, isMessage (GF := GF) γ m) -∗ B -∗ T -∗ C ={E}=∗ D) :
    ⊢ notCrashed -∗ ⧖ k -∗ R -∗ ([∗list] m ∈ l, recvMsg (GF := GF) γ m) -∗ B -∗ T -∗ C ={E}=∗ D := by
  iintro Hnc Hk Hr Hl Hb Ht Hc
  ihave Hl := recvMsgs_isMessage γ l $$ Hl
  iapply h $$ Hnc Hk Hr Hl Hb Ht Hc

variable [CrashGS GF] in
/-- The refinement (2026-10-14, reconfiguration stage B2: at a configuration `c`, the
relation `StepC`), with the commit invariant's registry half open (2026-10-14, stage R): a
protocol step updates the node's ghost state, given the messages it consumed and their read
credits. The configuration is constrained to the ghost state's (`CfgStatic`); only `win`,
`commit` and `readAck` read it, converting its joint quorum to an `IsQuorum γ.reCfg`
(`CfgStatic.isQuorum`) at their start. -/
theorem ownRaftGhost_stepC_in (γ : RaftNames) (c : CfgM) (HC : CfgStatic γ c) (id : w64)
    (HT : TrackedOk γ c id)
    (B : Int) (HB : B < 2 ^ 64) (s : PState) (recv : List Msg) (s' : PState) :
    StepC c id B s recv s' →
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ regsOwn γ -∗ ([∗list] m ∈ recv, recvMsg (GF := GF) γ m) -∗
      rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗
      ownRaftGhost γ id s md ={⊤ \ ↑(raftRegN γ)}=∗
      notCrashed ∗ regsOwn γ ∗ ownRaftGhost γ id s' md := by
  intro Hstep
  induction Hstep with
  | refl s =>
    iintro Hnc #Hrc Hregs _ - - Hown
    imodintro; iframe Hnc Hregs Hown
  | trans s0 r1 s1 r2 s2 _ _ IH1 IH2 =>
    iintro Hnc #Hrc Hregs Hrecv Hcr Htk Hown
    icases (BigSepL.bigSepL_append (Φ := fun _ m => recvMsg (GF := GF) γ m)).1 $$ Hrecv with
      ⟨Hr1, Hr2⟩
    rw [rdCount_append]
    icases (rdCred_split γ (rdCount r1) (rdCount r2)).1 $$ Hcr with ⟨Hc1, Hc2⟩
    icases (msgsTks_app γ r1 r2).1 $$ Htk with ⟨Ht1, Ht2⟩
    imod IH1 $$ Hnc Hrc Hregs Hr1 Hc1 Ht1 Hown with ⟨Hnc, Hregs, Hown⟩
    iapply IH2 $$ Hnc Hrc Hregs Hr2 Hc2 Ht2 Hown
  | higherTerm m s Hlt Hto Hfl =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_higherTerm γ id m s Hlt Hto Hfl)))))
  | campaign s peers cl Hrole Hin Hnw Hperm =>
    iintro Hnc #Hrc Hregs Hr Hc - Hown
    ihave Hr := recvMsgs_isMessage γ _ $$ Hr
    imod ownRaftGhost_step_campaign γ c id s peers cl Hrole Hin Hnw Hperm $$ [] [] Hr Hc Hown
      with Hown
    · iapply dynEnv_static γ id c s HC
    · iapply campI1_static γ s HC.2.2
    imodintro; iframe Hnc Hregs Hown
  | grantVote m s Hty Hto Hfrom Hterm Hcan Hutd =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_grantVote γ id m s Hty Hto Hfrom Hterm Hcan Hutd)))))
  | rejectVote m s Hty Hto =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_rejectVote γ id m s Hty Hto)))))
  | recordVote m s Hty Hto Hterm Hrole =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_recordVote γ id m s Hty Hto Hterm Hrole)))))
  | win s mt ms Hrole Hq Hnw Hmt Hms Hsn =>
    iintro Hnc #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_win γ c id s mt ms (B.toNat - γ.reBoot.length) Hrole Hq (by omega)
      Hmt Hms (fun h => absurd HC.2.2 h)
      (fun m hm hs T hT => ⟨(HT T hT).2,
        (GMap.elem_of_subseteq _ _).1 (HT T hT).1 _ (Hsn m hm hs)⟩) Hsn (by omega) $$ Hnc Hrc [] Hown
      with ⟨Hnc, Hown⟩
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hnc Hregs Hown
  | lose s Hrole Hnq =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_lose γ c id s Hrole Hnq)))))
  | drain s o' Hsub =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_drain γ id s o' Hsub)))))
  | appAccept m s lastnewi es' Hty Hdst Hfid Hterm Hrole Hcm Happ _ =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    icases recvR_oneF γ _ $$ Hrecv with ⟨#Hm, #Hf3⟩
    imod ownRaftGhost_step_app_accept γ id s m lastnewi es' Hty Hdst Hfid Hterm Hrole Hcm Happ $$ Hnc Hm Hf3 Hown with ⟨Hnc, Hown⟩
    imodintro; iframe Hnc Hregs Hown
  | appStale m s Hty _ Hfid Hterm Hrole _ =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    imod ownRaftGhost_step_app_stale γ id s m Hty Hfid Hterm Hrole $$ Hnc Hm Hown with ⟨Hnc, Hown⟩
    imodintro; iframe Hnc Hregs Hown
  | appReject m s hint hintterm Hty _ Hfid _ Hrole Hle Hnm Hh =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    imod ownRaftGhost_step_app_reject γ id s m hint hintterm Hty Hfid Hrole Hle Hnm Hh $$ Hm Hown with Hown
    imodintro; iframe Hnc Hregs Hown
  | heartbeat m s Hty Hto Hfid Hterm Hrole Hcm =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    imod ownRaftGhost_step_heartbeat γ id s m Hty Hto Hterm Hfid Hrole Hcm $$ Hnc Hm Hown with ⟨Hnc, Hown⟩
    imodintro; iframe Hnc Hregs Hown
  | beat s ms Hrole Hms Hctx =>
    iintro Hnc #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_beat γ id s ms Hrole Hms Hctx $$ Hown with Hown
    imodintro; iframe Hnc Hregs Hown
  | appResp m s x Hty _ Hterm Hrole Hrej Hx =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    imod ownRaftGhost_step_app_resp γ id s m x Hty Hterm Hrole Hrej Hx $$ Hm Hown with Hown
    imodintro; iframe Hnc Hregs Hown
  | reMatch s mt Hrole Hmt =>
    iintro Hnc #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_rematch γ id s mt Hrole Hmt $$ Hown with Hown
    imodintro; iframe Hnc Hregs Hown
  | commit s n Hrole Hlt Hle Htm Hq =>
    iintro Hnc #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_commit γ c id s n Hrole Hlt Hle Htm Hq $$ [] Hregs Hown with ⟨Hregs, Hown⟩
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hnc Hregs Hown
  | sendApps s ms Hrole Hms Hsn =>
    iintro Hnc #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_send_apps γ c id s ms Hrole Hms (fun h => absurd HC.2.2 h)
      (fun m hm hs T hT => ⟨(HT T hT).2,
        (GMap.elem_of_subseteq _ _).1 (HT T hT).1 _ (Hsn m hm hs)⟩) Hsn $$ [] Hown
      with Hown
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hnc Hregs Hown
  | propose m s ents Hty Hents Hrole Hnw =>
    iintro Hnc #Hrc Hregs Hrecv - Htk Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    iunfold isMessage at Hm
    rw [Hty]
    icases Hm with ⟨%Hmp, #Hed⟩
    ihave #Hed' := propData_propRepl γ _ _ Hents $$ Hed
    -- (2026-10-19, D21 M6) the proposal's tickets, for its entries' indices
    ihave Htk := (msgsTks_singleton γ m).1 $$ Htk
    iunfold msgTks at Htk
    rw [if_pos Hty]
    ihave Htk' := entTk_propRepl γ _ _ Hents $$ Htk
    imod ownRaftGhost_step_propose γ id s ents (B.toNat - γ.reBoot.length) Hrole (by omega)
      (by omega) (Hents.trNoConf Hmp.2.2.2) $$ Hrc Hed' Htk' [] Hown with Hown
    · -- (2026-10-29, stage U5) the static mode: nothing
      imodintro
      iintro %fp' %k %x %Hc
      exact absurd HC.2.2 Hc.2.2.1
    imodintro; iframe Hnc Hregs Hown
  | propForward m s Hty _ _ =>
    iintro Hnc #Hrc Hregs Hrecv - Htk Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    ihave Htk := (msgsTks_singleton γ m).1 $$ Htk
    imod ownRaftGhost_step_prop_forward γ id s m Hty $$ Hm Htk Hown with Hown
    imodintro; iframe Hnc Hregs Hown
  | snapRestore m s Hty Hdst Hfid Hterm Hrole Hlt Hnm =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    icases recvR_oneF γ _ $$ Hrecv with ⟨#Hm, #Hf3⟩
    imod ownRaftGhost_step_snap_restore γ id s m Hty Hdst Hfid Hterm Hrole Hlt Hnm $$ Hnc Hm Hf3 Hown with ⟨Hnc, Hown⟩
    imodintro; iframe Hnc Hregs Hown
  | snapFastfwd m s Hty _ Hfid Hterm Hrole Hlt Hmt =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    imod ownRaftGhost_step_snap_fastfwd γ id s m Hty Hfid Hterm Hrole Hlt Hmt $$ Hnc Hm Hown with ⟨Hnc, Hown⟩
    imodintro; iframe Hnc Hregs Hown
  | snapStale m s Hty _ Hfid Hterm Hrole =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    imod ownRaftGhost_step_snap_stale γ id s m Hty Hfid Hterm Hrole $$ Hnc Hm Hown with ⟨Hnc, Hown⟩
    imodintro; iframe Hnc Hregs Hown
  | takeReads s =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_takeReads γ id s)))))
  | sendFree s m Hfree Hfrom =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_sendFree γ id s m Hfree Hfrom)))))
  | abandon s Hrole =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_abandon γ id s Hrole)))))
  | zeroAck s dst =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_zeroAck γ id s dst)))))
  | stepDown s Hrole =>
    exact recv_frame γ (nc_frame (tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_stepDown γ id s Hrole)))))
  | readFwd m s Hty Hrole Hlead =>
    iintro Hnc #Hrc Hregs Hrecv Hcr - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    rw [show rdCount [m] = 1 by simp [rdCount_singleton, Hty]]
    imod ownRaftGhost_step_read_fwd γ id s m Hty Hrole Hlead $$ Hm Hcr Hown with Hown
    imodintro; iframe Hnc Hregs Hown
  | readPend m s pm Hty Hrole Hsrc =>
    iintro Hnc #Hrc Hregs Hrecv Hcr - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    rw [show rdCount [m] = 1 by simp [rdCount_singleton, Hty]]
    imod ownRaftGhost_step_read_pend γ id s m pm Hty Hrole $$ Hm Hcr Hown with Hown
    imodintro; iframe Hnc Hregs Hown
  | readArrive m s Hty Hrole Hct =>
    iintro Hnc #Hrc Hregs Hrecv Hcr - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    rw [show rdCount [m] = 1 by simp [rdCount_singleton, Hty]]
    imod ownRaftGhost_step_read_arrive γ id s m Hty Hrole Hct $$ Hnc Hm Hcr Hown with ⟨Hnc, Hown⟩
    imodintro; iframe Hnc Hregs Hown
  | readRelease s Hrole Hct =>
    iintro Hnc #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_read_release γ id s Hrole Hct $$ Hnc Hown with ⟨Hnc, Hown⟩
    imodintro; iframe Hnc Hregs Hown
  | readAck m s N Hty Hto Hterm Hrole Hctx HN =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    imod ownRaftGhost_step_read_ack γ c id s m N Hty Hto Hterm Hrole Hctx HN $$ [] Hm Hown with Hown
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hnc Hregs Hown
  | readState m s e Hty He =>
    iintro Hnc #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    imod ownRaftGhost_step_read_state γ id s m e Hty He $$ Hm Hown with Hown
    imodintro; iframe Hnc Hregs Hown
  | readSingle m s Hty Hrole Hct Hsg =>
    iintro Hnc #Hrc Hregs Hrecv Hcr - Hown
    ihave #Hm := recvR_one γ _ $$ Hrecv
    rw [show rdCount [m] = 1 by simp [rdCount_singleton, Hty]]
    imod ownRaftGhost_step_read_single γ c id s m Hty Hrole Hct Hsg $$ Hnc [] Hm Hcr Hown with ⟨Hnc, Hown⟩
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hnc Hregs Hown
  | readReleaseSingle s Hrole Hct Hsg =>
    iintro Hnc #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_read_release_single γ c id s Hrole Hct Hsg $$ Hnc [] Hown with ⟨Hnc, Hown⟩
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hnc Hregs Hown

variable [CrashGS GF] in
/-- The refinement (see `ownRaftGhost_stepC_in`), at `⊤`, given one later credit (2026-10-14,
stage R): the commit invariant's registry half opened around the step (`regs_open`). -/
theorem ownRaftGhost_stepC (γ : RaftNames) (c : CfgM) (HC : CfgStatic γ c) (id : w64)
    (HT : TrackedOk γ c id)
    (B : Int) (HB : B < 2 ^ 64) (s : PState) (recv : List Msg) (s' : PState) :
    StepC c id B s recv s' →
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ ([∗list] m ∈ recv, recvMsg (GF := GF) γ m) -∗
      rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗ £ 1 -∗
      ownRaftGhost γ id s md ={⊤}=∗
      notCrashed ∗ ownRaftGhost γ id s' md := by
  intro Hstep
  iintro Hnc #Hrc Hrecv Hcr Htk Hlc Hown
  ihave #Hinv := ownRaftGhost_inv_md γ id s $$ Hown
  iapply regs_open γ iprop(notCrashed ∗ ([∗list] m ∈ recv, recvMsg (GF := GF) γ m) ∗
      rdCred γ (rdCount recv) ∗ msgsTks γ recv ∗ ownRaftGhost γ id s md)
      iprop(notCrashed ∗ ownRaftGhost γ id s' md)
    $$ Hinv Hlc [] [Hnc Hrecv Hcr Htk Hown]
  · iintro Hregs ⟨Hnc, Hrecv, Hcr, Htk, Hown⟩
    imod ownRaftGhost_stepC_in γ c HC id HT B HB s recv s' Hstep $$ Hnc Hrc Hregs Hrecv Hcr Htk Hown
      with ⟨Hnc, Hregs, Hown⟩
    imodintro; iframe
  · iframe Hnc Hrecv Hcr Htk Hown

end ghost

end EtcdGrove
end Perennial
