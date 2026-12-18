/-
Port of election_proof/protocol.v, lines 4495–6250 at feb5c73d4: the refinement
obligation one rule at a time, and the refinement obligation `ownRaftGhost_step`. (On
top of `Protocol/LeaderCompleteness.lean`; the protocol facts the code needs are
`Protocol/Facts.lean`.)

Lean notes:
* All proofs are filled in. The helper lemmas they use (Lean additions, all `private`:
  big-op and message plumbing, `ownRaftGhost_step_stale` for `Step.appStale`/`Step.snapStale`,
  `logRecs_intro`/`logRecs_elem`, the `…_leader`/`…_cand` unfoldings of role-indexed
  definitions) are between the `BEGIN/END HELPERS` markers before `ownRaftGhost_step_win`.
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

public import RaftWitness.Proof.go_etcd_io.raft.v3.Protocol.ReadIndex

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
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

set_option hygiene false in
/-- The witness-related ghost state across a rule that keeps a candidate's term and votes and a
leader's term, subterm and excluded voter (2026-10-19, `wOwn_mono`). -/
local macro "wg_mono" : tactic => `(tactic| (
  iapply wOwn_mono _ _ _ _ ?_ ?_ ?_ ?_ $$ Hwg <;>
  first
    | (left; rfl)
    | (right; rfl)
    | exact Int.le_refl _
    | (intro h; exact ⟨h, rfl, rfl⟩)
    | (intro h; exact ⟨h, rfl, rfl, rfl, rfl, rfl, Int.le_refl _⟩)
    | (intro h; cases h)
    | (intro h; simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; done)
    | (intro h; exfalso; simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; done)
    | (dsimp only [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; omega)
    | (simp [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; omega)
    | (simp_all [psendMsgs, padoptLeader, pbecomeFollower, pbecomeCandidate]; done)
    | omega
    | word))

section ghost
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
variable {md : Bool}

theorem rdCount_replOk (id : w64) (s : PState) (ms : List Msg) (h : ∀ m ∈ ms, ReplOk id s m) :
    rdCount ms = 0 := by
  unfold rdCount; rw [List.countP_eq_zero]
  intro m hm
  rcases h m hm with h' | h' <;> simp [h'.1]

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
private theorem outbox_app (γ : RaftNames) (o ms : List Msg) :
    ⊢ ([∗list] m ∈ o, isMessage (GF := GF) γ m) -∗ ([∗list] m ∈ ms, isMessage γ m) -∗
      [∗list] m ∈ o ++ ms, isMessage γ m := by
  iintro Ho Hms
  iapply (BigSepL.bigSepL_append (Φ := fun _ m => isMessage (GF := GF) γ m)).2
  isplitl [Ho]
  · iexact Ho
  · iexact Hms

private theorem outbox_snoc (γ : RaftNames) (o : List Msg) (m : Msg) :
    ⊢ ([∗list] m ∈ o, isMessage (GF := GF) γ m) -∗ isMessage γ m -∗
      [∗list] m ∈ o ++ [m], isMessage γ m := by
  iintro Ho Hm
  iapply outbox_app $$ Ho
  iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => isMessage (GF := GF) γ m)).2
  iexact Hm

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
    (H : γ.reBoot ≠ [] → (γ.reBoot.length : Int) < uint.Z idx ∧ 1 ≤ uint.Z c ∧
      uint.Z c ≤ uint.Z idx) :
    ⊢ isMessage (GF := GF) γ (Msg.mk .appResp src dst term true idx a b c []) := by
  unfold isMessage; simp only [↓reduceIte]; iintro; ipureintro; exact H

private theorem matchedOk_leader (γ : RaftNames) (s : PState) :
    s.role = .leader →
    matchedOk (GF := GF) γ s = iprop([∗map] v ↦ i ∈ s.matched, isAcked γ v s.term i) := by
  intro H; unfold matchedOk; rw [H]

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
         dynOn γ iprop(⌜ConfI1 (fp ++ l) (uint.Z m.commit).toNat⌝ ∗
           entWit γ (fp ++ l) m.commit)) ∗
      ⌜m.src ≠ W64 0⌝ := by
  intro Hty
  unfold isMessage; rw [Hty]
  iintro H; iexact H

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
         isCommitted γ ((fp ++ l).take (uint.Z m.index).toNat) ∗
         dynOn γ (entWit γ ((fp ++ l).take (uint.Z m.index).toNat) m.index)) ∗
      ⌜m.src ≠ W64 0⌝ := by
  intro Hty
  unfold isMessage; rw [Hty]
  iintro ⟨H1, H2, H3, H4, -⟩
  iframe H1 H2 H3 H4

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

/-- `Step.appStale` and `Step.snapStale`: learn the leader, adopt it, and acknowledge the
commit index -- with the witness that it is within the leader's log (`commitIn_ackIn`, which
reads the vote table out of the commit invariant: hence the fancy update, 2026-10-16). -/
private theorem ownRaftGhost_step_stale (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    (m.ty = .app ∨ m.ty = .snap) →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id
        (psendMsgs (padoptLeader s m.src)
           [Msg.mk .appResp id m.src s.term false s.commit
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole
  iintro #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases isMessage_leader γ m (by rcases Hty with h | h <;> simp [h]) $$ Hm with ⟨#Hl, %Hfnz⟩
  icases isMessage_leadPrefix γ m Hty $$ Hm with ⟨%bL, %lL, %fpL, #Hp', #Hpf'⟩
  rw [Hterm]
  -- the commit index is within the leader's log (`ackIn`): the vote table, out of the invariant
  ihave #HcI := ownLogGhost_commitIn γ id s kl $$ Hlg
  icases HcI with ⟨%fpw, -, -, -, #Hcom⟩
  ihave #Hinv := ownLogGhost_inv γ id s kl $$ Hlg
  ihave #Hli := raftCommitInv_log γ $$ Hinv
  unfold raftLogInv raftLogInvBody
  iinv Hli with ⟨%P, HP, Hjust, >Htbl, Hwt, Hpo⟩ Hclose
  icases commitIn_ackIn γ m.src s.term bL lL fpL (fpw ++ s.log) s.commit s.term (Int.le_refl _)
    $$ Htbl Hp' Hpf' Hcom with ⟨Htbl, #HackIn⟩
  imod Hclose $$ [HP Hjust Htbl Hpo Hwt] with -
  · inext
    iexists P
    iframe
  iunfold isLeader at Hl
  icases Hl with ⟨%q, #Hwin⟩
  ihave %Hex := vote_excl γ id s γv voted m.src q Hname Hhist $$ Hvoted Hwin
  ihave Hlg := ownLogGhost_learn γ id s kl m.src q Hrole $$ Hwin %Hex Hlg
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  ihave Hlg := ownLogGhost_mono γ id s (padoptLeader s m.src) (some m.src) rfl rfl rfl
    (by intro h; cases h) (by intro h; cases h) (by intro h; exact absurd h Hrole) rfl (fun h => h) $$ Hlg
  imod ownLogGhost_ack γ id (padoptLeader s m.src) (some m.src) s.commit
    (by simp [padoptLeader]) (by intro h; simp [padoptLeader] at h) $$ [] [] Hlg with ⟨Hlg, #Hack⟩
  · unfold ackOk
    iintro %H
    exfalso; exact absurd H.2 (Int.lt_irrefl _)
  · iintro %fp % ⟨Hf, Hw⟩ #Hfr #Hc
    simp only [padoptLeader] at Hf Hw ⊢
    iapply hist_of_commit γ _ _ _ _ (full_wf _ _ _ Hf Hw)
      (by show uint.Z s.term < uint.Z s.term + 1; omega) $$ [] Hc
    iapply logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted (some m.src) Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]; simp only [padoptLeader]
    iapply outbox_snoc $$ Hout
    iapply isMessage_appResp $$ Hack HackIn
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id (padoptLeader s m.src) _ (some m.src) (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · wg_mono

private theorem matchedOk_nonleader (γ : RaftNames) (s : PState) :
    s.role ≠ .leader → ⊢ matchedOk (GF := GF) γ s := by
  intro H
  unfold matchedOk
  split
  · exact absurd ‹_› H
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

private theorem campOwn_leader (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM) :
    s.role = .leader →
    campOwn (GF := GF) γ id s F =
      iprop(∃ F0, isCamp γ id s.term F0 ∗
       ⌜F0 <+: F ∧ plogLastIndexZ base0 F0 < plogLastIndexZ base0 F ∧
         (plogLast base0 F).term' = s.term⌝) := by
  intro H; unfold campOwn; rw [H]

private theorem acksOk_leader (γ : RaftNames) (s : PState) (acks : GMap (w64 × w64) Unit) :
    s.role = .leader → ⊢ acksOk (GF := GF) γ s acks := by
  intro H; unfold acksOk; rw [H]; exact true_intro
private theorem campOwn_cand (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM) :
    s.role = .candidate → campOwn (GF := GF) γ id s F = isCamp γ id s.term F := by
  intro H; unfold campOwn; rw [H]
-- END HELPERS (Lean addition)

/-- `Step.win`: allocate the term log -- recording the candidate's base and log, and
holding the leader's entry -- and acknowledge the old and the new last index. -/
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
    -- (2026-10-18, D19b stage 5) the new entry's index is covered by the receipt `⧖ n`
    plogLastIndexZ s.base s.log + 1 ≤ (n : Int) + γ.reBoot.length →
    ⊢ ⧖ n -∗ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id (psendMsgs (pwinState id s mt)
                           ([pselfAck id (pwinState id s mt)] ++ ms)) md := by
  intro Hrole Hq Hnw Hmt Hms Hce Htr Hrb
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
  have Hs2sub : (pwinState id s mt).sub = W64 0 := rfl
  have Hs2rsx : (pwinState id s mt).rsx = W64 0 := rfl
  have Hs2scp : (pwinState id s mt).scp = [] := rfl
  generalize pwinState id s mt = s2 at Hs2log Hs2out Hs2term Hs2vote Hs2votes Hs2role Hs2commit Hs2base Hs2matched Hs2rd Hs2sub Hs2rsx Hs2scp Hms Hce ⊢
  have Hcnt := rdCount_replOk id s2 ms Hms
  have Hpo := propsOf_replOk id s2 ms Hms
  iintro #Hrcpt #Henv Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  have Hsbnd := bnd_le s kl
  iunfold ownLogGhost at Hlg
  icases Hlg with ⟨%γm, %terms, %γa, %acks, %fp, %γc, %camps, %γl, %vlogs, %γw, %wins, H⟩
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
  imod ghost_map_insert_persist s.term (granted s.votes) Hwfree $$ Hwins with ⟨Hwins, #Hwf⟩
  -- (2026-10-19, witness support) the campaign's granted list, closed by `none`
  iunfold wOwn at Hwg
  icases Hwg with ⟨%γN, %tm, %HγN, HtmA, #Htmf, %Htmk, Hwr⟩
  rw [wRole_cand s tm Hrole]
  icases Hwr with ⟨%γes, %γg, %Lg, %Hg, Hga, Hesa⟩
  obtain ⟨Htm, HLg1, HLg2⟩ := Hg
  ihave #Hfragw := BigSepM.bigSepM_lookup (Φ := fun t (p : GName × GName) => iprop(t ↪[γN]□ p))
    Htm $$ Htmf
  imod monoListAuthOwn_update_app [(none : Option w64)] $$ Hga with ⟨-, #Hglb⟩
  ihave #Hwgr : winGrant γ id s.term (granted s.votes) $$ []
  · unfold winGrant
    iexists γN, γes, γg, Lg
    iframe Hfragw Hglb
    ipureintro; exact ⟨HγN, HLg1, HLg2⟩
  rw [campOwn_cand γ id s _ Hrole]
  -- the winner's record: its quorum, a joint quorum of its configuration, which is its
  -- committed campaign prefix's (B4: the static one); then its winners-table entry
  -- (2026-10-14, reconfiguration stage B4: election safety at win time, `win_register`)
  -- (2026-10-14, stage B5) and, in the dynamic mode, I1 of the full log at the commit index
  ihave %Hi1 : ⌜γ.reDyn ≠ none → ConfI1 (fp ++ s.log) (uint.Z s.commit).toNat⌝ $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -⟩)
    · ipureintro; intro h; exact absurd HC.2.2 h
    · icases FullOk_unique γ s.base fpR fp HR.1 Hfull.1 $$ HrR Hfrecs with %Heq
      ipureintro; intro _; rw [← Heq]; exact HR.2.1
  -- (2026-10-20, witness support) the subterm prefixes of the candidate's log, in the dynamic mode
  ihave #Hew0 : dynOn γ (entWit (GF := GF) γ (fp ++ s.log) s.commit) $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -, #HW⟩)
    · iapply dynOn_static γ _ HC.2.2
    · icases FullOk_unique γ s.base fpR fp HR.1 Hfull.1 $$ HrR Hfrecs with %Heq
      iunfold dynWit at HW
      icases HW with ⟨#HE, -⟩
      unfold dynOn; iright
      rw [← Heq]; iexact HE
  ihave #Hcore : isWinCore γ id s.term c (granted s.votes) $$ []
  · iunfold isCamp at Hcown
    icases Hcown with ⟨%k, #Hk⟩
    -- the campaign prefix's configuration: static, the ghost state's; dynamic, the candidate's
    -- (`RInv.cand_cfg`: of its committed prefix, which is its campaign record's)
    ihave %Hcfg : ⌜CfgAt γ ((fp ++ s.log).take (uint.Z k).toNat) c⌝ $$ []
    · iunfold dynEnv at Henv
      icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, #HcR, -⟩)
      · ipureintro; exact CfgAt.of_static _ HC
      · ihave #HcR' := HcR $$ %Hrole
        icases isCampK_agree γ id s.term _ _ _ _ $$ Hk HcR' with %Hag
        obtain ⟨HF, Hkk⟩ := Hag
        ipureintro
        rw [HF, Hkk, ← HR.2.2.2.2.2 Hrole]; exact HR.2.2.2.1
    unfold isWinCore
    iexists γw, (fp ++ s.log), k
    iframe Hk Hwf Htally Hwgr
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
  generalize HL : plogLastIndexZ s.base s.log = L at Hnw Hcl Hrb
  have HL0 : 0 ≤ L := by rw [← HL]; exact plogLastIndexZ_nonneg _ _
  have HLF : plogLastIndexZ base0 (fp ++ s.log) = L := by rw [← HL]; exact full_last_index _ _ _ Hfp
  have HlastF : plogLast base0 (fp ++ s.log) = plogLast s.base s.log := full_last _ _ _ Hfp
  have Heidx : uint.Z (pleaderEntry s).Index' = L + 1 := by
    have := stamp_index_eq L 0 HL0 (by omega)
    unfold pleaderEntry stamp plastIndex
    rw [HL]; dsimp only
    rw [this]; omega
  have Hpt0 : uint.Z (plogLast s.base s.log).term' < uint.Z s.term := by
    have Hlt := plogTermAt_last base0 (fp ++ s.log) HwF
    rw [HlastF] at Hlt
    exact (Htle _ _ Hlt).2 Hrole
  generalize He : pleaderEntry s = e at Heidx Hs2log
  have Heterm : e.Term' = s.term := by rw [← He]; rfl
  have Hesub : e.Subterm' = W64 0 := by rw [← He]; rfl
  -- (2026-10-19) the leader's subterm list: the entry's item, subterm `0`, the witness excluded
  generalize HPw : ([] : List EntryM) = Pw
  imod monoListAuthOwn_update_app [((e.Index', W64 0, (W64 0, Pw)) : SubItem)] $$ Hesa with
    ⟨Hesa, #Heslb⟩
  ihave #Hsr : subRec γ id s.term e.Index' (W64 0) (W64 0) Pw $$ []
  · unfold subRec
    iexists γN, γes, γg, ([] ++ [((e.Index', W64 0, (W64 0, Pw)) : SubItem)])
    iframe Hfragw Heslb
    ipureintro; exact ⟨HγN, by simp, by simpa using SubSorted_single _⟩
  generalize Hpt : (plogLast s.base s.log).term' = pt0 at Hpt0
  imod ghost_map_alloc (GF := GF) ({[e.Index' := (e, pt0)]} : GMap w64 (EntryM × w64)) with
    ⟨%γt, Htauth, Htel⟩
  ihave Htel := BigSepM.bigSepM_lookup (Φ := fun i (x : EntryM × w64) => iprop(i ↪[γt] x))
    (GMap.lookup_singleton_eq e.Index' (e, pt0)) $$ Htel
  imod ghostMapElem_persist $$ Htel with #Htel
  imod ghost_map_insert_persist s.term ((γt, s.base), s.log) Hfree $$ Hterms with ⟨Hterms, #Htnew⟩
  ihave #Htl : isTermLog γ id s.term γt s.base s.log $$ []
  · unfold isTermLog; iexists γm; isplitr
    · ipureintro; exact Htname
    · iexact Htnew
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
      ileft
      ipureintro
      rw [← He]; exact ⟨rfl, rfl⟩
    -- (2026-10-18, D19b stage 5) its index is covered by the receipt
    isplitr
    · iapply (preceipt_mono (GF := GF) (show (uint.Z e.Index').toNat - γ.reBoot.length ≤ n by
        omega))
      iexact Hrcpt
    iexists (W64 0), Pw; rw [Hesub]; iexact Hsr
  -- (2026-10-20, witness support) the subterm prefixes of the new log, for its `MsgApp`s
  have Hne : ¬ IsConfEnt e := by rw [← He]; exact not_isConfEnt_zero
  ihave #Hew2 : dynOn γ (entWit (GF := GF) γ (fp ++ (s.log ++ [e])) s.commit) $$ []
  · unfold dynOn
    by_cases hD : γ.reDyn = none
    · ileft; ipureintro; exact hD
    iright
    icases Hew0 with (%h | #Hew0')
    · exact absurd h hD
    rw [← List.append_assoc]
    iapply entWit_intro
    imodintro
    iintro %j %x %Hj
    by_cases hj : j < (fp ++ s.log).length
    · rw [List.getElem?_append_left hj] at Hj
      iapply entWitAt_transfer γ (fp ++ s.log) _ s.commit s.commit j x
        (List.take_append_of_le_length (by omega)).symm (fun n h1 _ => h1)
      iapply entWit_lookup γ _ _ j x Hj $$ Hew0'
    · rw [List.getElem?_append_right (by omega)] at Hj
      have hj' : j = (fp ++ s.log).length := by
        have := (List.getElem?_eq_some_iff.mp Hj).1
        simp only [List.length_append, List.length_singleton] at this hj ⊢; omega
      subst hj'
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at Hj
      rw [← Hj]
      unfold entWitAt
      iright
      iexists id, W64 0, Pw
      rw [Heterm, Hesub]
      iframe Hnewlead Hsr
      ipureintro
      intro h; exact absurd rfl h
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
  ihave #Hhists2 : histsOk γ s2 (some id) (fp ++ s2.log) acks $$ []
  · unfold histsOk
    rw [Hbnd2]
    iapply BigSepM.bigSepM_impl $$ Hhists
    imodintro
    iintro %k %u %Hk #Hk
    iapply hist_mono γ (fp ++ s2.log) k.1 k.2 (bnd s kl) (uint.Z s.term + 1) Hsbnd
    iapply hist_keep γ (fp ++ s.log) _ k.1 k.2 (bnd s kl) (fun j _ hj => HkeepF j hj) $$ Hk
  ihave #Hvlogs2 : vlogsOk γ s2 acks vlogs $$ []
  · rw [show vlogsOk (GF := GF) γ s2 acks vlogs = vlogsOk γ s acks vlogs by unfold vlogsOk; rw [Hs2term]]
    iexact Hvlogs_ok
  have HplZ : uint.Z (plastIndex s) = L := by
    unfold plastIndex; rw [HL, uint_Z_W64 _ HL0 (by omega)]
  have HLs2 : plogLastIndexZ s2.base s2.log = L + 1 := by
    rw [Hs2base, Hs2log]; unfold plogLastIndexZ at HL ⊢
    rw [List.length_append]; simp at HL ⊢; omega
  have HplZ2 : uint.Z (plastIndex s2) = L + 1 := by
    unfold plastIndex; rw [HLs2, uint_Z_W64 _ (by omega) (by omega)]
  ihave ⟨#Hhists3, #Hvlogs3⟩ := ack_invs_insert γ s2 (some id) (fp ++ s2.log) acks vlogs (plastIndex s)
    $$ [] Hhists2 Hvlogs2
  · iapply Hhnew; ipureintro; omega
  ihave ⟨#Hhists4, #Hvlogs4⟩ := ack_invs_insert γ s2 (some id) (fp ++ s2.log) _ vlogs (plastIndex s2)
    $$ [] Hhists3 Hvlogs3
  · iapply Hhnew; ipureintro; omega
  imod acks_add γa acks (s2.term, plastIndex s) $$ Hacks Hafrags with ⟨Hacks, #Hafr1, #Hk1⟩
  imod acks_add γa _ (s2.term, plastIndex s2) $$ Hacks Hafr1 with ⟨Hacks, #Hafr2, #Hk2⟩
  ihave Hevs : ownEvs γ id s2.term acks $$ [Hevs]
  · rw [Hs2term]; iexact Hevs
  imod ownEvs_ack γ id s2.term acks (plastIndex s) $$ Hevs with ⟨Hevs, #Hev1⟩
  imod ownEvs_ack γ id s2.term _ (plastIndex s2) $$ Hevs with ⟨Hevs, #Hev2⟩
  ihave #Hcmt2 : isCommitted γ (cprefix fp s2) $$ []
  · rw [show cprefix fp s2 = (fp ++ s.log ++ [e]).take (uint.Z s.commit).toNat by
        unfold cprefix; rw [Hs2log, Hs2commit, List.append_assoc]]
    rw [cprefix_app fp s [e] (by
      have := Hfp.1
      rw [List.length_append]; push_cast; omega)]
    iexact Hcmt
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
  have Hacks_term' : AcksTerm s2 (<[(s2.term, plastIndex s2) := ()]>
      (<[(s2.term, plastIndex s) := ()]> acks)) := by
    apply AcksTerm_insert _ _ _ _ (Int.le_refl _)
    apply AcksTerm_insert _ _ _ _ (Int.le_refl _)
    intro k Hk; rw [Hs2term]; exact Hacks_term k Hk
  have Hlacks' : LeadAcksOk s2 (<[(s2.term, plastIndex s2) := ()]>
      (<[(s2.term, plastIndex s) := ()]> acks)) := by
    refine ⟨fun hc => (by rw [Hs2role] at hc; cases hc), fun _ j hj => ?_⟩
    rw [HLs2]
    by_cases h2 : (s2.term, j) = (s2.term, plastIndex s2)
    · simp only [Prod.mk.injEq, _root_.true_and] at h2; subst h2; omega
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm h2)] at hj
      by_cases h1 : (s2.term, j) = (s2.term, plastIndex s)
      · simp only [Prod.mk.injEq, _root_.true_and] at h1; subst h1; omega
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm h1), Hs2term, Hlacks.1 Hrole j] at hj
        cases hj
  have Hlog_ok' : LogOk s2 := by
    refine ⟨PlogWf_wfR _ _ (by rw [Hs2base]; exact Hwl2), by rw [Hs2base, Hs2commit]; exact Hbc, ?_⟩
    rw [HLs2, Hs2commit]; omega
  have Hfull' : FullOk s2.base fp ∧ PlogWf s2.base s2.log ∧ TermsLe s2 (fp ++ s2.log) := by
    refine ⟨by rw [Hs2base]; exact Hfp, by rw [Hs2base]; exact Hwl2, fun j x Hx => ?_⟩
    rw [Hs2term, Hs2role]
    exact ⟨HtF2 j x Hx, fun h => by cases h⟩
  have Hcamps_ok' : ∀ T, (camps !! T).isSome → uint.Z T ≤ uint.Z s2.term := by
    intro T HT; rw [Hs2term]; exact Hcamps_ok T HT
  ihave #Hcown2 : campOwn γ id s2 (fp ++ s2.log) $$ []
  · rw [campOwn_leader γ id s2 _ Hs2role, Hs2term]
    iexists (fp ++ s.log)
    iframe Hcown
    ipureintro
    refine ⟨by rw [HF2]; exact List.prefix_append _ _, by rw [HLF, HLF2]; omega, ?_⟩
    rw [HF2]
    unfold plogLast
    rw [List.getLast?_append]
    simp only [List.getLast?_singleton, Option.some_or]
    exact Heterm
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
  ihave #Hmatched' : matchedOk γ s2 $$ []
  · rw [matchedOk_leader γ s2 Hs2role, Hs2matched, Hs2term]
    iapply BigSepM.bigSepM_forall_elim
    iintro %v %x %Hv
    by_cases Hvid : v = id
    · have Hv' : mt !! id = some x := by rw [← Hvid]; exact Hv
      rw [Hmid] at Hv'; cases Hv'
      rw [Hvid]
      unfold isAcked ackReg
      iright; ileft
      isplitr
      · iexists γa; isplitr
        · ipureintro; exact Haname
        · rw [← Hs2term]; iexact Hk1
      · rw [← Hs2term]; iexact Hev1
    · rw [Hmoth v x Hvid Hv]
      unfold isAcked; ileft; ipureintro; rfl
  ihave #Hacks_ok' : acksOk γ s2 (<[(s2.term, plastIndex s2) := ()]>
      (<[(s2.term, plastIndex s) := ()]> acks)) $$ []
  · iapply acksOk_leader γ s2 _ Hs2role
  ihave #Hcommit' := Hcommit2
  ihave #Htfrags' : ([∗map] t ↦ x ∈ <[s.term := ((γt, s.base), s.log)]> terms, t ↪[γm]□ x) $$ []
  · iapply (BigSepM.bigSepM_insert (Φ := fun t (x : TermRec) => iprop(t ↪[γm]□ x)) Hfree).2
    isplitr
    · iexact Htnew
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
  have Hboot' : (γ.reBoot.length : Int) ≤ uint.Z s2.commit := by rw [Hs2commit]; exact Hboot
  ihave Hlg : ownLogGhost γ id s2 (some id) $$ [Hterms Hacks Hcamps Hvlogs Htlog' Hwins Hevs]
  · unfold ownLogGhost
    iexists γm, (<[s.term := ((γt, s.base), s.log)]> terms), γa, _, fp, γc, camps, γl, vlogs, γw,
      (<[s.term := granted s.votes]> wins)
    iframe % # ∗
  have Hwl2' : PlogWfR s2.base s2.log := by rw [Hs2base]; exact PlogWf_wfR _ _ Hwl2
  -- the commit lower bound of the new term (2026-10-12)
  imod lcmOwn_win γ id s s2 Hrole Hs2role Hs2term
    (by rw [Hs2commit]; exact Int.le_refl _) $$ Hlcm with Hlcm
  -- the read registry of the new term (2026-10-13)
  imod rdOwn_win γ id s (psendMsgs s2 ([pselfAck id s2] ++ ms)) Hrole Hs2role
    Hs2term Hs2rd
    (by
      show rdCount (s2.outbox ++ ([pselfAck id s2] ++ ms)) ≤ rdCount s.outbox
      rw [rdCount_append, rdCount_append, rdCount_singleton, Hs2out, Hcnt]
      simp [pselfAck])
    (by
      show (propsOf (s2.outbox ++ ([pselfAck id s2] ++ ms))).Subperm (propsOf s.outbox)
      rw [propsOf_append, propsOf_append, Hs2out, Hpo]
      simp [propsOf_cons, pselfAck, list_subperm_self]) $$ Hrd with Hrd
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted (some id) Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [HtmA Hesa]
  · ipureintro
    exact VoteHistOk_eq voted s _ Hhist (by show s2.term = s.term; exact Hs2term)
      (by show s2.vote = s.vote; exact Hs2vote)
  · rw [psendMsgs_outbox, Hs2out]
    iapply outbox_app $$ Hout
    iapply outbox_app
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => isMessage (GF := GF) γ m)).2
      unfold pselfAck
      iapply isMessage_appResp
      · unfold isAcked ackReg
        iright; ileft
        isplitr
        · iexists γa
          isplitr
          · ipureintro; exact Haname
          · iexact Hk2
        · iexact Hev2
      · -- the new leader's own log (stage R8a)
        unfold ackIn; iright
        iexists id, s2.base, s2.log
        iframe Hp2
        ipureintro; rw [HplZ2, HLs2]; exact Int.le_refl _
    · iapply BigSepL.bigSepL_forall_elim
      iintro %k %x %Hk
      iapply replOk_message γ id s2 x fp Hwl2' (Hms x (List.mem_of_getElem? Hk)) Hidnz
        (fun hD hty => by
          rw [Hce hD x (List.mem_of_getElem? Hk) hty, HF2, Hs2commit]
          exact ConfI1_snoc (Hi1 hD) (by rw [← He]; exact not_isConfEnt_zero))
        (Htr x (List.mem_of_getElem? Hk)) (fun hD hty => Hce hD x (List.mem_of_getElem? Hk) hty) $$
        [] Hnewlead2 Hp2 Hpf2 Hrecs2' Hcommit2 Hbase2 Hcmt2
      rw [Hs2log, Hs2commit]; iexact Hew2
  · iapply tally_empty γ id _ (by show s2.votes = ∅; exact Hs2votes)
  · unfold leaderWit
    simp only [psendMsgs_role, Hs2role, psendMsgs_term]
    iexact Hnewlead2
  · iapply ownLogGhost_mono γ id s2 _ (some id) (by rfl) (by rfl) (by rfl)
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
  · -- (2026-10-19) the leader's lists
    iunfold wOwn
    iexists γN, tm
    iframe HtmA Htmf
    isplitr; · ipureintro; exact HγN
    isplitr; · ipureintro; intro t ht; rw [psendMsgs_term, Hs2term]; exact Htmk t ht
    rw [wRole_leader _ tm (by rw [psendMsgs_role]; exact Hs2role)]
    iexists γes, γg, ([] ++ [((e.Index', W64 0, (W64 0, Pw)) : SubItem)])
    iframe Hesa
    ipureintro
    refine ⟨by rw [psendMsgs_term, Hs2term]; exact Htm, by simpa using SubSorted_single _,
      fun it hit => ?_, fun _ => by show s2.rsx = _; exact Hs2rsx⟩
    simp only [List.nil_append, List.mem_singleton] at hit
    subst hit
    refine ⟨?_, by show _ ≤ uint.Z s2.sub; rw [Hs2sub]; exact Int.le_refl _,
      fun _ => by show _ = (s2.rsx, s2.scp); rw [Hs2rsx, Hs2scp, HPw]⟩
    show uint.Z e.Index' ≤ plogLastIndexZ s2.base s2.log
    rw [Hs2base, Hs2log, Heidx]
    unfold plogLastIndexZ; rw [List.length_append]; push_cast
    unfold plogLastIndexZ at HL; simp; omega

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
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave ⟨%recsH, %HrecsH, #HlbH, #HrsH⟩ := rdOwn_regLb γ id s Hrole $$ Hrd
  ihave #Hmatched := ownLogGhost_matched $$ Hlg
  ihave #Hl : isLeader γ id s.term $$ []
  · unfold leaderWit; rw [Hrole]; iexact Hlead
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  icases ownLogGhost_lead_full γ id s kl Hrole $$ Hl Hlg with ⟨⟨%fp, #Hp, #Hpf, #Hc⟩, Hlg⟩
  ihave #Hfl := leadFull_intro $$ Hp Hpf
  ihave ⟨%HwF, #HrF⟩ := leadFull_wf $$ Hfl
  ihave ⟨%fp1, %Hfp1, #Hfr1, #Hcm1⟩ := ownLogGhost_cmt $$ Hlg
  ihave ⟨#Hfrp, %Hfp⟩ := lpfull_fp $$ Hpf
  ihave #Hcmt := cprefix_transfer γ fp1 fp s Hfp1 Hfp.1 $$ Hfr1 Hfrp Hcm1
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_app $$ Hout
    iapply BigSepL.bigSepL_forall_elim
    iintro %k %m %Hk
    obtain ⟨Hty, Hfrom, Hterm, -, Hcm, Hmatch⟩ := Hms m (List.mem_of_getElem? Hk)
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
        · unfold matchedOk; rw [Hrole]
          iapply BigSepM.bigSepM_lookup Hx $$ Hmatched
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
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

/-- `Step.sendApps`: as `Step.win`'s broadcast. -/
theorem ownRaftGhost_step_send_apps (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (ms : List Msg) :
    s.role = .leader →
    (∀ m ∈ ms, ReplOk id s m) →
    -- (2026-10-14, stage B5) in the dynamic mode, an `MsgApp` carries the commit index
    (γ.reDyn ≠ none → ∀ m ∈ ms, AppCommitEq s m) →
    -- (D19p, 2026-10-18) a snapshot's sender and receiver within the tracked bound
    (∀ m ∈ ms, m.ty = .snap → ∀ T, γ.reTracked = some T → id ∈ T ∧ m.dst ∈ T) →
    ⊢ dynEnv γ id c s -∗
      ownRaftGhost (GF := GF) γ id s md ==∗ ownRaftGhost γ id (psendMsgs s ms) md := by
  intro Hrole Hms Hce Htr
  have Hcnt := rdCount_replOk id s ms Hms
  have Hpo := propsOf_replOk id s ms Hms
  iintro #Henv Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  ihave #Hb := ownLogGhost_base $$ Hlg
  ihave #Hl : isLeader γ id s.term $$ []
  · unfold leaderWit; rw [Hrole]; iexact Hlead
  icases ownLogGhost_lead_full γ id s kl Hrole $$ Hl Hlg with ⟨⟨%fp, #Hp, #Hpf, #Hc⟩, Hlg⟩
  ihave ⟨%fp1, %Hfp1, #Hfr1, #Hcm1⟩ := ownLogGhost_cmt $$ Hlg
  ihave ⟨#Hfrp, %Hfp⟩ := lpfull_fp $$ Hpf
  ihave #Hcmt := cprefix_transfer γ fp1 fp s Hfp1 Hfp.1 $$ Hfr1 Hfrp Hcm1
  -- (2026-10-14, stage B5) I1 of the leader's log at its commit index, in the dynamic mode
  ihave %Hi1 : ⌜γ.reDyn ≠ none → ConfI1 (fp ++ s.log) (uint.Z s.commit).toNat⌝ $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -⟩)
    · ipureintro; intro h; exact absurd HC.2.2 h
    · icases FullOk_unique γ s.base fpR fp HR.1 Hfp.1 $$ HrR Hfrp with %Heq
      ipureintro; intro _; rw [← Heq]; exact HR.2.1
  -- (2026-10-20, witness support) the subterm prefixes of the leader's log, in the dynamic mode
  ihave #Hew : dynOn γ (entWit (GF := GF) γ (fp ++ s.log) s.commit) $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -, #HW⟩)
    · iapply dynOn_static γ _ HC.2.2
    · icases FullOk_unique γ s.base fpR fp HR.1 Hfp.1 $$ HrR Hfrp with %Heq
      iunfold dynWit at HW
      icases HW with ⟨#HE, -⟩
      unfold dynOn; iright
      rw [← Heq]; iexact HE
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_app $$ Hout
    iapply BigSepL.bigSepL_forall_elim
    iintro %k %m %Hk
    iapply replOk_message γ id s m fp Hok.1 (Hms m (List.mem_of_getElem? Hk)) Hidnz
      (fun hD hty => by rw [Hce hD m (List.mem_of_getElem? Hk) hty]; exact Hi1 hD)
      (Htr m (List.mem_of_getElem? Hk)) (fun hD hty => Hce hD m (List.mem_of_getElem? Hk) hty) $$
      Hew Hl Hp Hpf Hrecs Hc Hb Hcmt
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

/-- `Step.propForward`: the forwarded proposal carries the received one's entries, and
what it says of them (2026-10-10). -/
theorem ownRaftGhost_step_prop_forward (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (Hty : m.ty = .propose) :
    ⊢ isMessage (GF := GF) γ m -∗ msgTks γ m -∗ ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs s
           [Msg.mkV .propose id s.lead (W64 0) m.reject
              m.index m.logterm m.commit m.rejecthint
              m.entries [] m.ctx]) md := by
  iintro #Hm Htk Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd Htk] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ Hout
    iunfold isMessage at Hm
    rw [Hty]
    icases Hm with ⟨%Hp, #Hed⟩
    unfold isMessage
    isplitr
    · ipureintro; exact ⟨rfl, Hp.2⟩
    · iexact Hed
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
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
  · wg_mono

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
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave #Hack : isAcked γ m.src s.term m.index $$ []
  · rw [← Hterm]; iapply isMessage_appResp_inv γ m Hty Hrej $$ Hm
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · iexact Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · ihave #Hmatched := ownLogGhost_matched $$ Hlg
    iapply ownLogGhost_mono' γ id s _ kl kl (by rfl) (by rfl) (by intro h; exact ⟨h, rfl⟩)
      (by intro h _; exact absurd Hrole h) (by intro h; exact ⟨h, rfl⟩) (by exact Int.le_refl _)
      (by exact Int.le_refl _) (by exact Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩) (by exact Or.inl rfl)
      $$ Hlg [] [] []
    · rw [matchedOk_leader γ _ Hrole]
      unfold matchedOk; simp only [Hrole]
      iapply BigSepM.bigSepM_insert_elim $$ [] Hmatched
      split
      · iexact Hack
      · iapply BigSepM.bigSepM_lookup Hx $$ Hmatched
    · iintro %fp %_ - #Hc; iexact Hc
    · iintro %fp %_ - #Hc; simp only [cprefix]; iexact Hc
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

/-- `Step.reMatch` (2026-10-13): each new `Match` is `0` (acknowledged for free) or the
peer's old one (acknowledged already). -/
theorem ownRaftGhost_step_rematch (γ : RaftNames) (id : w64) (s : PState) (mt : GMap w64 w64) :
    s.role = .leader →
    (∀ v i, mt !! v = some i → uint.Z i = 0 ∨ s.matched !! v = some i) →
    ⊢ ownRaftGhost (GF := GF) γ id s md ==∗ ownRaftGhost γ id { s with matched := mt } md := by
  intro Hrole Hmt
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · iexact Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · ihave #Hmatched := ownLogGhost_matched $$ Hlg
    iapply ownLogGhost_mono' γ id s _ kl kl (by rfl) (by rfl) (by intro h; exact ⟨h, rfl⟩)
      (by intro h _; exact absurd Hrole h) (by intro h; exact ⟨h, rfl⟩) (by exact Int.le_refl _)
      (by exact Int.le_refl _) (by exact Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩) (by exact Or.inl rfl)
      $$ Hlg [] [] []
    · rw [matchedOk_leader γ _ Hrole]
      unfold matchedOk; simp only [Hrole]
      iapply BigSepM.bigSepM_forall_elim
      iintro %v %i %Hv
      rcases Hmt v i Hv with H0 | Hx
      · unfold isAcked; ileft; ipureintro; exact H0
      · iapply BigSepM.bigSepM_lookup Hx $$ Hmatched
    · iintro %fp %_ - #Hc; iexact Hc
    · iintro %fp %_ - #Hc; simp only [cprefix]; iexact Hc
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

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
      ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑raftRegN}=∗
      regsOwn γ ∗ ownRaftGhost γ id { s with commit := n } md := by
  intro Hrole Hlt Hle Htm Hq
  iintro #Henv Hregs Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · unfold leaderWit; rw [Hrole]; iexact Hlead
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  icases ownLogGhost_lead_full γ id s kl Hrole $$ Hl Hlg with ⟨⟨%fp0, #Hp, #Hpf, -⟩, Hlg⟩
  ihave #Hfl := leadFull_intro $$ Hp Hpf
  ihave ⟨#Hfr0, %Hfull0⟩ := lpfull_fp $$ Hpf
  ihave #Hmatched := ownLogGhost_matched $$ Hlg
  ihave #Hinv := ownLogGhost_inv $$ Hlg
  -- the commit fact, at the leader's configuration with its configuration index (B4: the
  -- commit index, whose prefix is committed; B5: the configuration index, `a ≤ commit`)
  ihave ⟨%fpc, %Hfpc, #Hfrc, #Hcmtc⟩ := ownLogGhost_cmt γ id s kl $$ Hlg
  ihave #Hcmt0 := cprefix_transfer γ fpc fp0 s Hfpc Hfull0.1 $$ Hfrc Hfr0 Hcmtc
  -- (2026-10-14, stage B5) the node's commit justification, with its node-local witnesses
  ihave #HcI := ownLogGhost_commitIn γ id s kl $$ Hlg
  icases HcI with ⟨%fpw, %Hfw, #Hfrw, -, #Hcomw⟩
  icases FullOk_unique γ s.base fpw fp0 Hfw.1 Hfull0.1 $$ Hfrw Hfr0 with %Heqw
  ihave #Hcom0 : commitIn γ (fp0 ++ s.log) s.commit s.term $$ []
  · rw [← Heqw]; iexact Hcomw
  -- the configuration index: static, the commit index; dynamic, the node's (`RInv`), with at
  -- most one conf entry at or past it (I3)
  ihave %Henvp : ⌜∃ a : w64, uint.Z a ≤ uint.Z s.commit ∧
      CfgAt γ ((fp0 ++ s.log).take (uint.Z a).toNat) c ∧
      (γ.reDyn ≠ none → confCount ((fp0 ++ s.log).drop (uint.Z a).toNat) ≤ 1)⌝ $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -⟩)
    · ipureintro
      exact ⟨s.commit, Int.le_refl _, CfgAt.of_static _ HC, fun h => absurd HC.2.2 h⟩
    · icases FullOk_unique γ s.base fpR fp0 HR.1 Hfull0.1 $$ HrR Hfr0 with %Heq
      ipureintro; rw [← Heq]
      exact ⟨aR, HR.2.2.1, HR.2.2.2.1, fun _ => HR.2.2.2.2.1 Hrole⟩
  obtain ⟨a, Ha, Hcfga, HI3a⟩ := Henvp
  ihave #Hcmta : isCommitted γ ((fp0 ++ s.log).take (uint.Z a).toNat) $$ []
  · iapply isCommitted_mono γ _ (cprefix fp0 s) (take_prefix_le _ _ _ (Int.toNat_le_toNat Ha))
      $$ Hcmt0
  ihave #Hcqa : cqAt γ s.term n (fp0 ++ s.log) a c (ackedBy s n) $$ []
  · iapply cqAt_intro γ s.term n (fp0 ++ s.log) a c (ackedBy s n)
      (by rw [full_term_at s.base fp0 s.log n Hfull0.1 (by have := Hok.2.1; omega)]
          exact Htm)
      (by omega) Hcfga Hq $$ Hfl Hcmta [] []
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
    rw [matchedOk_leader γ s Hrole]
    iapply BigSepM.bigSepM_forall_elim
    iintro %v %u %Hv
    have Hv' : v ∈ ackedBy s n := (GMap.elem_of_gset _ _).mpr (by cases u; exact Hv)
    unfold ackedBy at Hv'
    obtain ⟨x, Hx⟩ := (GMap.elem_of_dom _ _).mp Hv'
    obtain ⟨Hx, Hle'⟩ := (GMap.mapLookup_filter_Some _ _ _ _).mp Hx
    iexists x
    isplitr
    · ipureintro; simpa using Hle'
    · iapply BigSepM.bigSepM_lookup Hx $$ Hmatched
  ihave #Hcq := cqAt_cq γ _ _ _ _ _ _ $$ Hcqa
  imod lcmOwn_commit γ id s { s with commit := n } n Hrole Hrole rfl rfl (Int.le_of_lt Hlt)
    $$ Hlcm with ⟨Hlcm, #Hclb⟩
  imod commit_extend γ s.term n (fp0 ++ s.log) id $$ Hinv Hregs Hcq Hl Hclb with ⟨Hregs, #Hcmn⟩
  imodintro
  iframe Hregs
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · iexact Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono' γ id s _ kl kl (by rfl) (by rfl) (by intro h; exact ⟨h, rfl⟩)
      (by intro h _; exact absurd Hrole h) (by intro h; exact ⟨h, rfl⟩) (by exact Int.le_refl _)
      (by show uint.Z s.commit ≤ uint.Z n; omega)
      (by exact Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩) (by exact Or.inr Hle)
      $$ Hlg [] [] []
    · iapply matchedOk_eq γ s _ (by rfl) (by rfl) (by rfl) $$ Hmatched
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
          iintro %k %Hk
          by_cases hkc : k < (uint.Z s.commit).toNat
          · ihave Hk' := Hw $$ %k %(⟨Hk.1, hkc⟩ : IsConfPos (fp ++ s.log) k ∧ k < (uint.Z s.commit).toNat)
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
  · wg_mono

/-- `Step.appStale`: back to follower of `m.src` in the same term, and acknowledge the
commit index (within the leader's log by leader completeness: `ownRaftGhost_step_stale`). -/
theorem ownRaftGhost_step_app_stale (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .app →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id
        (psendMsgs (padoptLeader s m.src)
           [Msg.mk .appResp id m.src s.term false s.commit
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole
  exact ownRaftGhost_step_stale γ id s m (Or.inl Hty) Hfid Hterm Hrole

/-- (2026-10-19, D21 M3) A follower's rejection of a leader's append, in a cluster with a non-empty
bootstrap log, is of an index past the bootstrap log (both logs hold it, and the follower's commit
index is at least its length), with a hint at least `1` (the walk stops at the bootstrap log's
first entry, of term `1`, at most the leader's term at the index) and at most the index. -/
theorem ownLogGhost_reject_ok (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64)
    (m : Msg) (hint : w64) (Hty : m.ty = .app)
    (Hle : uint.Z s.commit ≤ uint.Z m.index)
    (Hnm : ¬ PlogMatches s.base s.log (entryID.mk m.logterm m.index))
    (Hh : RejHintOk s.base s.log m.index m.logterm hint) :
    ⊢ isMessage (GF := GF) γ m -∗ ownLogGhost γ id s kl -∗
      ⌜γ.reBoot ≠ [] → (γ.reBoot.length : Int) < uint.Z m.index ∧ 1 ≤ uint.Z hint ∧
        uint.Z hint ≤ uint.Z m.index⌝ ∗ ownLogGhost γ id s kl := by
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
  icases Hlg with ⟨%γm, %terms, %γa, %acks, %fp, %γc, %camps, %γl, %vlogs, %γw, %wins, H⟩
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
  · ipureintro
    intro Hne
    have Hbl : 1 ≤ (γ.reBoot.length : Int) := by
      have := List.length_pos_iff.mpr Hne; omega
    have Hlok2 := Hlog_ok.2.1
    have Hlok3 := Hlog_ok.2.2
    -- past the bootstrap log: at its last index both logs hold the boot entry
    have Hpast : (γ.reBoot.length : Int) < uint.Z m.index := by
      refine Int.lt_of_not_ge fun Hge => Hnm ?_
      have Hidx : uint.Z m.index = (γ.reBoot.length : Int) := by omega
      unfold PlogMatches
      simp only
      have Hfi : uint.Z s.base.index' ≤ uint.Z m.index := by omega
      rw [← full_term_at _ _ _ _ Hf Hfi]
      have HrgL2 := HrgL.2
      rw [← HlenL] at HrgL2
      unfold plogLastIndexZ at HrgL2; rw [base0_index] at HrgL2
      have HlF : uint.Z m.index ≤ ((fp ++ s.log).length : Int) := by
        have h2 := Hlok3
        rw [← HlenF] at h2; unfold plogLastIndexZ at h2; rw [base0_index] at h2; omega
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
  iexists γm, terms, γa, acks, fp, γc, camps, γl, vlogs, γw, wins
  iframe % # ∗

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
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_reject_ok γ id s kl m hint Hty Hle Hnm Hh $$ Hm Hlg with ⟨%Hrok, Hlg⟩
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]; simp only [padoptLeader]
    iapply outbox_snoc $$ Hout
    iapply isMessage_appResp_rej _ _ _ _ _ _ _ _ Hrok
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id s _ kl (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; exact absurd h Hrole) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · wg_mono

/-! ### An acknowledged index is within a leader's log (2026-10-16, stage R8a) -/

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
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · rw [← leaderWit_leader γ id s Hrole]; iexact Hlead
  ihave Hres : iprop(⌜uint.Z i ≤ plogLastIndexZ s.base s.log⌝ ∗ ownLogGhost γ id s kl) $$ [Hlg]
  · unfold ackIn
    icases Ha with (%H0 | ⟨%ldr, %bL, %l, #Hp, %Hil⟩)
    · iframe Hlg; ipureintro
      have := uint_Z_nonneg s.base.index'; unfold plogLastIndexZ; omega
    · icases ownLogGhost_prefix_within γ id s kl ldr bL l Hrole $$ Hl Hp Hlg with ⟨%Hw, Hlg⟩
      iframe Hlg; ipureintro
      have := uint_Z_lt i; omega
  icases Hres with ⟨%Hle, Hlg⟩
  isplitr
  · ipureintro; exact Hle
  iapply ownRaftGhost_intro γ id s γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags Hout Htally Hlead Hlg [] [] Hvrecs [] Hlcm Hrd Hwg
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok

/-- (2026-10-19, D21 M3) A node's term at index `1`, if its log has one, is the bootstrap log's
first entry's, `1`, once the bootstrap log is non-empty. -/
theorem ownLogGhost_term1 (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) :
    ⊢ ownLogGhost (GF := GF) γ id s kl -∗
      ⌜γ.reBoot ≠ [] → ∀ t0, plogTermAt s.base s.log (W64 1) = some t0 → uint.Z t0 ≤ 1⌝ ∗
      ownLogGhost γ id s kl := by
  iintro Hlg
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %γa, %acks, %fp, %γc, %camps, %γl, %vlogs, %γw, %wins, H⟩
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
  iexists γm, terms, γa, acks, fp, γc, camps, γl, vlogs, γw, wins
  iframe % # ∗

theorem ownRaftGhost_term1 (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      ⌜γ.reBoot ≠ [] → ∀ t0, plogTermAt s.base s.log (W64 1) = some t0 → uint.Z t0 ≤ 1⌝ ∗
      ownRaftGhost γ id s md := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_term1 γ id s kl $$ Hlg with ⟨%Ht1, Hlg⟩
  isplitr
  · ipureintro; exact Ht1
  iapply ownRaftGhost_intro γ id s γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags Hout Htally Hlead Hlg [] [] Hvrecs [] Hlcm Hrd Hwg
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok

/-- (2026-10-19, D21 M3) With a non-empty bootstrap log a leader's last index is at least `2`:
its campaign log holds the bootstrap log (`isCamp_boot`) and is a strict prefix of its full log
(`campOwn`). -/
theorem ownLogGhost_leader_last (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) :
    ⊢ ownLogGhost (GF := GF) γ id s kl -∗
      ⌜s.role = .leader → γ.reBoot ≠ [] → 2 ≤ plogLastIndexZ s.base s.log⌝ ∗
      ownLogGhost γ id s kl := by
  iintro Hlg
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %γa, %acks, %fp, %γc, %camps, %γl, %vlogs, %γw, %wins, H⟩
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
  iexists γm, terms, γa, acks, fp, γc, camps, γl, vlogs, γw, wins
  iframe % # ∗

theorem ownRaftGhost_leader_last (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      ⌜s.role = .leader → γ.reBoot ≠ [] → 2 ≤ plogLastIndexZ s.base s.log⌝ ∗
      ownRaftGhost γ id s md := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_leader_last γ id s kl $$ Hlg with ⟨%Ht1, Hlg⟩
  isplitr
  · ipureintro; exact Ht1
  iapply ownRaftGhost_intro γ id s γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags Hout Htally Hlead Hlg [] [] Hvrecs [] Hlcm Hrd Hwg
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok

/-! ### Read-index: a node of term `T` dooms no record of `T` (2026-10-13) -/

theorem ownLogGhost_ack_le (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64) (t i : w64) :
    ⊢ ownLogGhost (GF := GF) γ v s kl -∗ ackEv γ v t i -∗ ⌜uint.Z t ≤ uint.Z s.term⌝ := by
  unfold ownLogGhost ownEvs ackEv
  iintro ⟨%γm, %terms, %γa, %acks, %fp, %γc, %camps, %γl, %vlogs, %γw, %wins, H⟩ ⟨%γe', %L, %HL, #Hlb⟩
  iNamed H
  icases Hevs with ⟨%γe, %evs, %Hγe, Ha, %Hevs⟩
  obtain ⟨Hγe', Hin, -⟩ := HL
  rw [Hγe] at Hγe'; cases Hγe'
  icases mono_list_auth_lb_valid $$ Ha Hlb with %Hp
  ipureintro
  have := Hevs.2.1 _ (Hp.2.subset Hin)
  simpa [aevTerm] using this

theorem ownLogGhost_not_doomed (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64)
    (r : RqRec) :
    ⊢ ownLogGhost (GF := GF) γ v s kl -∗ rqRecOk γ s.term r -∗
      ⌜∀ t' q, r.2 = some (t', q) → v ∉ q⌝ := by
  iintro Hown #Hr
  rcases h : r.2 with _ | ⟨t', q⟩ <;> simp only [rqRecOk, h]
  · ipureintro; intro t' q h'; cases h'
  · unfold doomed
    icases Hr with ⟨%n, %G, %a, %c, %q', %Hpq, -, #HU, -⟩
    by_cases hv : v ∈ q
    · ihave ⟨%t'', %i'', %Hti, #Ha⟩ := HU $$ %v %hv
      unfold isAcked ackReg
      icases Ha with (%H0 | ⟨-, #Hev⟩ | ⟨%Hw, -⟩)
      · exfalso; have := Hti.2; omega
      · ihave %Hle := ownLogGhost_ack_le γ v s kl t'' i'' $$ Hown Hev
        exfalso; have := Hti.1; omega
      · ihave %Hnw := ownLogGhost_not_wit γ v s kl $$ Hown
        exact absurd Hw Hnw
    · ipureintro
      intro t'' q' hh
      cases hh
      exact hv

theorem ownLogGhost_not_doomed_list (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64)
    (recs : List RqRec) :
    ⊢ ownLogGhost (GF := GF) γ v s kl -∗ ([∗list] r ∈ recs, rqRecOk γ s.term r) -∗
      ⌜∀ r ∈ recs, ∀ t' q, r.2 = some (t', q) → v ∉ q⌝ := by
  induction recs with
  | nil => iintro _ _; ipureintro; intro r hr; cases hr
  | cons r rs ih =>
    iintro Hown Hl
    icases (BigSepL.bigSepL_cons).1 $$ Hl with ⟨#Hr, #Hrs⟩
    ihave %H1 := ownLogGhost_not_doomed γ v s kl r $$ Hown Hr
    ihave %H2 := ih $$ Hown Hrs
    ipureintro
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | h
    · exact H1
    · exact H2 r' h

/-- A heartbeat's position, acknowledged by a node of the heartbeat's term. -/
theorem ownLogGhost_hbAck (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64)
    (q : Nat) (recs : List RqRec) (hq : q ≤ recs.length) :
    ⊢ ownLogGhost (GF := GF) γ v s kl -∗ ([∗list] r ∈ recs, rqRecOk γ s.term r) -∗
      ⌜HbAckOk v q recs⌝ := by
  iintro Hown Hl
  ihave %H := ownLogGhost_not_doomed_list γ v s kl recs $$ Hown Hl
  ipureintro
  exact ⟨hq, fun r hr => H r (List.mem_of_mem_take hr)⟩

/-- A heartbeat's read-index part, at a node of its term, gives its response's. -/
theorem ownLogGhost_hbResp (γ : RaftNames) (v : w64) (s : PState) (kl : Option w64)
    (L : w64) (ctx : List w8) :
    ⊢ ownLogGhost (GF := GF) γ v s kl -∗
      (⌜ctx = []⌝ ∨ ∃ (q : w64) (recs : List RqRec),
         ⌜ctx = u64Le q ∧ uint.nat q ≤ recs.length⌝ ∗ rqLb γ L s.term recs ∗
         [∗list] r ∈ recs, rqRecOk γ s.term r) -∗
      (⌜ctx = []⌝ ∨ ∃ (q : w64) (recs : List RqRec),
         ⌜ctx = u64Le q ∧ HbAckOk v (uint.nat q) recs⌝ ∗ rqLb γ L s.term recs) := by
  iintro Hown (%H0 | ⟨%q, %recs, %Hq, #Hlb, #Hrs⟩)
  · ileft; ipureintro; exact H0
  · ihave %Hack := ownLogGhost_hbAck γ v s kl (uint.nat q) recs Hq.2 $$ Hown Hrs
    iright
    iexists q, recs
    iframe Hlb
    ipureintro; exact ⟨Hq.1, Hack⟩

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
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs
           { padoptLeader s m.src with commit := plogCommitTo s.commit m.commit }
           [{ Msg.plain .heartbeatResp id m.src s.term false with ctx := m.ctx }]) md := by
  intro Hty Hto Hterm Hfid Hrole Hcm
  iintro #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases isMessage_heartbeat_inv γ m Hty $$ Hm with
    ⟨-, ⟨%Fl, #Hfl, #Hmc, #Hmcm⟩, ⟨%i, %Hi, #Hack⟩, %Hfnz, #Hctx⟩
  rw [Hto, Hterm] at *
  ihave #Hagree := ownLogGhost_ack_agree γ id s kl i $$ Hlg Hack
  ihave ⟨%Hok, #Hrecs⟩ := ownLogGhost_recs $$ Hlg
  ihave #Hctx' := ownLogGhost_hbResp γ id s kl m.src m.ctx $$ Hlg Hctx
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]; simp only [padoptLeader]
    iapply outbox_snoc $$ Hout
    unfold isMessage
    simp only [Msg.plain]
    iexact Hctx'
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono' γ id s _ kl kl (by rfl) (by rfl) (by intro h; cases h)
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
    · iapply matchedOk_nonleader γ _ (by intro h; cases h)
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
  · wg_mono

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
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    uint.Z s.commit ≤ uint.Z m.index →
    plogMaybeAppend s.base s.log
      (entryID.mk m.logterm m.index) m.entries
      = some (lastnewi, es') →
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs
           { padoptLeader s m.src with
               log := es',
               commit := plogCommitTo s.commit
                           (if uint.Z m.commit < uint.Z lastnewi
                            then m.commit else lastnewi) }
           [Msg.mk .appResp id m.src s.term false lastnewi
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole Hcidx Happ
  iintro #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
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
      icases Ha with ⟨%Hil, %ldr, %bL0, %l0, #Hp0, %Hs0, %fp0, #Hpf0⟩
      unfold ackAgree
      isplitr
      · ipureintro
        rw [Hes', plog_cut_last _ _ _ _ ⟨by omega, Hend⟩, List.length_drop]
        omega
      iexists ldr, bL0, l0
      isplitr
      · iexact Hp0
      isplitr
      · ipureintro
        refine ⟨Hs0.1, Hs0.2.trans ?_⟩
        rw [Hes', plog_cut_keep _ _ _ _ _ ⟨by omega, Hend⟩ Hlt]
      · iexists fp0; iexact Hpf0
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
  iunfold isLeader at Hl
  icases Hl with ⟨%qw, #Hwin⟩
  ihave %Hex := vote_excl γ id s γv voted m.src qw Hname Hhist $$ Hvoted Hwin
  ihave Hlg := ownLogGhost_learn γ id s kl m.src qw Hrole $$ Hwin %Hex Hlg
  have HlastZ : uint.Z lastnewi < 2 ^ 64 := uint_Z_lt lastnewi
  ihave Hlg := ownLogGhost_upd γ id s
      { padoptLeader s m.src with
          log := es',
          commit := plogCommitTo s.commit
            (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) }
      (some m.src) (some m.src)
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
  · iapply matchedOk_nonleader γ _ (by intro h; cases h)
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
    iexists fp
    isplitr
    · ipureintro
      refine ⟨⟨Hf, Hwl', ?_⟩, fun Hr => absurd rfl Hr⟩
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
  imod ownLogGhost_ack γ id
      { padoptLeader s m.src with
          log := es',
          commit := plogCommitTo s.commit
            (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) }
      (some m.src) lastnewi (by simp [padoptLeader]) (by intro h; simp [padoptLeader] at h)
      $$ [] [] Hlg with ⟨Hlg, #Hack⟩
  · unfold ackOk
    iintro %_
    simp only [padoptLeader]
    unfold ackAgree
    isplitr
    · ipureintro; exact Hlast'
    iexists m.src, bL, l'
    isplitr
    · iexact Hp'
    isplitr
    · ipureintro
      obtain ⟨Heq, Hs⟩ := Hagree lastnewi (by omega) (by omega)
      exact ⟨Hs, Heq.symm⟩
    · iexists fpL; iexact Hpf'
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
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted (some m.src) Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]; simp only [padoptLeader]
    iapply outbox_snoc $$ Hout
    iapply isMessage_appResp $$ Hack
    -- `lastnewi` is within the leader's log: the batch's last entry is there (stage R8a)
    unfold ackIn; iright
    iexists m.src, bL, l'
    iframe Hp'
    ipureintro
    obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp (Hagree lastnewi (by omega) (by omega)).2
    exact (plogTermAt_some_range _ _ _ _ Hx).2
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id
      { padoptLeader s m.src with
          log := es',
          commit := plogCommitTo s.commit
            (if uint.Z m.commit < uint.Z lastnewi then m.commit else lastnewi) } _ (some m.src)
      (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · wg_mono

/-- Freezing a batch of stamped entries into the leader's term log: their indices are
past everything in it (`leadLogOwn`'s bound) and do not wrap. Each is frozen with the
predecessor term `ptf k`. -/
theorem term_log_insert_stamped (γt : GName) (M : GMap w64 (EntryM × w64)) (T σ : w64)
    (L : Int) (ents : List EntryM) (ptf : Nat → w64) :
    0 ≤ L → L + (ents.length : Int) < 2 ^ 64 →
    (∀ i, (M !! i).isSome → uint.Z i ≤ L) →
    ⊢ ghostMapAuth (GF := GF) γt 1 M -∗ ([∗map] i ↦ e ∈ M, i ↪[γt]□ e) ==∗
      ∃ M' : GMap w64 (EntryM × w64),
        ghostMapAuth γt 1 M' ∗ ([∗map] i ↦ e ∈ M', i ↪[γt]□ e) ∗
        ⌜∀ i, (M' !! i).isSome → uint.Z i ≤ L + (ents.length : Int)⌝ ∗
        [∗list] k ↦ e ∈ ents.mapIdx (stampS T σ (W64 L)),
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
    have Hidx : uint.Z (stampS T σ (W64 L) ents.length x).Index' = L + 1 + ents.length := by
      simp only [stampS]; exact stamp_index_eq L ents.length HL (by omega)
    have Hfresh : M' !! (stampS T σ (W64 L) ents.length x).Index' = none := by
      cases Hm : M' !! (stampS T σ (W64 L) ents.length x).Index' with
      | none => rfl
      | some _ =>
        have := Hdom' _ (by rw [Hm]; rfl)
        omega
    imod ghost_map_insert_persist _ ((stampS T σ (W64 L) ents.length x), ptf ents.length) Hfresh $$ Hauth
      with ⟨Hauth, #Hnew⟩
    imodintro
    iexists M'.insert (stampS T σ (W64 L) ents.length x).Index' ((stampS T σ (W64 L) ents.length x), ptf ents.length)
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
      by_cases Hie : i = (stampS T σ (W64 L) ents.length x).Index'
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
    (Hf : ∀ k e, ∃ t i st, f k e = { e with Term' := t, Index' := i, Subterm' := st }) :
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
    obtain ⟨t, i, st, Hfe⟩ := Hf 0 e
    rw [Hfe]
    imod propData_stampTk γ e t i st $$ He Ht with #He'
    imod ih (fun k => f (k + 1)) (fun k e => Hf (k + 1) e) $$ Hes Hts with #Hes'
    imodintro
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (e : EntryM) => entData (GF := GF) γ e)).2
    iframe He' Hes'

private theorem entData_mapIdx_stamp (γ : RaftNames) (t σ L : w64) (ents : List EntryM) :
    ⊢ ([∗list] e ∈ ents, propData (GF := GF) γ e) -∗ ([∗list] e ∈ ents, entTk γ e) ==∗
      [∗list] x ∈ ents.mapIdx (stampS t σ L), entData γ x :=
  entData_mapIdx_stampF γ ents (stampS t σ L) (fun k e => ⟨t, L + W64 1 + W64 k, σ, rfl⟩)

/-- `Step.propose`: the stamped entries go into the leader's term log
(`term_log_insert_stamped`), which gives each its `isEntryR` (the first after the old
last entry, the rest after each other); the self-acknowledgement is the node's own to
allocate. (Rocq's `let s' := pappend s (imap …) in` is inlined.) -/
theorem ownRaftGhost_step_propose (γ : RaftNames) (id : w64) (s : PState)
    (ents : List EntryM) (n : Nat) (σ : w64) :
    s.role = .leader →
    -- (2026-10-19, witness support) the entries are of the leader's current subterm
    σ = s.sub →
    plogLastIndexZ s.base s.log + (ents.length : Int) < 2 ^ 64 →
    -- (2026-10-18, D19b stage 5) the new entries' indices are covered by the receipt `⧖ n`
    plogLastIndexZ s.base s.log + (ents.length : Int) ≤ (n : Int) + γ.reBoot.length →
    ⊢ ⧖ n -∗ ([∗list] e ∈ ents, propData (GF := GF) γ e) -∗ ([∗list] e ∈ ents, entTk γ e) -∗
      ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs (pappend s (ents.mapIdx (stampS s.term σ (plastIndex s))))
          [pselfAck id (pappend s (ents.mapIdx (stampS s.term σ (plastIndex s))))]) md := by
  intro Hrole Hσ Hnw Hrb
  rw [show plastIndex s = W64 (plogLastIndexZ s.base s.log) from rfl]
  generalize HL : plogLastIndexZ s.base s.log = L at Hnw Hrb ⊢
  iintro #Hrcpt #Hed Htk Hown
  imod entData_mapIdx_stamp γ s.term σ (W64 L) ents $$ Hed Htk with #Hnwd
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · unfold leaderWit; rw [Hrole]; iexact Hlead
  iunfold ownLogGhost at Hlg
  icases Hlg with ⟨%γm, %terms, %γa, %acks, %fp, %γc, %camps, %γl, %vlogs, %γw, %wins, H⟩
  iNamed H
  rw [leadLogOwn_leader γ s terms Hrole]
  icases Htlog with ⟨%γt, %M, %l0, %Hγt, Htauth, #Htel, %Hdom, %Hpre, #Hlf⟩
  rw [campOwn_leader γ id s _ Hrole]
  icases Hcown with ⟨%F0, #Hc0, %HF0⟩
  obtain ⟨Hwf, Hbc, Hcl⟩ := Hlog_ok
  obtain ⟨Hfp, Hwl, Htle⟩ := Hfull
  have HL0 : 0 ≤ L := by rw [← HL]; exact plogLastIndexZ_nonneg _ _
  have HLF : plogLastIndexZ base0 (fp ++ s.log) = L := by rw [← HL]; exact full_last_index _ _ _ Hfp
  have Hpt0 : (plogLast s.base s.log).term' = s.term := by
    rw [← full_last s.base fp s.log Hfp]; exact HF0.2.2
  imod term_log_insert_stamped γt M s.term σ L ents (fun _ => s.term) HL0 Hnw (by rw [← HL]; exact Hdom) $$ Htauth Htel with
    ⟨%M', Htauth, #Htel', %Hdom', #Hnew⟩
  ihave #Htl : isTermLog γ id s.term γt s.base l0 $$ []
  · unfold isTermLog
    iexists γm
    isplitr
    · ipureintro; exact Htname
    · iapply BigSepM.bigSepM_lookup (Φ := fun t (x : TermRec) => iprop(t ↪[γm]□ x)) Hγt $$ Htfrags
  have Hnwk : ∀ (k : Nat) (x : EntryM), (ents.mapIdx (stampS s.term σ (W64 L)))[k]? = some x →
      uint.Z x.Index' = L + 1 + k ∧ x.Term' = s.term := by
    intro k x Hk
    rw [List.getElem?_mapIdx] at Hk
    cases Hy : ents[k]? with
    | none => rw [Hy] at Hk; cases Hk
    | some y =>
      rw [Hy] at Hk; cases Hk
      have := (List.getElem?_eq_some_iff.mp Hy).1
      exact ⟨stamp_index_eq L k HL0 (by omega), rfl⟩
  have Hnws : ∀ (k : Nat) (x : EntryM), (ents.mapIdx (stampS s.term σ (W64 L)))[k]? = some x →
      x.Subterm' = σ := by
    intro k x Hk
    rw [List.getElem?_mapIdx] at Hk
    cases Hy : ents[k]? with
    | none => rw [Hy] at Hk; cases Hk
    | some y => rw [Hy] at Hk; cases Hk; rfl
  have Hlen : (ents.mapIdx (stampS s.term σ (W64 L))).length = ents.length := List.length_mapIdx
  generalize Hnwdef : ents.mapIdx (stampS s.term σ (W64 L)) = nw at Hnwk Hnws Hlen ⊢
  -- (2026-10-19, witness support) the entries' items of the leader's subterm list
  imod wOwn_append γ id s nw Hrole (fun k e Hk =>
      ⟨by rw [HL]; exact (Hnwk k e Hk).1, by rw [Hnws k e Hk, Hσ]⟩) $$ Hwg with ⟨Hwg, #Hsubs⟩
  have HlenL : uint.Z s.base.index' + (s.log.length : Int) = L := by rw [← HL]; rfl
  have HbZ := uint_Z_nonneg s.base.index'
  ihave #Hrecs' : logRecs γ s.base (s.log ++ nw) $$ []
  · iapply logRecs_intro
    imodintro
    iintro %k %x Hk
    ipure Hk
    obtain ⟨Hk, Hr⟩ := Hk
    by_cases Hkl : k < s.log.length
    · rw [List.getElem?_append_left Hkl] at Hk
      icases logRecs_elem γ s.base s.log k x Hk Hr $$ Hrecs with ⟨%pt, %Hpt, #Hx⟩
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
      · unfold isEntryR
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
        isplitr
        · iapply (preceipt_mono (GF := GF)
            (show (uint.Z x.Index').toNat - γ.reBoot.length ≤ n by omega))
          iexact Hrcpt
        -- (2026-10-19) its item of the subterm list
        iapply BigSepL.bigSepL_lookup
          (Φ := fun _ (e : EntryM) => iprop(∃ x P, subRec (GF := GF) γ id s.term e.Index' e.Subterm' x P))
          Hk $$ Hsubs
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
  ihave #Hcown' : campOwn γ id (pappend s nw) (fp ++ (pappend s nw).log) $$ []
  · rw [campOwn_leader γ id (pappend s nw) _ Hrole, show (pappend s nw).term = s.term from rfl]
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
  ihave #Hhists' : histsOk γ (pappend s nw) kl (fp ++ (pappend s nw).log) acks $$ []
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
  ihave #Hmatched' : matchedOk γ (pappend s nw) $$ []
  · iapply matchedOk_eq γ s _ (by rfl) (by rfl) (by rfl) $$ Hmatched
  ihave #Hacks_ok' : acksOk γ (pappend s nw) acks $$ []
  · iapply acksOk_leader γ (pappend s nw) acks Hrole
  ihave #Hkl' := klOk_step γ id s (pappend s nw) kl kl (Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩) $$ Hkl
  ihave %Hkls : ⌜kl.isSome⌝ $$ []
  · cases kl with
    | some _ => ipureintro; rfl
    | none =>
      iunfold klOk at Hkl
      icases Hkl with %H
      exact absurd Hrole H
  have Hterms_ok' : TermsOk terms (pappend s nw) := Hterms_ok
  have Hacks_term' : AcksTerm (pappend s nw) acks := Hacks_term
  have Hlacks' : LeadAcksOk (pappend s nw) acks := by
    refine ⟨fun hc => absurd hc (by show s.role ≠ .candidate; rw [Hrole]; decide),
      fun _ i hi => ?_⟩
    have := Hlacks.2 Hrole i hi
    show uint.Z i ≤ plogLastIndexZ s.base (s.log ++ nw)
    unfold plogLastIndexZ at this ⊢
    rw [List.length_append]; push_cast; omega
  have Hcamps_ok' : ∀ T, (camps !! T).isSome → uint.Z T ≤ uint.Z (pappend s nw).term := Hcamps_ok
  have Hwins_ok' : WinsOk wins (pappend s nw) := Hwins_ok
  ihave #Hrecs'' : logRecs γ (pappend s nw).base (pappend s nw).log $$ []
  · rw [show (pappend s nw).base = s.base from rfl, show (pappend s nw).log = s.log ++ nw from rfl]
    iexact Hrecs'
  ihave #Hbase'' : baseOk γ (pappend s nw).base $$ []
  · rw [show (pappend s nw).base = s.base from rfl]; iexact Hbase
  ihave #Hvlogs_ok' : vlogsOk γ (pappend s nw) acks vlogs $$ []
  · rw [show vlogsOk (GF := GF) γ (pappend s nw) acks vlogs = vlogsOk γ s acks vlogs from rfl]
    iexact Hvlogs_ok
  ihave Hevs' : ownEvs γ id (pappend s nw).term acks $$ [Hevs]
  · rw [show (pappend s nw).term = s.term from rfl]; iexact Hevs
  ihave #Hcmt' : isCommitted γ (cprefix fp (pappend s nw)) $$ []
  · rw [show cprefix fp (pappend s nw) = (fp ++ s.log ++ nw).take (uint.Z s.commit).toNat by
        simp only [cprefix, pappend, List.append_assoc]]
    rw [cprefix_app fp s nw (by
      have := Hfp.1
      unfold plogLastIndexZ at Hcl
      rw [List.length_append]; push_cast; omega)]
    iexact Hcmt
  have Hboot' : (γ.reBoot.length : Int) ≤ uint.Z (pappend s nw).commit := Hboot
  ihave Hlg : ownLogGhost γ id (pappend s nw) kl $$ [Hterms Hacks Hcamps Hvlogs Htlog' Hwins Hevs']
  · unfold ownLogGhost
    iexists γm, terms, γa, acks, fp, γc, camps, γl, vlogs, γw, wins
    iframe % # ∗
  -- the self-acknowledgement
  ihave #Hl' : isLeader γ id (pappend s nw).term $$ []
  · rw [show (pappend s nw).term = s.term from rfl]; iexact Hl
  icases ownLogGhost_lead_full γ id (pappend s nw) kl Hrole $$ Hl' Hlg with
    ⟨⟨%fp', #Hp', #Hpf', -⟩, Hlg⟩
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  have HLs' : plogLastIndexZ (pappend s nw).base (pappend s nw).log = L + (ents.length : Int) := by
    show plogLastIndexZ s.base (s.log ++ nw) = _
    unfold plogLastIndexZ at HL ⊢
    rw [List.length_append, Hlen]; push_cast; omega
  have Hpl : uint.Z (plastIndex (pappend s nw)) = L + (ents.length : Int) := by
    unfold plastIndex; rw [HLs', uint_Z_W64 _ (by omega) (by omega)]
  imod ownLogGhost_ack γ id (pappend s nw) kl (plastIndex (pappend s nw))
      (by show s.role ≠ .candidate; rw [Hrole]; decide)
      (fun _ => by rw [Hpl, HLs']; exact Int.le_refl _) $$ [] [] Hlg with
    ⟨Hlg, #Hack⟩
  · unfold ackOk
    iintro %_
    unfold ackAgree
    isplitr
    · ipureintro; show uint.Z (plastIndex (pappend s nw)) ≤ _; rw [Hpl, HLs']; exact Int.le_refl _
    iexists id, (pappend s nw).base, (pappend s nw).log
    isplitr
    · iexact Hp'
    isplitr
    · ipureintro
      refine ⟨plogTermAt_in_range _ _ _ ⟨?_, ?_⟩, rfl⟩
      · show uint.Z s.base.index' ≤ _; rw [Hpl]; omega
      · rw [Hpl, HLs']; exact Int.le_refl _
    · iexists fp'; iexact Hpf'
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
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox, show (pappend s nw).outbox = s.outbox from rfl]
    iapply outbox_snoc $$ Hout
    unfold pselfAck
    iapply isMessage_appResp $$ Hack
    -- the leader's own log after the append (stage R8a)
    unfold ackIn; iright
    iexists id, (pappend s nw).base, (pappend s nw).log
    iframe Hp'
    ipureintro; rw [Hpl, HLs']; exact Int.le_refl _
  · iapply tally_eq γ id s _ (by rfl) (by rfl) $$ Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono γ id (pappend s nw) _ kl (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

/-- `Step.snapStale`: back to follower of `m.src`, acknowledging the commit index --
`Step.appStale`'s update. -/
theorem ownRaftGhost_step_snap_stale (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .snap →
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id
        (psendMsgs (padoptLeader s m.src)
           [Msg.mk .appResp id m.src s.term false s.commit
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole
  exact ownRaftGhost_step_stale γ id s m (Or.inr Hty) Hfid Hterm Hrole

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
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs
           { padoptLeader s m.src with commit := m.index }
           [Msg.mk .appResp id m.src s.term false m.index
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole Hlt Hmt
  iintro #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases isMessage_snap_inv γ m Hty $$ Hm with
    ⟨#Hl, -, ⟨%bL, %l', %fpL, #Hp', %Hidx', #Hpf', #Hmc, #Hmcm, -⟩, %Hfnz⟩
  rw [Hterm]
  iunfold isLeader at Hl
  icases Hl with ⟨%q, #Hwin⟩
  ihave %Hex := vote_excl γ id s γv voted m.src q Hname Hhist $$ Hvoted Hwin
  ihave Hlg := ownLogGhost_learn γ id s kl m.src q Hrole $$ Hwin %Hex Hlg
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
      (some m.src) (some m.src) rfl rfl (by intro h; cases h)
      (by intro _ h; exact absurd h Hrole) (by intro h; cases h) (Int.le_refl _)
      (by show uint.Z s.commit ≤ uint.Z m.index; omega)
      (Or.inl ⟨rfl, rfl, fun h => h, fun h => by cases h⟩) (Or.inr Hle)
      $$ Hlg [] [] []
  · iapply matchedOk_nonleader γ _ (by intro h; cases h)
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
  imod ownLogGhost_ack γ id { padoptLeader s m.src with commit := m.index } (some m.src) m.index
    (by simp [padoptLeader]) (by intro h; simp [padoptLeader] at h)
    $$ [] [] Hlg with ⟨Hlg, #Hack⟩
  · unfold ackOk
    iintro %H
    exfalso; exact absurd H.2 (Int.lt_irrefl _)
  · iintro %fp % ⟨Hf, Hw⟩ #Hfr #Hc
    simp only [padoptLeader] at Hf Hw ⊢
    iapply hist_of_commit γ _ _ _ _ (full_wf _ _ _ Hf Hw)
      (by show uint.Z s.term < uint.Z s.term + 1; omega) $$ [] Hc
    iapply logRecs_full γ s.base fp s.log Hf $$ Hfr Hrecs
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted (some m.src) Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]; simp only [padoptLeader]
    iapply outbox_snoc $$ Hout
    iapply isMessage_appResp $$ Hack
    -- the snapshot's index is in the leader's log (stage R8a)
    unfold ackIn; iright
    iexists m.src, bL, l'
    iframe Hp'
    ipureintro; exact (plogTermAt_some_range _ _ _ _ Hidx').2
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id { padoptLeader s m.src with commit := m.index } _ (some m.src)
      (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · wg_mono

/-- A snapshot message shows its prefix (2026-10-14, reconfiguration stage B8): some prefix of
the full log, recorded (`logRecs`), ends at the snapshot's entry id -- the sender's committed
prefix up to it (its leader prefix, `isMessage_snap_inv`, taken to the index). This is the
prefix a receiver's restore takes (`StepR.snapRestore`'s `fp'`, which records make unique). -/
theorem isMessage_snap_prefix (γ : RaftNames) (m : Msg) (Hty : m.ty = .snap) :
    ⊢ isMessage (GF := GF) γ m -∗
      ∃ fp, ⌜FullOk (entryID.mk m.logterm m.index) fp⌝ ∗ logRecs γ base0 fp := by
  iintro #Hm
  icases isMessage_snap_inv γ m Hty $$ Hm with
    ⟨-, -, ⟨%bL, %l', %fpL, #Hp', %Hidx', #Hpf', -, -⟩, -⟩
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  icases leadFull_wf γ m.term (fpL ++ l') $$ HLf with ⟨%HwLf, #HrLf⟩
  icases lpfull_fp $$ Hpf' with ⟨-, %HfL⟩
  have HbL := (plogTermAt_some_range _ _ _ _ Hidx').1
  have HLidx : plogTermAt base0 (fpL ++ l') m.index = some m.logterm := by
    rw [full_term_at bL fpL l' m.index HfL.1 HbL]; exact Hidx'
  iexists (fpL ++ l').take (uint.Z m.index).toNat
  isplitr
  · ipureintro; exact FullOk_take _ _ _ HwLf.1 HLidx
  iapply logRecs_take $$ HrLf

/-- (2026-10-20, witness support) The snapshot's prefix, with its subterm prefixes at the
snapshot's index (in the dynamic mode). -/
theorem isMessage_snap_entWit (γ : RaftNames) (m : Msg) (Hty : m.ty = .snap) :
    ⊢ isMessage (GF := GF) γ m -∗
      ∃ fp, ⌜FullOk (entryID.mk m.logterm m.index) fp⌝ ∗ logRecs γ base0 fp ∗
        dynOn γ (entWit γ fp m.index) := by
  iintro #Hm
  icases isMessage_snap_inv γ m Hty $$ Hm with
    ⟨-, -, ⟨%bL, %l', %fpL, #Hp', %Hidx', #Hpf', -, -, #Hew⟩, -⟩
  ihave #HLf := leadFull_intro $$ Hp' Hpf'
  icases leadFull_wf γ m.term (fpL ++ l') $$ HLf with ⟨%HwLf, #HrLf⟩
  icases lpfull_fp $$ Hpf' with ⟨-, %HfL⟩
  have HbL := (plogTermAt_some_range _ _ _ _ Hidx').1
  have HLidx : plogTermAt base0 (fpL ++ l') m.index = some m.logterm := by
    rw [full_term_at bL fpL l' m.index HfL.1 HbL]; exact Hidx'
  iexists (fpL ++ l').take (uint.Z m.index).toNat
  isplitr
  · ipureintro; exact FullOk_take _ _ _ HwLf.1 HLidx
  isplitr
  · iapply logRecs_take $$ HrLf
  iexact Hew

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
    m.src ≠ id →
    m.term = s.term →
    s.role ≠ .leader →
    uint.Z s.commit < uint.Z m.index →
    ¬ PlogMatches s.base s.log
        (entryID.mk m.logterm m.index) →
    ⊢ isMessage (GF := GF) γ m -∗
      ownRaftGhost γ id s md ==∗
      ownRaftGhost γ id
        (psendMsgs
           { padoptLeader s m.src with
               base := entryID.mk m.logterm m.index,
               log := [],
               commit := m.index }
           [Msg.mk .appResp id m.src s.term false m.index
              (W64 0) (W64 0) (W64 0) []]) md := by
  intro Hty Hfid Hterm Hrole Hlt Hnm
  iintro #Hm Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases isMessage_snap_inv γ m Hty $$ Hm with
    ⟨#Hl, #Hmeta, ⟨%bL, %l', %fpL, #Hp', %Hidx', #Hpf', #Hmc, #Hmcm, -⟩, %Hfnz⟩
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
  iunfold isLeader at Hl
  icases Hl with ⟨%q, #Hwin⟩
  ihave %Hex := vote_excl γ id s γv voted m.src q Hname Hhist $$ Hvoted Hwin
  ihave Hlg := ownLogGhost_learn γ id s kl m.src q Hrole $$ Hwin %Hex Hlg
  have Hbase_le : uint.Z s.base.index' ≤ uint.Z m.index := by omega
  ihave Hlg := ownLogGhost_upd γ id s
      { padoptLeader s m.src with
          base := entryID.mk m.logterm m.index, log := [], commit := m.index }
      (some m.src) (some m.src)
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
  · iapply matchedOk_nonleader γ _ (by intro h; cases h)
  · unfold baseOk; iright; iexact Hmeta
  · iintro %fp %Hf3 #Hfr #Hc -
    obtain ⟨Hf, Hw, Htle⟩ := Hf3
    iexists (fpL ++ l').take (uint.Z m.index).toNat
    isplitr
    · ipureintro
      refine ⟨⟨Hfp', fun k e Hk => by simp at Hk, ?_⟩, fun Hr => absurd rfl Hr⟩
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
  imod ownLogGhost_ack γ id
      { padoptLeader s m.src with
          base := entryID.mk m.logterm m.index, log := [], commit := m.index }
      (some m.src) m.index (by simp [padoptLeader]) (by intro h; simp [padoptLeader] at h)
      $$ [] [] Hlg with ⟨Hlg, #Hack⟩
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
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted (some m.src) Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]; simp only [padoptLeader]
    iapply outbox_snoc $$ Hout
    iapply isMessage_appResp $$ Hack
    -- the snapshot's index is in the leader's log (stage R8a)
    unfold ackIn; iright
    iexists m.src, bL, l'
    iframe Hp'
    ipureintro; exact (plogTermAt_some_range _ _ _ _ Hidx').2
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id
      { padoptLeader s m.src with
          base := entryID.mk m.logterm m.index, log := [], commit := m.index } _ (some m.src)
      (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rfl) (by exact fun h => h)
      $$ Hlg
  · ipureintro; intro _; exact Hfid
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · wg_mono

/-! ### The refinement obligation -/

/-! ### Read-index rules (2026-10-13) -/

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
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases rdOwn_drain γ id s o' out Hp $$ Hrd with ⟨Hrd, Hcr, Htk⟩
  imodintro
  iframe Hcr Htk
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · iapply BigSepL.bigSepL_forall_elim
    iintro %k %x %Hk
    obtain ⟨j, Hj⟩ := List.mem_iff_getElem?.mp (Hsub.subset (List.mem_of_getElem? Hk))
    iapply BigSepL.bigSepL_lookup (Φ := fun _ m => isMessage (GF := GF) γ m) Hj $$ Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono γ id s _ kl (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · wg_mono

/-- A step that changes only the outbox (growing by `ms`) and the read state: the read
ghost state is updated by `Hupd`, which may consult the log ghost state. -/
theorem ownRaftGhost_rd (γ : RaftNames) (id : w64) (s s' : PState) (ms : List Msg)
    (Hs' : s' = { s with outbox := s.outbox ++ ms, rd := s'.rd }) :
    ⊢ ([∗list] m ∈ ms, isMessage (GF := GF) γ m) -∗ ownRaftGhost γ id s md -∗
      (∀ kl, ownLogGhost γ id s kl -∗ rdOwn γ id s ={⊤ \ ↑raftRegN}=∗
        ownLogGhost γ id s kl ∗ rdOwn γ id s') ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id s' md := by
  generalize Hr : s'.rd = rd' at Hs'
  subst Hs'
  iintro #Hms Hown Hupd
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imod Hupd $$ Hlg Hrd with ⟨Hlg, Hrd⟩
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [show ({ s with outbox := s.outbox ++ ms, rd := rd' } : PState).outbox = s.outbox ++ ms
      from rfl]
    iapply outbox_app $$ Hout Hms
  · iapply tally_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with outbox := s.outbox ++ ms, rd := rd' } kl rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · wg_mono

theorem isMessage_readIndex_tr (γ : RaftNames) (m m' : Msg) :
    m.ty = .readIndex → m'.ty = .readIndex → m'.entries = m.entries →
    ⊢ isMessage (GF := GF) γ m -∗ isMessage γ m' := by
  intro H H' He
  unfold isMessage; rw [H, H', He]; iintro H; iexact H

theorem ownRaftGhost_step_read_fwd (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .readIndex → s.role ≠ .leader → s.lead ≠ W64 0 →
    ⊢ isMessage (GF := GF) γ m -∗ rdCred γ 1 -∗ ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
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
  iintro %kl Hlg Hrd
  iframe Hlg
  imodintro
  iapply rdOwn_update γ id s _ [] [] _ (by rfl) (by rfl) (by rfl) (by simp) (by simp) (by rfl)
    (by simp [Hty]) $$ Hrd [] [] [Hcr]
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · rw [List.length_nil, rdCount_singleton, ite_eq_left Hty]; iexact Hcr

theorem ownRaftGhost_step_read_pend (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (pm : MessageM) :
    m.ty = .readIndex → s.role = .leader →
    ⊢ isMessage (GF := GF) γ m -∗ rdCred γ 1 -∗ ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id ({ s with rd := { s.rd with pend := s.rd.pend ++ [(pm, m.entries)] } }) md := by
  intro Hty Hrole
  iintro #Hm Hcr Hown
  iapply ownRaftGhost_rd γ id s _ [] (by cases s; simp) $$ [] Hown
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  iintro %kl Hlg Hrd
  iframe Hlg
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

/-- A request arriving at the leader, read at its commit index (its record `((c, commit),
d)`, `rqRecOk`): appended to the term's registry with its credit (which bounds the new
position), queued, and acknowledged by the leader itself, which is in no doom quorum of
its own term (`ownLogGhost_not_doomed_list`). -/
theorem rdOwn_arrive (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (q : ReadReq)
    (e : EntryM) (c : List w8) (d : Option (w64 × GSet w64)) :
    s.role = .leader → q.index = s.commit → q.ents = [e] →
    ⊢ ownLogGhost (GF := GF) γ id s kl -∗ rdOwn γ id s -∗ ⌜e.Data' = c⌝ -∗
      rqRecOk γ s.term ((c, s.commit), d) -∗ rdCred γ 1 ={⊤ \ ↑raftRegN}=∗
      ownLogGhost γ id s kl ∗
      rdOwn γ id { s with rd := { s.rd with ro := readonlyArrive s.rd.ro id q } } := by
  intro Hr Hqi Hqe
  iintro Hlg Hrd #Hpd #Hrec Hc1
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
  ihave %Hnd := ownLogGhost_not_doomed_list γ id s kl (recs ++ [((c, s.commit), d)]) $$ Hlg Hrs'
  imod monoListAuthOwn_update_app [((c, s.commit), d)] $$ Hauth with ⟨Hauth, -⟩
  imodintro
  iframe Hlg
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

/-- `ownRaftGhost_rd`, with a resource `R` taken out of the update. -/
theorem ownRaftGhost_rdR (γ : RaftNames) (id : w64) (s s' : PState) (ms : List Msg)
    (R : IProp GF) (Hs' : s' = { s with outbox := s.outbox ++ ms, rd := s'.rd }) :
    ⊢ ([∗list] m ∈ ms, isMessage (GF := GF) γ m) -∗ ownRaftGhost γ id s md -∗
      (∀ kl, ownLogGhost γ id s kl -∗ rdOwn γ id s ={⊤ \ ↑raftRegN}=∗
        ownLogGhost γ id s kl ∗ rdOwn γ id s' ∗ R) ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id s' md ∗ R := by
  generalize Hr : s'.rd = rd' at Hs'
  subst Hs'
  iintro #Hms Hown Hupd
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imod Hupd $$ Hlg Hrd with ⟨Hlg, Hrd, HR⟩
  imodintro
  iframe HR
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [show ({ s with outbox := s.outbox ++ ms, rd := rd' } : PState).outbox = s.outbox ++ ms
      from rfl]
    iapply outbox_app $$ Hout Hms
  · iapply tally_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with outbox := s.outbox ++ ms, rd := rd' } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with outbox := s.outbox ++ ms, rd := rd' } kl rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · wg_mono

/-- A request with its facts and credit arriving at the leader whose commit index is at an
entry of its term. -/
theorem ownRaftGhost_arrive (γ : RaftNames) (id : w64) (t : PState) (src : w64)
    (ents : List EntryM) (t' : PState) :
    t.role = .leader → plogTermAt t.base t.log t.commit = some t.term →
    t' = { t with rd := { t.rd with ro := readonlyArrive t.rd.ro id ⟨t.commit, src, ents⟩ } } →
    ⊢ ownRaftGhost (GF := GF) γ id t md -∗
      (∃ e c Lc, ⌜ents = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) -∗ rdCred γ 1 ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id t' md := by
  intro Hr Hct Ht'
  subst Ht'
  iintro Hown ⟨%e, %c, %Lc, %He, #Hpd, #Hrq⟩ Hc1
  imod ownRaftGhost_read_arrive γ id t c Lc Hr Hct $$ Hown Hrq with ⟨Hown, %d, #Hrec⟩
  iapply ownRaftGhost_rd γ id t _ [] (by cases t; simp) $$ [] Hown
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  iintro %kl Hlg Hrd
  iapply rdOwn_arrive γ id t kl ⟨t.commit, src, ents⟩ e c d Hr rfl He $$ Hlg Hrd Hpd Hrec Hc1

theorem ownRaftGhost_step_read_arrive (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    m.ty = .readIndex → s.role = .leader →
    plogTermAt s.base s.log s.commit = some s.term →
    ⊢ isMessage (GF := GF) γ m -∗ rdCred γ 1 -∗ ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id ({ s with rd := { s.rd with
        ro := readonlyArrive s.rd.ro id ⟨s.commit, m.src, m.entries⟩ } }) md := by
  intro Hty Hrole Hct
  iintro #Hm Hcr Hown
  iunfold isMessage at Hm
  rw [Hty]
  iapply ownRaftGhost_arrive γ id s m.src m.entries _ Hrole Hct (by rfl) $$ Hown Hm Hcr

theorem ownRaftGhost_step_read_release (γ : RaftNames) (id : w64) (s : PState) :
    s.role = .leader → plogTermAt s.base s.log s.commit = some s.term →
    ⊢ ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id ({ s with rd := { s.rd with
        pend := []
        ro := readonlyRelease s.rd.ro id s.commit s.rd.pend } }) md := by
  intro Hrole Hct
  iintro Hown
  imod ownRaftGhost_rdR γ id s ({ s with rd := { s.rd with pend := [] } }) []
    (iprop(([∗list] p ∈ s.rd.pend, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗
      readReq γ c Lc) ∗ rdCred γ s.rd.pend.length)) (by cases s; simp) $$ [] Hown [] with
    ⟨Hown, Hps, Hcr⟩
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · iintro %kl Hlg Hrd
    iframe Hlg
    imodintro
    iapply rdOwn_takePend $$ Hrd
  -- the pending requests arrive one by one
  have key : ∀ (l : List (MessageM × List EntryM)) (r : ReadOnly),
      ⊢ ownRaftGhost (GF := GF) γ id ({ s with rd := { s.rd with pend := [], ro := r } }) md -∗
        ([∗list] p ∈ l, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) -∗
        rdCred γ l.length ={⊤ \ ↑raftRegN}=∗
        ownRaftGhost γ id ({ s with rd := { s.rd with
          pend := []
          ro := l.foldl (fun r p => readonlyArrive r id ⟨s.commit, p.1.From', p.2⟩) r } }) md := by
    intro l
    induction l with
    | nil =>
      intro r
      iintro Hown - -
      rw [List.foldl_nil]
      imodintro; iexact Hown
    | cons p l ih =>
      intro r
      iintro Hown Hps Hcr
      icases (BigSepL.bigSepL_cons).1 $$ Hps with ⟨Hp, Hps⟩
      rw [List.length_cons]
      icases (rdCred_split γ l.length 1).1 $$ Hcr with ⟨Hcr, Hc1⟩
      imod ownRaftGhost_arrive γ id ({ s with rd := { s.rd with pend := [], ro := r } })
        p.1.From' p.2 ({ s with rd := { s.rd with
          pend := []
          ro := readonlyArrive r id ⟨s.commit, p.1.From', p.2⟩ } })
        Hrole Hct (by rfl) $$ Hown Hp Hc1 with Hown
      rw [List.foldl_cons]
      iapply ih $$ Hown Hps Hcr
  unfold readonlyRelease
  iapply key s.rd.pend s.rd.ro $$ [Hown] Hps Hcr
  iexact Hown

theorem HbAckOk_prefix (v : w64) (k : Nat) (recs0 recs : List RqRec) :
    recs0 <+: recs → HbAckOk v k recs0 → HbAckOk v k recs := by
  intro ⟨more, h⟩ hk
  subst h
  exact HbAckOk_app v k recs0 more hk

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

/-- An acknowledgement of position `q` by `src` (a heartbeat response's, `HbAckOk` of a
prefix of the term's registry), then the requests up to a position `N` a quorum
acknowledged confirmed: each of their records is not doomed (`Hconf`: static,
`rqRecOk_confirm`; dynamic, `rqRecOk_confirm_dyn`, from the resource `X`, kept), so each
confirmed request has its answer's facts. -/
theorem rdOwn_ack (γ : RaftNames) (id : w64) (s : PState) (src q N : w64)
    (recs0 : List RqRec) (P : List EntryM) (c : CfgM) (X : IProp GF)
    (Hconf : ∀ (Q : GSet w64) (r : RqRec), JQuorum c Q →
      (∀ v ∈ Q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq) →
      ⊢ X -∗ rqRecOk γ s.term r -∗ readOk γ r.1.1 r.1.2) :
    s.role = .leader →
    -- (2026-10-14, reconfiguration stage B4) a joint quorum of a recorded configuration, the
    -- reader's (was `QuorumAcked γ.reCfg`)
    CfgAt γ P c →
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
  icases ghost_map_lookup $$ Ha Hel with %Hq'
  have Hqq : γq = γq' := by
    have h1 : rqm !! s.term = some γq' := Hq'
    rw [Hq] at h1
    exact Option.some.inj h1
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

/-- An answer, given its facts. -/
theorem ownRaftGhost_respond (γ : RaftNames) (id : w64) (t : PState) (q : ReadReq) :
    ⊢ ownRaftGhost (GF := GF) γ id t md -∗ respFacts γ q ={⊤ \ ↑raftRegN}=∗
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
    iintro %kl Hlg Hrd
    iframe Hlg
    imod rdCred_zero_upd (GF := GF) γ with Hz
    imodintro
    iapply rdOwn_update γ id t _ [⟨q.index, e.Data'⟩] [] [] (by rfl) (by rfl) (by rfl) (by rfl)
      (by simp) (by simp) (by simp) $$ Hrd [] [] [Hz]
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ st => readStateOk (GF := GF) γ st)).2
      unfold readStateOk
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
    iintro %kl Hlg Hrd
    iframe Hlg
    imod rdCred_zero_upd (GF := GF) γ with Hz
    imodintro
    iapply rdOwn_update γ id t _ [] [] _ (by rfl) (by rfl) (by rfl) (by simp) (by simp) (by rfl)
      (by simp) $$ Hrd [] [] [Hz]
    · iapply (BigSepL.bigSepL_nil).2; iempintro
    · iapply (BigSepL.bigSepL_nil).2; iempintro
    · rw [List.length_nil, rdCount_singleton]
      simp only [reduceCtorEq, ↓reduceIte, Nat.zero_add]
      iexact Hz

theorem ownRaftGhost_respondAll (γ : RaftNames) (id : w64) (qs : List ReadReq) :
    ∀ t, ⊢ ownRaftGhost (GF := GF) γ id t md -∗ ([∗list] q ∈ qs, respFacts γ q) ={⊤ \ ↑raftRegN}=∗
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

theorem ownRaftGhost_step_read_ack (γ : RaftNames) (c : CfgM) (id : w64)
    (s : PState) (m : Msg) (N : w64) :
    m.ty = .heartbeatResp → m.dst = id → m.term = s.term → s.role = .leader → m.ctx ≠ [] →
    JQuorumAcked c
      (fun v => ((readonlyRecvAck s.rd.ro m.src m.ctx).acks !! v).getD (W64 0)) N →
    ⊢ dynEnv γ id c s -∗ isMessage (GF := GF) γ m -∗ ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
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
  · iintro %kl Hlg Hrd
    iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -⟩)
    · -- static: the reader's configuration is the ghost state's
      iframe Hlg
      imodintro
      icases rdOwn_ack γ id s m.src q N recs0 [] c iprop(emp)
        (fun Q r HQ' Hc => by
          iintro -
          exact rqRecOk_confirm γ s.term r [] c Q HC.2.2 (CfgAt.of_static _ HC) HQ' Hc)
        Hrole (CfgAt.of_static _ HC) HQ Hack $$ [] Hrd Hlb with ⟨-, Hrd', Hresp⟩
      · iempintro
      iframe Hrd' Hresp
    · -- dynamic: the reader's configuration is its prefix's at its configuration index; the
      -- confirmation (`rqRecOk_confirm_dyn`) reads the vote table, inside the invariant
      icases FullOk_unique γ s.base fpR fpL HR.1 HnL.1 $$ HrR HfrL with %Heq
      subst Heq
      ihave #HrFL := logRecs_full γ s.base fpR s.log HR.1 $$ HfrL HrL
      have HwFL : PlogWf base0 (fpR ++ s.log) := full_wf _ _ _ HR.1 HnL.2.1
      icases isCamp_ok γ id s.term F0L $$ Hc0 with %Hcok
      ihave #HcI := ownLogGhost_commitIn γ id s kl $$ Hlg
      icases HcI with ⟨%fpw, %Hfw, #Hfrw, -, #Hcomw⟩
      icases FullOk_unique γ s.base fpw fpR Hfw.1 HR.1 $$ Hfrw HfrL with %Heqw
      ihave #Hcom : commitIn γ (fpR ++ s.log) s.commit s.term $$ []
      · rw [← Heqw]; iexact Hcomw
      ihave #Hcm := ownLogGhost_cmt γ id s kl $$ Hlg
      icases Hcm with ⟨%fpc, %Hfpc, #Hfrc, #Hcmtc⟩
      ihave #Hcmt0 := cprefix_transfer γ fpc fpR s Hfpc HR.1 $$ Hfrc HfrL Hcmtc
      ihave #HcFL : isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) $$ []
      · iapply isCommitted_mono γ _ (cprefix fpR s) (take_prefix_le _ _ _ (Int.toNat_le_toNat HR.2.2.1))
          $$ Hcmt0
      have Hconf : ∀ (Q : GSet w64) (r : RqRec), JQuorum c Q →
          (∀ v ∈ Q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq) →
          ⊢ (votesTbl γ ∗ ownLogGhost γ id s kl ∗
            (isLeader γ id s.term ∗ isCamp γ id s.term F0L ∗ logRecs γ base0 (fpR ++ s.log) ∗
            isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) ∗
            commitIn γ (fpR ++ s.log) s.commit s.term ∗ leadFull γ s.term (fpR ++ s.log))) -∗
            rqRecOk γ s.term r -∗ readOk γ r.1.1 r.1.2 := by
        intro Q r HQ' Hc
        iintro ⟨HS, HY, #Hl, #Hc0, #HrFL, #HcFL, #Hcom, #HflL⟩ #Hr
        iapply rqRecOk_confirm_dyn γ s.term id r (fpR ++ s.log) F0L aR s.commit c Q Hdyn
          (iprop(ownLogGhost γ id s kl ∗ isLeader γ id s.term))
          (fun G => by
            iintro ⟨HY, #Hl⟩ #HG
            ihave %h := ownLogGhost_within γ id s kl G Hrole $$ Hl HG HY
            ipureintro; rw [full_last_index _ _ _ HR.1]; exact h)
          HR.2.2.2.1 HQ' (HR.2.2.2.2.1 Hrole) HR.2.2.1 HwFL Hcok HnL.2.2 Hc
          $$ HS Hl Hc0 HrFL HcFL Hcom HflL [HY] Hr
        iframe HY Hl
      ihave #Hinv := ownLogGhost_inv γ id s kl $$ Hlg
      ihave #Hli := raftCommitInv_log γ $$ Hinv
      unfold raftLogInv raftLogInvBody
      iinv Hli with ⟨%P, HP, Hjust, >Htbl, Hwt, Hpo⟩ Hclose
      icases rdOwn_ack γ id s m.src q N recs0 ((fpR ++ s.log).take (uint.Z aR).toNat) c
        (iprop(votesTbl γ ∗ ownLogGhost γ id s kl ∗
            (isLeader γ id s.term ∗ isCamp γ id s.term F0L ∗ logRecs γ base0 (fpR ++ s.log) ∗
            isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) ∗
            commitIn γ (fpR ++ s.log) s.commit s.term ∗ leadFull γ s.term (fpR ++ s.log)))) Hconf Hrole HR.2.2.2.1 HQ Hack
        $$ [Htbl Hlg] Hrd Hlb with ⟨⟨Htbl, Hlg, -⟩, Hrd', Hresp⟩
      · iframe Htbl Hlg Hl Hc0 HrFL HcFL Hcom HflL
      imod Hclose $$ [HP Hjust Htbl Hpo Hwt] with -
      · inext
        iexists P
        iframe
      imodintro
      iframe Hlg Hrd' Hresp
  iapply ownRaftGhost_respondAll γ id _ _ $$ Hown Hresp

/-- A request at a leader whose commit index is at an entry of its term, at a configuration whose
only voter is the leader itself (2026-10-14, the single-voter read-index fix,
`issues/raft-readindex-singleton-stale.md`): read at the commit index, confirmed by the leader's
own acknowledgement -- `{id}` is a joint quorum there (`JQuorum_single`), and the leader is in no
doom quorum of its own term (`ownLogGhost_not_doomed`) -- in either mode (`rqRecOk_confirm`,
`rqRecOk_confirm_dyn`, as the heartbeat path's `ownRaftGhost_step_read_ack`). -/
theorem ownRaftGhost_single_confirm (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (cx : List w8) (Lc : List EntryM) :
    s.role = .leader → plogTermAt s.base s.log s.commit = some s.term → CfgSingle c id →
    ⊢ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md -∗ readReq γ cx Lc ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id s md ∗ readOk γ cx s.commit := by
  intro Hrole Hct Hsg
  iintro #Henv Hown #Hrq
  ihave #Hnl := node_leader γ id s Hrole $$ Hown
  icases Hnl with ⟨%fpL, %F0L, %HnL, #HfrL, #HrL, #Hl, #Hc0, #HflL⟩
  imod ownRaftGhost_read_arrive γ id s cx Lc Hrole Hct $$ Hown Hrq with ⟨Hown, %d, #Hrec⟩
  have HQ := JQuorum_single Hsg
  iapply ownRaftGhost_rdR γ id s s [] (readOk γ cx s.commit) (by cases s; simp) $$ [] Hown
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  iintro %kl Hlg Hrd
  ihave %Hnd := ownLogGhost_not_doomed γ id s kl ((cx, s.commit), d) $$ Hlg Hrec
  have Hc : ∀ v ∈ ({[id]} : GSet w64), ∀ t' qq, ((cx, s.commit), d).2 = some (t', qq) →
      v ∉ qq := by
    intro v hv
    rw [GMap.elem_of_singleton] at hv
    subst hv
    exact Hnd
  iunfold dynEnv at Henv
  icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -⟩)
  · -- static: the reader's configuration is the ghost state's
    iframe Hlg Hrd
    imodintro
    iapply rqRecOk_confirm γ s.term ((cx, s.commit), d) [] c {[id]} HC.2.2
      (CfgAt.of_static _ HC) HQ Hc $$ Hrec
  · -- dynamic: as `ownRaftGhost_step_read_ack`'s, with the quorum `{id}`
    icases FullOk_unique γ s.base fpR fpL HR.1 HnL.1 $$ HrR HfrL with %Heq
    subst Heq
    ihave #HrFL := logRecs_full γ s.base fpR s.log HR.1 $$ HfrL HrL
    have HwFL : PlogWf base0 (fpR ++ s.log) := full_wf _ _ _ HR.1 HnL.2.1
    icases isCamp_ok γ id s.term F0L $$ Hc0 with %Hcok
    ihave #HcI := ownLogGhost_commitIn γ id s kl $$ Hlg
    icases HcI with ⟨%fpw, %Hfw, #Hfrw, -, #Hcomw⟩
    icases FullOk_unique γ s.base fpw fpR Hfw.1 HR.1 $$ Hfrw HfrL with %Heqw
    ihave #Hcom : commitIn γ (fpR ++ s.log) s.commit s.term $$ []
    · rw [← Heqw]; iexact Hcomw
    ihave #Hcm := ownLogGhost_cmt γ id s kl $$ Hlg
    icases Hcm with ⟨%fpc, %Hfpc, #Hfrc, #Hcmtc⟩
    ihave #Hcmt0 := cprefix_transfer γ fpc fpR s Hfpc HR.1 $$ Hfrc HfrL Hcmtc
    ihave #HcFL : isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) $$ []
    · iapply isCommitted_mono γ _ (cprefix fpR s)
        (take_prefix_le _ _ _ (Int.toNat_le_toNat HR.2.2.1)) $$ Hcmt0
    have Hconf : ⊢ (votesTbl γ ∗ ownLogGhost γ id s kl ∗
          (isLeader γ id s.term ∗ isCamp γ id s.term F0L ∗ logRecs γ base0 (fpR ++ s.log) ∗
          isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) ∗
          commitIn γ (fpR ++ s.log) s.commit s.term ∗ leadFull γ s.term (fpR ++ s.log))) -∗
          rqRecOk γ s.term ((cx, s.commit), d) -∗ readOk γ cx s.commit := by
      iintro ⟨HS, HY, #Hl, #Hc0, #HrFL, #HcFL, #Hcom, #HflL⟩ #Hr
      iapply rqRecOk_confirm_dyn γ s.term id ((cx, s.commit), d) (fpR ++ s.log) F0L aR s.commit c
        {[id]} Hdyn (iprop(ownLogGhost γ id s kl ∗ isLeader γ id s.term))
        (fun G => by
          iintro ⟨HY, #Hl⟩ #HG
          ihave %h := ownLogGhost_within γ id s kl G Hrole $$ Hl HG HY
          ipureintro; rw [full_last_index _ _ _ HR.1]; exact h)
        HR.2.2.2.1 HQ (HR.2.2.2.2.1 Hrole) HR.2.2.1 HwFL Hcok HnL.2.2 Hc
        $$ HS Hl Hc0 HrFL HcFL Hcom HflL [HY] Hr
      iframe HY Hl
    ihave #Hinv := ownLogGhost_inv γ id s kl $$ Hlg
    ihave #Hli := raftCommitInv_log γ $$ Hinv
    unfold raftLogInv raftLogInvBody
    iinv Hli with ⟨%P, HP, Hjust, >Htbl, Hwt, Hpo⟩ Hclose
    ihave HX : iprop(votesTbl (GF := GF) γ ∗ ownLogGhost γ id s kl ∗
        (isLeader γ id s.term ∗ isCamp γ id s.term F0L ∗ logRecs γ base0 (fpR ++ s.log) ∗
        isCommitted γ ((fpR ++ s.log).take (uint.Z aR).toNat) ∗
        commitIn γ (fpR ++ s.log) s.commit s.term ∗ leadFull γ s.term (fpR ++ s.log)))
      $$ [Htbl Hlg]
    · iframe Htbl Hlg Hl Hc0 HrFL HcFL Hcom HflL
    ihave #Hok := Hconf $$ HX Hrec
    icases HX with ⟨Htbl, Hlg, -⟩
    imod Hclose $$ [HP Hjust Htbl Hpo Hwt] with -
    · inext
      iexists P
      iframe
    imodintro
    iframe Hlg Hrd Hok

/-- `StepC.readSingle`: the request confirmed at once (`ownRaftGhost_single_confirm`) and
answered; its read credit is dropped. -/
theorem ownRaftGhost_step_read_single (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (m : Msg) :
    m.ty = .readIndex → s.role = .leader → plogTermAt s.base s.log s.commit = some s.term →
    CfgSingle c id →
    ⊢ dynEnv γ id c s -∗ isMessage (GF := GF) γ m -∗ rdCred γ 1 -∗ ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id (preadRespondAll id s [⟨s.commit, m.src, m.entries⟩]) md := by
  intro Hty Hrole Hct Hsg
  iintro #Henv #Hm - Hown
  iunfold isMessage at Hm
  rw [Hty]
  icases Hm with ⟨%e, %cx, %Lc, %He, #Hpd, #Hrq⟩
  imod ownRaftGhost_single_confirm γ c id s cx Lc Hrole Hct Hsg $$ Henv Hown Hrq with ⟨Hown, #Hok⟩
  rw [preadRespondAll_cons, preadRespondAll_nil]
  iapply ownRaftGhost_respond γ id s _ $$ Hown []
  unfold respFacts
  iexists e, cx
  iframe Hpd Hok
  ipureintro; exact He

/-- `StepC.readReleaseSingle`: the pending requests taken out with their facts, each confirmed
at once (`ownRaftGhost_single_confirm`), then all answered; their credits are dropped. -/
theorem ownRaftGhost_step_read_release_single (γ : RaftNames) (c : CfgM) (id : w64)
    (s : PState) :
    s.role = .leader → plogTermAt s.base s.log s.commit = some s.term → CfgSingle c id →
    ⊢ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id (preadRespondAll id { s with rd := { s.rd with pend := [] } }
        (s.rd.pend.map (fun p => ⟨s.commit, p.1.From', p.2⟩))) md := by
  intro Hrole Hct Hsg
  iintro #Henv Hown
  imod ownRaftGhost_rdR γ id s ({ s with rd := { s.rd with pend := [] } }) []
    (iprop(([∗list] p ∈ s.rd.pend, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗
      readReq γ c Lc) ∗ rdCred γ s.rd.pend.length)) (by cases s; simp) $$ [] Hown [] with
    ⟨Hown, Hps, -⟩
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · iintro %kl Hlg Hrd
    iframe Hlg
    imodintro
    iapply rdOwn_takePend $$ Hrd
  -- every pending request confirmed, at the state without them
  have key : ∀ (l : List (MessageM × List EntryM)),
      ⊢ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id ({ s with rd := { s.rd with pend := [] } }) md -∗
        ([∗list] p ∈ l, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) ={⊤ \ ↑raftRegN}=∗
        ownRaftGhost γ id ({ s with rd := { s.rd with pend := [] } }) md ∗
        [∗list] q ∈ l.map (fun p => (⟨s.commit, p.1.From', p.2⟩ : ReadReq)), respFacts γ q := by
    intro l
    induction l with
    | nil =>
      iintro _ Hown -
      imodintro
      iframe Hown
      rw [List.map_nil]
      iapply (BigSepL.bigSepL_nil).2; iempintro
    | cons p l ih =>
      iintro #Henv Hown Hps
      icases (BigSepL.bigSepL_cons).1 $$ Hps with ⟨⟨%e, %cx, %Lc, %He, #Hpd, #Hrq⟩, Hps⟩
      have Henv_eq : dynEnv (GF := GF) γ id c ({ s with rd := { s.rd with pend := [] } }) =
          dynEnv γ id c s := rfl
      ihave #Henv1 : dynEnv (GF := GF) γ id c ({ s with rd := { s.rd with pend := [] } }) $$ []
      · rw [Henv_eq]; iexact Henv
      imod ownRaftGhost_single_confirm γ c id ({ s with rd := { s.rd with pend := [] } }) cx Lc
        Hrole Hct Hsg $$ Henv1 Hown Hrq with ⟨Hown, #Hok⟩
      imod ih $$ Henv Hown Hps with ⟨Hown, Hrs⟩
      imodintro
      iframe Hown
      rw [List.map_cons]
      iapply (BigSepL.bigSepL_cons).2
      iframe Hrs
      unfold respFacts
      iexists e, cx
      iframe Hpd Hok
      ipureintro; exact He
  imod key s.rd.pend $$ Henv Hown Hps with ⟨Hown, Hrs⟩
  iapply ownRaftGhost_respondAll γ id _ _ $$ Hown Hrs

theorem ownRaftGhost_step_read_state (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (e : EntryM) :
    m.ty = .readIndexResp → m.entries = [e] →
    ⊢ isMessage (GF := GF) γ m -∗ ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id ({ s with rd := { s.rd with
        states := s.rd.states ++ [⟨m.index, e.Data'⟩] } }) md := by
  intro Hty He
  iintro #Hm Hown
  iapply ownRaftGhost_rd γ id s _ [] (by cases s; simp) $$ [] Hown
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  iintro %kl Hlg Hrd
  iframe Hlg
  imod rdCred_zero_upd (GF := GF) γ with Hz
  imodintro
  iapply rdOwn_update γ id s _ [⟨m.index, e.Data'⟩] [] [] (by rfl) (by rfl) (by rfl) (by rfl)
    (by simp) (by simp) (by simp) $$ Hrd [] [] [Hz]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ st => readStateOk (GF := GF) γ st)).2
    iunfold isMessage at Hm
    rw [Hty]
    icases Hm with ⟨%e', %c, %He', #Hpd, #Hok⟩
    rw [He] at He'
    cases He'
    unfold readStateOk
    iexists c
    iframe Hpd Hok
  · iapply (BigSepL.bigSepL_nil).2; iempintro
  · rw [show ([] : List (MessageM × List EntryM)).length + rdCount ([] : List Msg) = 0
      from rfl]
    iexact Hz

theorem ownRaftGhost_step_higherTerm (γ : RaftNames) (id : w64) (m : Msg) (s : PState)
    (Hlt : uint.Z s.term < uint.Z m.term) (Hto : m.dst = id)
    (Hfl : fromLeader m.ty = true → m.src ≠ id) :
    ⊢ ([∗list] m ∈ ([m] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([m] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (pbecomeFollower s m.term (if fromLeader m.ty then m.src else W64 0)) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  have Hne : m.term ≠ s.term := by intro Heq; rw [Heq] at Hlt; omega
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted none Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro
    refine ⟨fun t Ht => ?_, ?_⟩
    · have := Hhist.1 t Ht; show uint.Z t ≤ uint.Z m.term; omega
    · rw [pbecomeFollower_vote_ne s _ _ Hne]
      simp only [pbecomeFollower, ↓reduceIte]
      exact vote_hist_fresh voted s m.term Hhist Hlt
  · iapply outbox_eq γ s _ (by rfl) $$ Hout
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono_up γ id s _ kl (by rfl) (by rfl) (by rfl) (by rfl) (by exact Hlt) $$ Hlg
  · ipureintro; intro _
    show (if fromLeader m.ty then m.src else W64 0) ≠ id
    split
    · rename_i h; exact Hfl h
    · exact fun h => Hidnz h.symm
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · wg_mono

theorem ownRaftGhost_step_grantVote (γ : RaftNames) (id : w64) (m : Msg) (s : PState)
    (Hty : m.ty = .vote) (Hto : m.dst = id) (Hfrom : m.src ≠ W64 0) (Hterm : m.term = s.term)
    (Hcan : PCanVote s m.src)
    (Hutd : plogUpToDate s.base s.log (entryID.mk m.logterm m.index) = true) :
    ⊢ ([∗list] m ∈ ([m] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([m] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (psendMsgs { s with vote := m.src } [Msg.plain .voteResp id m.src s.term false]) md := by
  iintro Hrecv - Hown
  ihave #Hm := recv_one $$ Hrecv
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases isMessage_vote_inv γ m Hty $$ Hm with ⟨%Fc, #Hcamp, %HFc, #Hcd⟩
  rw [Hterm]
  ihave #Hinv := ownLogGhost_inv $$ Hlg
  ihave H2 : |={⊤ \ ↑raftRegN}=> ∃ voted', ghostMapAuth γv (1 : Qp).half voted' ∗
      ⌜VoteHistOk voted' { s with vote := m.src }⌝ ∗
      ([∗map] t ↦ c ∈ voted', isVote γ id t c) ∗
      ([∗map] t ↦ c ∈ voted', voteJust γ id t c) ∗
      isVote γ id s.term m.src ∗ ownLogGhost γ id s kl $$ [Hvoted Hlg]
  · rcases Hcan with Hsame | ⟨Hnovote, Hnolead⟩
    · have Hvnz : s.vote ≠ W64 0 := by rw [Hsame]; exact Hfrom
      have Hlook : voted !! s.term = some m.src := by
        rw [Hhist.2, Hsame]; simp only [Hfrom, ↓reduceIte]
      ihave #Hone := BigSepM.bigSepM_lookup (Φ := fun t c => isVote (GF := GF) γ id t c) Hlook $$ Hfrags
      imodintro
      iexists voted
      iframe Hvoted Hfrags Hvrecs Hone Hlg
      ipureintro
      exact ⟨Hhist.1, by show voted !! s.term = _; rw [Hhist.2, ← Hsame]⟩
    · have Hfree : voted !! s.term = none := by
        rw [Hhist.2]; simp only [Hnovote, ↓reduceIte]
      imod ownLogGhost_vote γ id s kl $$ Hlg with
        ⟨%kv, %Fv, Hlg, #Hvl, #HrFv, #Hklv, %HFv, #Hvev⟩
      ihave #Hvj : voteJust γ id s.term m.src $$ []
      · unfold voteJust
        ileft
        iexists kv, kl.isSome, Fv, Fc
        isplitr; · iexact Hvl
        isplitr; · iexact Hcamp
        isplitr; · iexact HrFv
        isplitr
        · ipureintro; exact ⟨HFv.1, by rw [HFv.2, HFc]; exact Hutd⟩
        isplitr
        · cases kl with
          | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; itrivial
          | some ldr =>
            simp only [Option.isSome_some, ↓reduceIte]
            iunfold klOk at Hklv
            icases Hklv with ⟨⟨%qw, #Hw, %Hq⟩, -⟩
            iexists ldr, qw
            iframe Hw
            ipureintro; exact Hq Hnovote
        · isplitr
          · iexact Hvev
          · rw [← Hterm]; iexact Hcd
      imod vote_insert γ id γv voted s.term m.src Hname Hfree $$ Hinv Hvj Hvoted with
        ⟨Hvoted, #Hnew⟩
      ihave #Hisvote : isVote γ id s.term m.src $$ []
      · unfold isVote; iexists γv; iframe Hnew; ipureintro; exact Hname
      imodintro
      iexists <[s.term := m.src]> voted
      iframe Hvoted Hisvote Hlg
      isplitr
      · ipureintro
        refine ⟨fun t Ht => ?_, ?_⟩
        · show uint.Z t ≤ uint.Z s.term
          by_cases htt : t = s.term
          · subst htt; exact Int.le_refl _
          · rw [GMap.lookup_insert_ne _ _ (Ne.symm htt)] at Ht; exact Hhist.1 t Ht
        · show (<[s.term := m.src]> voted) !! s.term = (if m.src = W64 0 then none else some m.src)
          rw [GMap.lookup_insert_eq]; simp only [Hfrom, ↓reduceIte]
      isplitr
      · iapply (BigSepM.bigSepM_insert (Φ := fun t c => isVote (GF := GF) γ id t c) Hfree).2
        isplitr
        · iexact Hisvote
        · iexact Hfrags
      · iapply (BigSepM.bigSepM_insert (Φ := fun t c => voteJust (GF := GF) γ id t c) Hfree).2
        isplitr
        · iexact Hvj
        · iexact Hvrecs
  imod H2 with ⟨%voted', Hvoted, %Hhist', #Hfrags', #Hvrecs', #Hgrant, Hlg⟩
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted' kl Hname Hidnz Hmode $$ Hvoted [] Hfrags' [] [] [] [Hlg] [] [] Hvrecs' [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist'
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ Hout
    iapply isMessage_grant $$ Hgrant
  · iapply tally_eq γ id s _ (by rfl) (by rfl) $$ Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono γ id s _ kl (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by intro h; exact absurd h Hfrom) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro
    refine ⟨fun Hr => ?_, Hrole_ok.2⟩
    show m.src = id
    rcases Hcan with Hs | ⟨Hn, -⟩
    · rw [← Hs]; exact Hrole_ok.1 Hr
    · exfalso; apply Hidnz; rw [← Hn]; exact (Hrole_ok.1 Hr).symm
  · lcm_mono
  · rd_mono
  · wg_mono

theorem ownRaftGhost_step_rejectVote (γ : RaftNames) (id : w64) (m : Msg) (s : PState) (Hty : m.ty = .vote) (Hto : m.dst = id) :
    ⊢ ([∗list] m ∈ ([m] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([m] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (psendMsgs s [Msg.plain .voteResp id m.src s.term true]) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ Hout
    iapply isMessage_reject
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

theorem ownRaftGhost_step_recordVote (γ : RaftNames) (id : w64) (m : Msg) (s : PState)
    (Hty : m.ty = .voteResp) (Hto : m.dst = id) (Hterm : m.term = s.term)
    (Hrole : s.role = .candidate) :
    ⊢ ([∗list] m ∈ ([m] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([m] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id ({ s with votes := recordVote s.votes m.src (!m.reject) }) md := by
  iintro Hrecv - Hown
  ihave #Hm := recv_one $$ Hrecv
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  -- (2026-10-19, witness support) a granting vote goes on the granted list
  imod wOwn_recordVote γ id s m.src (!m.reject) Hrole $$ Hwg with Hwg
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · iexact Hout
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
  · iapply ownLogGhost_mono γ id s _ kl (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; intro h; rw [Hrole] at h; cases h
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iexact Hwg

theorem ownRaftGhost_step_lose (γ : RaftNames) (c : CfgM) (id : w64) (s : PState) (Hrole : s.role = .candidate) (Hnq : JLost c s.votes) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (pbecomeFollower s s.term (W64 0)) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  have Hlead0 := Hrole_ok.2 Hrole
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro
    exact VoteHistOk_eq voted s _ Hhist rfl (pbecomeFollower_vote_same s _)
  · iapply outbox_eq γ s _ (by rfl) $$ Hout
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id s _ kl (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; rw [Hrole] at h; cases h) (by rfl)
      (by intro h; rw [← pbecomeFollower_vote_same s (W64 0)]; exact h) $$ Hlg
  · ipureintro; intro _; exact fun h => Hidnz h.symm
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · wg_mono

/-- `StepR.stepDown` (2026-10-14, stage B5): a leader becomes a follower at its term. Its
term log, commit lower bound and read registry are dropped (`ownLogGhost_stepDown`,
`lcmOwn_mono'`, `rdOwn_mono'`); its known leader (itself) stays known. -/
theorem ownRaftGhost_step_stepDown (γ : RaftNames) (id : w64) (s : PState)
    (Hrole : s.role = .leader) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (pbecomeFollower s s.term (W64 0)) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · rw [← leaderWit_leader γ id s Hrole]; iexact Hlead
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro
    exact VoteHistOk_eq voted s _ Hhist rfl (pbecomeFollower_vote_same s _)
  · iapply outbox_eq γ s _ (by rfl) $$ Hout
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_stepDown γ id s (pbecomeFollower s s.term (W64 0)) kl Hrole rfl rfl (pbecomeFollower_vote_same s _) rfl rfl rfl
      $$ Hl Hlg
  · ipureintro; intro _; exact fun h => Hidnz h.symm
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · iapply lcmOwn_mono' γ id s (pbecomeFollower s s.term (W64 0)) (fun h => by cases h) (Int.le_refl _) (Int.le_refl _)
      (fun h => by cases h) $$ Hlcm
  · iapply rdOwn_mono' γ id s (pbecomeFollower s s.term (W64 0)) (fun h => by cases h) (fun _ => Or.inl rfl) (Int.le_refl _) rfl rfl
      (Nat.le_refl _) (List.Subperm.refl _) (fun h => by cases h) $$ Hrd
  · wg_mono

theorem ownRaftGhost_step_drain (γ : RaftNames) (id : w64) (s : PState) (o' : List Msg) (Hsub : o'.Subperm s.outbox) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id ({ s with outbox := o' }) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · iapply BigSepL.bigSepL_forall_elim
    iintro %k %x %Hk
    obtain ⟨j, Hj⟩ := List.mem_iff_getElem?.mp (Hsub.subset (List.mem_of_getElem? Hk))
    iapply BigSepL.bigSepL_lookup (Φ := fun _ m => isMessage (GF := GF) γ m) Hj $$ Hout
  · iexact Htally
  · iapply leaderWit_eq γ id s _ (by rfl) (by rfl) $$ Hlead
  · iapply ownLogGhost_mono γ id s _ kl (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

theorem ownRaftGhost_step_takeReads {E : CoPset} (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={E}=∗ ownRaftGhost γ id ({ s with rd := { s.rd with states := [] } }) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases rdOwn_takeReads γ id s $$ Hrd with ⟨Hrd, -⟩
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · iapply outbox_eq γ s _ (by rfl) $$ Hout
  · iapply tally_eq γ id s _ rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with rd := { s.rd with states := [] } } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with rd := { s.rd with states := [] } } kl rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · iexact Hrd
  · wg_mono

theorem ownRaftGhost_step_sendFree (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (Hfree : m.ty = .preVote ∨ m.ty = .preVoteResp) (Hfrom : m.src = id) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (psendMsgs s [m]) md := by
  have Hcnt : rdCount [m] = 0 := by
    rw [rdCount_singleton]; rcases Hfree with h | h <;> simp [h]
  have Hpo : propsOf [m] = [] := by
    rw [propsOf_cons]; rcases Hfree with h | h <;> simp [h]
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ Hout
    iapply isMessage_free
    rcases Hfree with h | h <;> rw [h] <;> rfl
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

/-- (2026-10-19, witness support) Sending one message to the witness (`sendWApp`, `askWitness`,
`sendWPre`), given what it carries: no read credit, no proposal. -/
theorem ownRaftGhost_step_sendW (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (Hty : m.ty = .wapp ∨ m.ty = .wvote ∨ m.ty = .wprevote) :
    ⊢ isMessage (GF := GF) γ m -∗ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗
      rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (psendMsgs s [m]) md := by
  have Hcnt : rdCount [m] = 0 := by
    rw [rdCount_singleton]; rcases Hty with h | h | h <;> simp [h]
  have Hpo : propsOf [m] = [] := by
    rw [propsOf_cons]; rcases Hty with h | h | h <;> simp [h]
  iintro #Hm _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ Hout
    iexact Hm
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

/-- (2026-10-19) A node's ghost state does not read the subterm and the replication set's
excluded voter (`PState.sub`, `PState.rsx`). -/
theorem ownRaftGhost_sub (γ : RaftNames) (id : w64) (s : PState) (a b : w64) (p : List EntryM) :
    uint.Z s.sub < uint.Z a →
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ ownRaftGhost γ id { s with sub := a, rsx := b, scp := p } md := by
  intro Ha
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  iapply ownRaftGhost_intro γ id { s with sub := a, rsx := b, scp := p } γv voted kl Hname Hidnz Hmode $$
    Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · iapply outbox_eq γ s _ (by rfl) $$ Hout
  · iapply tally_eq γ id s _ rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s { s with sub := a, rsx := b, scp := p } rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s { s with sub := a, rsx := b, scp := p } kl rfl rfl rfl
      (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · iapply wOwn_newSub γ id s a b p Ha $$ Hwg

theorem ownRaftGhost_step_abandon (γ : RaftNames) (id : w64) (s : PState) (Hrole : s.role ≠ .leader) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (pbecomeFollower s s.term (W64 0)) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro
    exact VoteHistOk_eq voted s _ Hhist rfl (pbecomeFollower_vote_same s _)
  · iapply outbox_eq γ s _ (by rfl) $$ Hout
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id s _ kl (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; cases h) (by intro h; exact absurd h Hrole) (by rfl)
      (by intro h; rw [← pbecomeFollower_vote_same s (W64 0)]; exact h) $$ Hlg
  · ipureintro; intro _; exact fun h => Hidnz h.symm
  · ipureintro; intro _; rfl
  · ipureintro; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · lcm_mono
  · rd_mono
  · wg_mono

theorem ownRaftGhost_step_zeroAck (γ : RaftNames) (id : w64) (s : PState) (dst : w64) :
    ⊢ ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗ ownRaftGhost γ id (psendMsgs s [Msg.mk .appResp id dst s.term false
                                (W64 0) (W64 0) (W64 0) (W64 0) []]) md := by
  iintro _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  imodintro
  iapply ownRaftGhost_intro γ id _ γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags [] [] [] [Hlg] [] [] Hvrecs [] [Hlcm] [Hrd] [Hwg]
  · ipureintro; exact Hhist
  · rw [psendMsgs_outbox]
    iapply outbox_snoc $$ Hout
    iapply isMessage_appResp
    · unfold isAcked; ileft; ipureintro; rfl
    · iapply ackIn_zero γ s.term (W64 0) rfl
  · iapply tally_eq γ id s (psendMsgs s _) rfl rfl $$ Htally
  · iapply leaderWit_eq γ id s (psendMsgs s _) rfl rfl $$ Hlead
  · iapply ownLogGhost_mono γ id s (psendMsgs s _) kl rfl rfl rfl (fun h => ⟨h, rfl, rfl⟩) (fun h => ⟨h, rfl⟩) (fun h => h) rfl (fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · lcm_mono
  · rd_mono
  · wg_mono

/-- `Step.campaign` (extracted from `ownRaftGhost_stepC` on 2026-10-14, stage B5, with the step's
environment `dynEnv`, whose dynamic part gives the campaign's I1; it also returns the campaign
record of the full log at the commit index, which the dynamic refinement keeps for a candidate). -/
theorem ownRaftGhost_step_campaign (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (peers : List w64) (cl : List w8) (Hrole : s.role ≠ .leader) (Hin : id ∈ c.voters)
    (Hnw : uint.Z s.term + 1 < 2 ^ 64) (Hperm : peers ≡ₚ elements (c.voters \ {[id]})) :
    ⊢ dynEnv γ id c s -∗
      ([∗list] m ∈ ([] : List Msg), isMessage (GF := GF) γ m) -∗ rdCred γ (rdCount ([] : List Msg)) -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      ownRaftGhost γ id (psendMsgs (pbecomeCandidate id s)
          ([Msg.plain .voteResp id id (pbecomeCandidate id s).term false] ++
           peers.map (fun dst => pvoteReq id dst (pbecomeCandidate id s).term
                                   (plogLast s.base s.log) cl))) md ∗
      (∃ fp, ⌜FullOk s.base fp⌝ ∗ logRecs γ base0 fp ∗
        isCampK γ id (s.term + W64 1) (fp ++ s.log) s.commit ∗
        -- (2026-10-20, witness support) the campaign's dynamic facts, for its witness request
        dynOn γ (campDyn γ id (s.term + W64 1) (fp ++ s.log))) := by
  have Hcnt : rdCount ([Msg.plain .voteResp id id (pbecomeCandidate id s).term false] ++
      List.map (fun dst => pvoteReq id dst (pbecomeCandidate id s).term (plogLast s.base s.log) cl)
        peers) = 0 := by
    rw [rdCount_append, rdCount_singleton]
    unfold rdCount
    simp [List.countP_eq_zero, pvoteReq, Msg.plain]
  have Hpo : propsOf ([Msg.plain .voteResp id id (pbecomeCandidate id s).term false] ++
      List.map (fun dst => pvoteReq id dst (pbecomeCandidate id s).term (plogLast s.base s.log) cl)
        peers) = [] := propsOf_eq_nil _ (by simp [pvoteReq, Msg.plain])
  iintro #Henv _ - Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave #Hinv := ownLogGhost_inv $$ Hlg
  imod ownLogGhost_campaign γ id s kl Hrole Hnw $$ Hlg with
    ⟨%kv, %F, Hlg, #HcK, #Hvl, #HrF, %HF, #Hvev, %fp0, %HF0, #Hfr0, #Hcm0⟩
  ihave #Hcamp := isCampK_camp γ id (s.term + W64 1) F s.commit $$ HcK
  have Ht' : uint.Z (s.term + W64 1) = uint.Z s.term + 1 := by word
  have Hfree : voted !! (s.term + W64 1) = none :=
    vote_hist_fresh voted s _ Hhist (by omega)
  -- (2026-10-14, stage B5) the campaign's dynamic facts: I1 at the commit index (`RInv`), the
  -- commit justification (with the node-local witnesses) at the old term
  ihave #Hcd : dynOn γ (campDyn γ id (s.term + W64 1) F) $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -⟩)
    · iapply dynOn_static γ _ HC.2.2
    · unfold dynOn; iright
      icases FullOk_unique γ s.base fpR fp0 HR.1 HF0.1 $$ HrR Hfr0 with %Heq
      subst Heq
      unfold campDyn
      iexists s.commit, s.term
      iframe HcK HrF Hcm0
      ipureintro
      refine ⟨by word, by rw [HF0.2]; exact HR.2.1, HF.1⟩
  ihave #Hvj : voteJust γ id (s.term + W64 1) id $$ []
  · unfold voteJust
    ileft
    iexists kv, false, F, F
    iframe Hvl Hcamp HrF Hvev Hcd
    isplitr
    · ipureintro
      refine ⟨HF.1, ?_⟩
      simp [plogUpToDate]
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  imod vote_insert γ id γv voted (s.term + W64 1) id Hname Hfree $$ Hinv Hvj Hvoted with
    ⟨Hvoted, #Hself⟩
  ihave #Hisvote : isVote γ id (s.term + W64 1) id $$ []
  · unfold isVote; iexists γv; iframe Hself; ipureintro; exact Hname
  -- (2026-10-19, witness support) the new term's lists
  imod wOwn_campaign γ id s (pbecomeCandidate id s) (by rfl)
    (by show uint.Z s.term < uint.Z (s.term + W64 1); word) (by rfl) (by rfl) $$ Hwg with Hwg
  imodintro
  isplitl [Hvoted Hlg Hlcm Hrd Hwg]
  rotate_left
  · iexists fp0
    iframe Hfr0
    rw [← HF0.2]
    iframe HcK Hcd
    ipureintro; exact HF0.1
  iapply ownRaftGhost_intro γ id _ γv (<[s.term + W64 1 := id]> voted) none Hname Hidnz Hmode $$
    Hvoted [] [] [] [] [] [Hlg] [] [] [] [] [Hlcm] [Hrd] [Hwg]
  · ipureintro
    refine ⟨fun t Ht => ?_, ?_⟩
    · show uint.Z t ≤ uint.Z (s.term + W64 1)
      by_cases htt : t = s.term + W64 1
      · subst htt; omega
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm htt)] at Ht
        have := Hhist.1 t Ht; omega
    · show (<[s.term + W64 1 := id]> voted) !! (s.term + W64 1) =
        (if id = W64 0 then none else some id)
      rw [GMap.lookup_insert_eq]; simp only [Hidnz, ↓reduceIte]
  · iapply (BigSepM.bigSepM_insert (Φ := fun t c => isVote (GF := GF) γ id t c) Hfree).2
    isplitr
    · iexact Hisvote
    · iexact Hfrags
  · rw [psendMsgs_outbox]; simp only [pbecomeCandidate]
    iapply outbox_app $$ Hout
    iapply outbox_app
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ m => isMessage (GF := GF) γ m)).2
      iapply isMessage_grant γ id id _ $$ Hisvote
    · iapply BigSepL.bigSepL_forall_elim
      iintro %k %x %Hk
      rw [List.getElem?_map] at Hk
      cases Hd : peers[k]? with
      | none => rw [Hd] at Hk; cases Hk
      | some dst =>
        rw [Hd] at Hk; cases Hk
        iapply isMessage_voteReq γ id dst _ _ F cl HF.2 $$ Hcamp Hcd
  · iapply tally_empty γ id _ (by rfl)
  · iapply leaderWit_nonleader γ id _ (by intro h; cases h)
  · iapply ownLogGhost_mono γ id (pbecomeCandidate id s) _ none (by rfl) (by rfl) (by rfl)
      (by intro h; cases h) (by intro h; exact ⟨h, rfl⟩) (by intro h; cases h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; intro _; exact fun h => Hidnz h.symm
  · ipureintro; intro h; cases h
  · iapply (BigSepM.bigSepM_insert (Φ := fun t c => voteJust (GF := GF) γ id t c) Hfree).2
    isplitr
    · iexact Hvj
    · iexact Hvrecs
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
  · wg_mono

/-- A ghost step with the commit invariant's registry half open (2026-10-14, stage R): its
contents `regsOwn` are threaded through, for the commits (`ownRaftGhost_step_commit`). -/
theorem regs_frame {A B C D : IProp GF} (γ : RaftNames)
    (h : ⊢ A -∗ B -∗ C ={⊤ \ ↑raftRegN}=∗ D) :
    ⊢ regsOwn γ -∗ A -∗ B -∗ C ={⊤ \ ↑raftRegN}=∗ regsOwn γ ∗ D := by
  iintro Hregs Ha Hb Hc
  imod h $$ Ha Hb Hc with Hd
  imodintro
  iframe Hregs Hd

/-- Opening the commit invariant's registry half around a ghost step, with one later credit
(2026-10-14, stage R): the step may commit several times (a derivation of the transitive
closure), each commit firing updates that live under the invariant's later, so the half stays
open across the whole step. -/
theorem regs_open (γ : RaftNames) (P Q : IProp GF) :
    ⊢ raftCommitInv γ -∗ £ 1 -∗ (regsOwn γ -∗ P ={⊤ \ ↑raftRegN}=∗ regsOwn γ ∗ Q) -∗ P ={⊤}=∗ Q := by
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

/-- The time receipt of a last index past the bootstrap log (`isEntry_receipt`). -/
theorem lastRec_receipt (γ : RaftNames) (L : Int) :
    ⊢ lastRec (GF := GF) γ L ==∗ ⧖ (L.toNat - γ.reBoot.length) := by
  unfold lastRec
  iintro (%H0 | ⟨%e, #He, %Hi⟩)
  · rw [H0, show (0 : Int).toNat - γ.reBoot.length = 0 by simp]
    iapply (preceipt_zero (GF := GF))
  · rw [← Hi]; iapply isEntry_receipt γ e $$ He

/-- The node's last index is `0` or has a record (2026-10-18, D19b stage 5): the last entry's
(`logRecs`), or the base's, a snapshot's entry (`isSnapMeta`); and it fits a word. What
`raft.Step` starts a step's receipt from (`lastRec_receipt`). -/
theorem ownRaftGhost_lastRec (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      lastRec γ (plogLastIndexZ s.base s.log) ∗ ⌜plogLastIndexZ s.base s.log < 2 ^ 64⌝ := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  iunfold ownLogGhost at Hlg
  icases Hlg with ⟨%γm, %terms, %γa, %acks, %fp, %γc, %camps, %γl, %vlogs, %γw, %wins, H⟩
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

/-- A step that creates no entry needs no receipt (2026-10-18, D19b stage 5). -/
theorem rcpt_frame {P : IProp GF} {k : Nat} (h : ⊢ P) : ⊢ ⧖ k -∗ P := by
  iintro -
  iapply h

/-- A step that consumes no proposal drops the received messages' tickets (D21 M6). -/
theorem tks_drop {k : Nat} {R A B T C D : IProp GF} {E : CoPset}
    (h : ⊢ ⧖ k -∗ R -∗ A -∗ B -∗ C ={E}=∗ D) : ⊢ ⧖ k -∗ R -∗ A -∗ B -∗ T -∗ C ={E}=∗ D := by
  iintro Hk Hr Ha Hb - Hc
  iapply h $$ Hk Hr Ha Hb Hc

/-! ### The witness messages' justifications (2026-10-19, witness support) -/

/-- What `ownLogGhost` keeps that the witness messages need, with it. -/
theorem ownLogGhost_wfacts (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) :
    ⊢ ownLogGhost (GF := GF) γ id s kl -∗
      (⌜LogOk s⌝ ∗ logRecs γ s.base s.log ∗ matchedOk γ s ∗
        ∃ fp, ⌜FullOk s.base fp⌝ ∗ logRecs γ base0 fp ∗ campOwn γ id s (fp ++ s.log)) ∗
      ownLogGhost γ id s kl := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %γa, %acks, %fp, %γc, %camps, %γl, %vlogs, %γw, %wins, H⟩
  iNamed H
  isplitr
  · isplitr; · ipureintro; exact Hlog_ok
    iframe Hrecs Hmatched
    iexists fp
    iframe Hfrecs Hcown
    ipureintro; exact Hfull.1
  iexists γm, terms, γa, acks, fp, γc, camps, γl, vlogs, γw, wins
  iframe % # ∗

/-- A leader's item of its current subterm has its current excluded voter. -/
theorem wOwn_item (γ : RaftNames) (id : w64) (s : PState) (i σ x : w64) (P : List EntryM) :
    s.role = .leader → σ = s.sub →
    ⊢ wOwn (GF := GF) γ id s -∗ subRec γ id s.term i σ x P -∗ ⌜x = s.rsx ∧ P = s.scp⌝ := by
  intro Hr Hσ
  unfold wOwn subRec
  iintro ⟨%γN, %tm, %HN, Ha, #Hf, %Hk, Hw⟩ ⟨%γN', %γes, %γg, %L, %HN', #Hfr, #Hlb, %HL⟩
  rw [HN] at HN'; cases HN'
  rw [wRole_leader s tm Hr]
  icases Hw with ⟨%γes', %γg', %Les, %HL', Hauth⟩
  obtain ⟨Htm, -, Hitems, -⟩ := HL'
  icases ghost_map_lookup $$ Ha Hfr with %Htm'
  have Heq : (γes', γg') = (γes, γg) := by
    have h1 : tm !! s.term = some (γes, γg) := Htm'
    rw [Htm] at h1; exact Option.some.inj h1
  cases Heq
  icases mono_list_auth_lb_valid $$ Hauth Hlb with %Hpre
  ipureintro
  have := (Hitems _ (Hpre.2.subset HL.1)).2.2 Hσ
  simp only [Prod.mk.injEq] at this; exact this

/-- (2026-10-20) `wOwn_item` at a node's ghost state. -/
theorem ownRaftGhost_item (γ : RaftNames) (id : w64) (s : PState) (i σ x : w64) (P : List EntryM)
    {md : Bool} (Hr : s.role = .leader) (Hσ : σ = s.sub) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ subRec γ id s.term i σ x P -∗ ⌜x = s.rsx ∧ P = s.scp⌝ := by
  iintro Hown #Hs
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  iapply wOwn_item γ id s i σ x P Hr Hσ $$ Hwg Hs

/-- (2026-10-20) `ownRaftGhost_isLeader`, keeping the ghost state. -/
theorem ownRaftGhost_isLeader_dup (γ : RaftNames) (id : w64) (s : PState) {md : Bool}
    (Hr : s.role = .leader) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ isLeader γ id s.term ∗ ownRaftGhost γ id s md := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  isplitr
  · rw [← leaderWit_leader γ id s Hr]; iexact Hlead
  iapply ownRaftGhost_intro γ id s γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags Hout Htally
    Hlead Hlg [] [] Hvrecs [] Hlcm Hrd Hwg
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok

/-- A candidate's granted list holds its granted votes. -/
theorem wOwn_grantLb (γ : RaftNames) (id : w64) (s : PState) (G : GSet w64) :
    s.role = .candidate → (∀ g, g ∈ G → g ∈ granted s.votes) →
    ⊢ wOwn (GF := GF) γ id s -∗ grantLb γ id s.term G ∗ wOwn γ id s := by
  intro Hr HG
  unfold wOwn
  iintro ⟨%γN, %tm, %HN, Ha, #Hf, %Hk, Hw⟩
  rw [wRole_cand s tm Hr]
  icases Hw with ⟨%γes, %γg, %Lg, %HL, Hg, He⟩
  obtain ⟨Htm, Hnone, Hiff⟩ := HL
  ihave #Hfr := BigSepM.bigSepM_lookup (PROP := IProp GF)
    (Φ := fun t (p : GName × GName) => iprop(t ↪[γN]□ p)) Htm $$ Hf
  icases persistent_entails_left (monoListLbOwn_get (GF := GF) γg 1 Lg) $$ Hg with ⟨Hg, #Hlb⟩
  isplitr
  · unfold grantLb
    iexists γN, γes, γg, Lg
    iframe Hfr Hlb
    ipureintro; exact ⟨HN, Hnone, fun g hg => (Hiff g).1 (HG g hg)⟩
  · iexists γN, tm
    iframe Ha Hf
    isplitr; · ipureintro; exact HN
    isplitr; · ipureintro; exact Hk
    rw [wRole_cand s tm Hr]
    iexists γes, γg, Lg
    iframe Hg He
    ipureintro; exact ⟨Htm, Hnone, Hiff⟩

/-- An entry of a term with a leader past the bootstrap log: its record's leader leads the term,
with the entry's item on its subterm list. -/
theorem isEntryR_sub (γ : RaftNames) (e : EntryM) (pt t : w64) :
    e.Term' = t → (γ.reBoot = [] ∨ 2 ≤ uint.Z t) →
    ⊢ isEntryR (GF := GF) γ e pt -∗
      ∃ ldr x P, isLeader γ ldr t ∗ subRec γ ldr t e.Index' e.Subterm' x P := by
  intro Ht Hb
  subst Ht
  unfold isEntryR
  iintro H
  icases H with (⟨%ldr, %γt, %b, %l0, %F0, #Hl, -, -, -, -, -, -, %x, %P, #Hs⟩ | ⟨%Hbr, -⟩)
  · iexists ldr, x, P; iframe Hl Hs
  · iexfalso; ipureintro
    obtain ⟨-, h2, h3, -⟩ := Hbr
    rcases Hb with h | h
    · rw [h] at h2; simp at h2
    · rw [h3] at h; revert h; word

/-- What a leader's witness request carries (`StepC.sendWApp`, `wJust`): the entry's item of its
subterm list, whose excluded voter is the one the rule reads (`exclOf`), the entry within its
log, and the replication set's voters' acknowledgements of it (`matchedOk`). Since 2026-10-20 at
the step's environment (`dynEnv`): the entry's subterm prefix's configuration is the step's
(`dynWit`), and in the dynamic mode the witness is one of its incoming voters (`Hwi`). -/
theorem ownRaftGhost_wapp (γ : RaftNames) (c : CfgM)
    (Hwi : γ.reDyn ≠ none → c.wit ∈ c.incoming) (id : w64) (s : PState)
    (i : w64) (e : EntryM) (vs : List w64) :
    s.role = .leader → (exclOf c s ≠ c.wit ∨ (s.rsx = W64 0 ∧ s.sub ≠ W64 0)) → exclOf c s ∈ c.incoming →
    plogEntryAt s.base s.log i = some e → e.Term' = s.term → e.Subterm' = s.sub →
    witnessWriteCount (size c.incoming) s.rsx ≤ size (ackedBy s i ∩ rsVoters c s) →
    vs ≡ₚ elements (rsVoters c s) →
    ⊢ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md -∗
      isMessage γ (Msg.mkV .wapp id c.wit s.term false i s.term s.sub (W64 0) [] vs []) ∗
      ownRaftGhost γ id s md := by
  intro Hr Hxw Hxin He Het Hes Hsz Hvs
  iintro #Henv Hown
  by_cases Hw : c.wit = γ.reWit ∧ γ.reWit ≠ W64 0
  rotate_left
  · isplitr
    · unfold isMessage; simp only [Hw, ↓reduceIte]; itrivial
    · iexact Hown
  obtain ⟨Hcw, Hwnz⟩ := Hw
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave #Hl : isLeader γ id s.term $$ []
  · rw [← leaderWit_leader γ id s Hr]; iexact Hlead
  icases ownLogGhost_wfacts γ id s kl $$ Hlg with ⟨⟨%Hlok, #Hrecs, #Hmatched, -⟩, Hlg⟩
  icases ownLogGhost_lead_prefix γ id s kl Hr $$ Hl Hlg with ⟨#Hpre, Hlg⟩
  -- the entry and its record
  have Hbi : uint.Z s.base.index' < uint.Z i := by
    unfold plogEntryAt at He; split at He
    · cases He
    · omega
  rw [plogEntryAt_lookup _ _ _ Hbi] at He
  have Hkl := (List.getElem?_eq_some_iff.mp He).1
  have Hil := uint_Z_lt i
  have Hrng : uint.Z s.base.index' + ((uint.Z i - uint.Z s.base.index' - 1).toNat : Int) + 1 <
      2 ^ 64 := by omega
  have Hei : e.Index' = i := by
    have := Hlok.1 _ _ He Hrng
    apply uint_Z_inj.mp; omega
  icases logRecs_elem γ s.base s.log _ e He Hrng $$ Hrecs with ⟨%pt, -, #Hre⟩
  ihave %Hbt := isLeader_boot γ id s.term $$ Hl
  have Hb : γ.reBoot = [] ∨ 2 ≤ uint.Z s.term := by
    by_cases h : γ.reBoot = []
    · exact Or.inl h
    · exact Or.inr (Hbt h)
  icases isEntryR_sub γ e pt s.term Het Hb $$ Hre with ⟨%ldr, %x, %P, #Hl', #Hsub⟩
  icases isLeader_unique γ id ldr s.term $$ Hl Hl' with %Hid
  subst Hid
  icases wOwn_item γ id s e.Index' e.Subterm' x P Hr Hes $$ Hwg Hsub with %Hxp
  obtain ⟨Hx, HPs⟩ := Hxp
  -- (2026-10-20) not of the first subterm, which excludes the witness itself
  icases wOwn_sub0 γ id s Hr $$ Hwg with %Hs0
  have Hσ0 : s.sub ≠ W64 0 := by
    rcases Hxw with h | ⟨-, h⟩
    · intro hz; have hx := Hs0 hz
      exact h (by simp only [exclOf, hx, ite_true])
    · exact h
  have Hxne : x ≠ γ.reWit := by
    intro heq
    rcases Hxw with h | ⟨h, -⟩
    · exact h (by simp only [exclOf, ← Hx, heq, if_neg Hwnz, Hcw])
    · exact Hwnz (heq.symm.trans (Hx.trans h))
  -- (2026-10-20) the entry's prefix's configuration is the step's; the witness is its voter
  have Hcwnz : c.wit ≠ W64 0 := by rw [Hcw]; exact Hwnz
  ihave %HcPw : ⌜CfgAt γ P c ∧ γ.reWit ∈ c.incoming⌝ $$ []
  · iunfold dynEnv at Henv
    icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, -, #HW⟩)
    · ipureintro
      refine ⟨CfgAt.of_static _ HC, ?_⟩
      rw [HC.1]
      rcases γ.reWit_ok with h | ⟨h, -⟩
      · exact absurd h Hwnz
      · exact h
    · iunfold dynWit at HW
      icases HW with ⟨-, -, %HL⟩
      ipureintro
      exact ⟨by rw [HPs]; exact HL Hr Hσ0 Hcwnz, by rw [← Hcw]; exact Hwi Hdyn⟩
  obtain ⟨HcP, HwI⟩ := HcPw
  have Hrs : rsVoters c s = c.incoming \ ({[γ.reWit]} ∪ {[if x = W64 0 then γ.reWit else x]}) := by
    unfold rsVoters exclOf; rw [Hcw, ← Hx]
  rw [Hrs] at Hsz Hvs
  unfold exclOf at Hxin
  rw [Hcw, ← Hx] at Hxin
  rw [← Hx] at Hsz
  ihave #Hacks : iprop([∗map] h ↦ _u ∈ toMap (ackedBy s i ∩ (c.incoming \ ({[γ.reWit]} ∪ {[if x = W64 0 then γ.reWit else x]}))),
      ∃ i', ⌜uint.Z i ≤ uint.Z i'⌝ ∗ ackReg (GF := GF) γ h s.term i') $$ []
  · rw [matchedOk_leader γ s Hr]
    iapply BigSepM.bigSepM_forall_elim
    iintro %v %u %Hv
    have Hv' : v ∈ ackedBy s i ∩ (c.incoming \ ({[γ.reWit]} ∪ {[if x = W64 0 then γ.reWit else x]})) :=
      (GMap.elem_of_gset _ _).mpr (by cases u; exact Hv)
    rw [GMap.elem_of_intersection, GMap.elem_of_difference, GMap.elem_of_union,
      GMap.elem_of_singleton, GMap.elem_of_singleton] at Hv'
    obtain ⟨Hva, -, Hvw⟩ := Hv'
    unfold ackedBy at Hva
    obtain ⟨j, Hj⟩ := (GMap.elem_of_dom _ _).mp Hva
    obtain ⟨Hj, Hle'⟩ := (GMap.mapLookup_filter_Some _ _ _ _).mp Hj
    have Hle : uint.Z i ≤ uint.Z j := by simpa using Hle'
    ihave #Hak := BigSepM.bigSepM_lookup (Φ := fun v j => isAcked (GF := GF) γ v s.term j) Hj
      $$ Hmatched
    iexists j
    isplitr; · ipureintro; exact Hle
    unfold isAcked
    icases Hak with (%H0 | #Hreg | ⟨%Hvw', -⟩)
    · iexfalso; ipureintro; have := uint_Z_nonneg s.base.index'; omega
    · iexact Hreg
    · iexfalso; ipureintro; exact Hvw (Or.inl Hvw'.1)
  isplitr
  · unfold isMessage
    simp only [Hcw, Hwnz, ne_eq, not_false_eq_true, _root_.and_self, ↓reduceIte]
    -- (2026-10-20) at the step's configuration, of the entry's item's prefix
    iexists x, P, c, ackedBy s i ∩ (c.incoming \ ({[γ.reWit]} ∪ {[if x = W64 0 then γ.reWit else x]}))
    isplitr
    · ipureintro
      refine ⟨trivial, fun v => ?_, Hvs.nodup_iff.mpr (GMap.NoDup_elements _)⟩
      rw [Hvs.mem_iff, GMap.elem_of_elements]
    unfold wJust
    isplitr
    · ipureintro
      refine ⟨Hwnz, HcP, Hcw, HwI, Hxin, Hxne, ?_, Hsz, ?_⟩
      · rw [GMap.elem_of_subseteq]; intro v hv
        rw [GMap.elem_of_intersection] at hv; exact hv.2
      refine ⟨?_, Hσ0⟩
      show 1 ≤ uint.Z i
      have := uint_Z_nonneg s.base.index'; omega
    isplitr
    · iexists id; iframe Hl; rw [← Hei, ← Hes]; iexact Hsub
    isplitr
    · unfold ackIn; iright; iexists id, s.base, s.log; iframe Hpre; ipureintro
      unfold plogLastIndexZ; omega
    · iexact Hacks
  iapply ownRaftGhost_intro γ id s γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags Hout Htally
    Hlead Hlg [] [] Hvrecs [] Hlcm Hrd Hwg
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok

/-- What a candidate's witness vote request carries (`StepC.askWitness`, `wVoteReq`): its
campaign (its full log), and its granted votes of the configuration, on its granted list. Since
2026-10-20 at the step's environment (`dynEnv`): the campaign prefix's configuration is the step's,
and in the dynamic mode the campaign's dynamic facts and its log's subterm prefixes (`dynWit`). -/
theorem ownRaftGhost_wvote (γ : RaftNames) (c : CfgM) (id : w64) (s : PState)
    (vs : List w64) (ls : w64) :
    s.role = .candidate →
    size c.incoming / 2 ≤ size (granted s.votes ∩ c.incoming) →
    (c.wit ∈ c.outgoing → size c.outgoing / 2 ≤ size (granted s.votes ∩ c.outgoing)) →
    vs ≡ₚ elements (domSet s.votes) →
    (ls = W64 0 ∨ ls = plogLastSub s.log) →
    ⊢ dynEnv γ id c s -∗ ownRaftGhost (GF := GF) γ id s md -∗
      isMessage γ (Msg.mkV .wvote id c.wit s.term false (plogLast s.base s.log).index'
        (plogLast s.base s.log).term' ls (W64 0) [] vs []) ∗
      ownRaftGhost γ id s md := by
  intro Hr Hsz Hszo Hvs Hls
  iintro #Henv Hown
  by_cases Hw : c.wit = γ.reWit ∧ γ.reWit ≠ W64 0
  rotate_left
  · isplitr
    · unfold isMessage; simp only [Hw, ↓reduceIte]; itrivial
    · iexact Hown
  obtain ⟨Hcw, Hwnz⟩ := Hw
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_wfacts γ id s kl $$ Hlg with
    ⟨⟨%Hlok, #Hrecs, -, %fp, %Hfp, #Hfrecs, #Hcown⟩, Hlg⟩
  rw [campOwn_cand γ id s _ Hr]
  have HG : ∀ g, g ∈ granted s.votes → g ∈ granted s.votes := fun _ h => h
  icases wOwn_grantLb γ id s (granted s.votes) Hr HG $$ Hwg with ⟨#Hglb, Hwg⟩
  isplitr
  · unfold isMessage
    simp only [Hcw, Hwnz, ne_eq, not_false_eq_true, _root_.and_self, ↓reduceIte]
    unfold wVoteReq
    iunfold isCamp at Hcown
    icases Hcown with ⟨%k, #HcK⟩
    -- (2026-10-20) the step's configuration, of the campaign's committed prefix; dynamic, the
    -- campaign's dynamic facts and its log's subterm prefixes
    ihave #HKc : ⌜CfgAt γ ((fp ++ s.log).take (uint.Z k).toNat) c⌝ ∗
        dynOn γ iprop(campDyn γ id s.term (fp ++ s.log) ∗ entWit γ (fp ++ s.log) k) $$ []
    · iunfold dynEnv at Henv
      icases Henv with (%HC | ⟨%Hdyn, %fpR, %aR, %HR, #HrR, #HcR, #HW⟩)
      · isplitr; · ipureintro; exact CfgAt.of_static _ HC
        iapply dynOn_static γ _ HC.2.2
      · icases FullOk_unique γ s.base fpR fp HR.1 Hfp $$ HrR Hfrecs with %Heq
        ihave #HcR' := HcR $$ %Hr
        icases isCampK_agree γ id s.term _ _ _ _ $$ HcK HcR' with %Hag
        obtain ⟨-, Hkk⟩ := Hag
        iunfold dynWit at HW
        icases HW with ⟨#HE, #HCd, -⟩
        ihave #HCd' := HCd $$ %Hr
        rw [Hkk, ← Heq]
        isplitr
        · ipureintro; rw [← HR.2.2.2.2.2 Hr]; exact HR.2.2.2.1
        unfold dynOn; iright
        iframe HCd' HE
    icases HKc with ⟨%HKcfg, #HKd⟩
    iexists (fp ++ s.log), k, c, granted s.votes
    iframe HcK Hglb HKd
    isplitr
    · iapply logRecs_full γ s.base fp s.log Hfp $$ Hfrecs Hrecs
    isplitr
    · ipureintro
      refine ⟨by rw [full_last _ _ _ Hfp], ?_, HKcfg, fun g hg => ?_, Hsz,
        fun h => Hszo (by rw [Hcw]; exact h)⟩
      · rcases Hls with Hls | Hls
        · exact Or.inl Hls
        subst Hls
        unfold plogLastSub
        cases h : s.log.getLast? with
        | none => exact Or.inl rfl
        | some e => exact Or.inr ⟨e, by simp [List.getLast?_append, h], rfl⟩
      · rw [Hvs.mem_iff, GMap.elem_of_elements, GMap.elem_of_dom]
        exact ⟨true, (elem_of_granted _ _).mp hg⟩
    · iapply BigSepM.bigSepM_forall_elim
      iintro %g %u %Hg
      have Hg' : g ∈ granted s.votes := (GMap.elem_of_gset _ _).mpr (by cases u; exact Hg)
      iapply BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v s.term id)
        ((GMap.elem_of_gset _ _).mp Hg') $$ Htally
  iapply ownRaftGhost_intro γ id s γv voted kl Hname Hidnz Hmode $$ Hvoted [] Hfrags Hout Htally
    Hlead Hlg [] [] Hvrecs [] Hlcm Hrd Hwg
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok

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
    ⊢ ⧖ (B.toNat - γ.reBoot.length) -∗ regsOwn γ -∗ ([∗list] m ∈ recv, isMessage (GF := GF) γ m) -∗
      rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗
      ownRaftGhost γ id s md ={⊤ \ ↑raftRegN}=∗
      regsOwn γ ∗ ownRaftGhost γ id s' md := by
  intro Hstep
  induction Hstep with
  | refl s =>
    iintro #Hrc Hregs _ - - Hown
    imodintro; iframe Hregs Hown
  | trans s0 r1 s1 r2 s2 _ _ IH1 IH2 =>
    iintro #Hrc Hregs Hrecv Hcr Htk Hown
    icases (BigSepL.bigSepL_append (Φ := fun _ m => isMessage (GF := GF) γ m)).1 $$ Hrecv with
      ⟨Hr1, Hr2⟩
    rw [rdCount_append]
    icases (rdCred_split γ (rdCount r1) (rdCount r2)).1 $$ Hcr with ⟨Hc1, Hc2⟩
    icases (msgsTks_app γ r1 r2).1 $$ Htk with ⟨Ht1, Ht2⟩
    imod IH1 $$ Hrc Hregs Hr1 Hc1 Ht1 Hown with ⟨Hregs, Hown⟩
    iapply IH2 $$ Hrc Hregs Hr2 Hc2 Ht2 Hown
  | higherTerm m s Hlt Hto Hfl =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_higherTerm γ id m s Hlt Hto Hfl)))
  | campaign s peers cl Hrole Hin Hnw Hperm =>
    iintro #Hrc Hregs Hr Hc - Hown
    imod ownRaftGhost_step_campaign γ c id s peers cl Hrole Hin Hnw Hperm $$ [] Hr Hc Hown
      with ⟨Hown, -⟩
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hregs Hown
  | grantVote m s Hty Hto Hfrom Hterm Hcan Hutd =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_grantVote γ id m s Hty Hto Hfrom Hterm Hcan Hutd)))
  | rejectVote m s Hty Hto =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_rejectVote γ id m s Hty Hto)))
  | recordVote m s Hty Hto Hterm Hrole =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_recordVote γ id m s Hty Hto Hterm Hrole)))
  | win s mt ms Hrole Hq Hnw Hmt Hms Hsn =>
    iintro #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_win γ c id s mt ms (B.toNat - γ.reBoot.length) Hrole Hq (by omega)
      Hmt Hms (fun h => absurd HC.2.2 h)
      (fun m hm hs T hT => ⟨(HT T hT).2,
        (GMap.elem_of_subseteq _ _).1 (HT T hT).1 _ (Hsn m hm hs)⟩) (by omega) $$ Hrc [] Hown
      with Hown
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hregs Hown
  | lose s Hrole Hnq =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_lose γ c id s Hrole Hnq)))
  | drain s o' Hsub =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_drain γ id s o' Hsub)))
  | appAccept m s lastnewi es' Hty _ Hfid Hterm Hrole Hcm Happ _ =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_app_accept γ id s m lastnewi es' Hty Hfid Hterm Hrole Hcm Happ $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | appStale m s Hty _ Hfid Hterm Hrole _ =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_app_stale γ id s m Hty Hfid Hterm Hrole $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | appReject m s hint hintterm Hty _ Hfid _ Hrole Hle Hnm Hh =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_app_reject γ id s m hint hintterm Hty Hfid Hrole Hle Hnm Hh $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | heartbeat m s Hty Hto Hfid Hterm Hrole Hcm =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_heartbeat γ id s m Hty Hto Hterm Hfid Hrole Hcm $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | beat s ms Hrole Hms Hctx =>
    iintro #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_beat γ id s ms Hrole Hms Hctx $$ Hown with Hown
    imodintro; iframe Hregs Hown
  | appResp m s x Hty _ Hterm Hrole Hrej Hx =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_app_resp γ id s m x Hty Hterm Hrole Hrej Hx $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | reMatch s mt Hrole Hmt =>
    iintro #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_rematch γ id s mt Hrole Hmt $$ Hown with Hown
    imodintro; iframe Hregs Hown
  | commit s n Hrole Hlt Hle Htm Hq =>
    iintro #Hrc Hregs _ - - Hown
    iapply ownRaftGhost_step_commit γ c id s n Hrole Hlt Hle Htm Hq $$ [] Hregs Hown
    iapply dynEnv_static γ id c s HC
  | sendApps s ms Hrole Hms Hsn =>
    iintro #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_send_apps γ c id s ms Hrole Hms (fun h => absurd HC.2.2 h)
      (fun m hm hs T hT => ⟨(HT T hT).2,
        (GMap.elem_of_subseteq _ _).1 (HT T hT).1 _ (Hsn m hm hs)⟩) $$ [] Hown
      with Hown
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hregs Hown
  | propose m s ents Hty Hents Hrole Hnw =>
    iintro #Hrc Hregs Hrecv - Htk Hown
    ihave #Hm := recv_one $$ Hrecv
    iunfold isMessage at Hm
    rw [Hty]
    icases Hm with ⟨-, #Hed⟩
    ihave #Hed' := propData_propRepl γ _ _ Hents $$ Hed
    -- (2026-10-19, D21 M6) the proposal's tickets, for its entries' indices
    ihave Htk := (msgsTks_singleton γ m).1 $$ Htk
    iunfold msgTks at Htk
    rw [if_pos Hty]
    ihave Htk' := entTk_propRepl γ _ _ Hents $$ Htk
    imod ownRaftGhost_step_propose (GF := GF) (md := md) γ id s ents
      (B.toNat - γ.reBoot.length) s.sub Hrole rfl (by omega) (by omega) $$ Hrc Hed' Htk' Hown
      with Hown
    imodintro; iframe Hregs Hown
  | propForward m s Hty _ _ =>
    iintro #Hrc Hregs Hrecv - Htk Hown
    ihave #Hm := recv_one $$ Hrecv
    ihave Htk := (msgsTks_singleton γ m).1 $$ Htk
    imod ownRaftGhost_step_prop_forward γ id s m Hty $$ Hm Htk Hown with Hown
    imodintro; iframe Hregs Hown
  | snapRestore m s Hty _ Hfid Hterm Hrole Hlt Hnm =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_snap_restore γ id s m Hty Hfid Hterm Hrole Hlt Hnm $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | snapFastfwd m s Hty _ Hfid Hterm Hrole Hlt Hmt =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_snap_fastfwd γ id s m Hty Hfid Hterm Hrole Hlt Hmt $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | snapStale m s Hty _ Hfid Hterm Hrole _ =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_snap_stale γ id s m Hty Hfid Hterm Hrole $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | takeReads s =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_takeReads γ id s)))
  | sendFree s m Hfree Hfrom =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_sendFree γ id s m Hfree Hfrom)))
  | newSub s x P Hrole _ _ Hsub Hnw =>
    -- (2026-10-19, witness support) `propose` of the empty entry, at the next subterm (its
    -- prefix `P` free: the static configuration is every prefix's)
    iintro #Hrc Hregs _ - - Hown
    ihave Hown := ownRaftGhost_sub γ id s (s.sub + W64 1) x P (by word) $$ Hown
    have Hp := ownRaftGhost_step_propose (GF := GF) (md := md) γ id
      { s with sub := s.sub + W64 1, rsx := x, scp := P } [zero_val EntryM]
      (B.toNat - γ.reBoot.length) (s.sub + W64 1) Hrole rfl
      (by simp only [List.length_singleton]; show plogLastIndexZ s.base s.log + 1 < 2 ^ 64; omega)
      (by simp only [List.length_singleton]; show plogLastIndexZ s.base s.log + 1 ≤ _; omega)
    simp only [List.mapIdx_cons, List.mapIdx_nil] at Hp
    rw [show plastIndex { s with sub := s.sub + W64 1, rsx := x, scp := P } = plastIndex s from rfl] at Hp
    imod Hp $$ Hrc [] [] Hown with Hown
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ (e : EntryM) => propData (GF := GF) γ e)).2
      iapply propData_zero
    · iapply (BigSepL.bigSepL_singleton (Φ := fun _ (e : EntryM) => entTk (GF := GF) γ e)).2
      unfold entTk; simp only [show (zero_val EntryM).Data' = [] from rfl, ne_eq, not_true_eq_false,
        _root_.and_false, ↓reduceIte]; iempintro
    imodintro; iframe Hregs Hown
  | sendWApp s i e vs Hr _ Hxw Hxin He Het Hes Hsz Hvs =>
    iintro #Hrc Hregs Hrecv Hcr - Hown
    ihave #Henv : dynEnv γ id c s $$ []
    · iapply dynEnv_static γ id c s HC
    icases ownRaftGhost_wapp γ c (fun h => absurd HC.2.2 h) id s i e vs Hr Hxw Hxin He Het Hes
      Hsz Hvs $$ Henv Hown with ⟨#Hm, Hown⟩
    imod ownRaftGhost_step_sendW γ id s
      (Msg.mkV .wapp id c.wit s.term false i s.term s.sub (W64 0) [] vs []) (Or.inl rfl)
      $$ Hm Hrecv Hcr Hown with Hown
    imodintro; iframe Hregs Hown
  | askWitness s vs ls Hr _ Hsz Hszo Hvs Hls =>
    iintro #Hrc Hregs Hrecv Hcr - Hown
    ihave #Henv : dynEnv γ id c s $$ []
    · iapply dynEnv_static γ id c s HC
    icases ownRaftGhost_wvote γ c id s vs ls Hr Hsz Hszo Hvs Hls $$ Henv Hown with ⟨#Hm, Hown⟩
    imod ownRaftGhost_step_sendW γ id s
      (Msg.mkV .wvote id c.wit s.term false (plogLast s.base s.log).index'
        (plogLast s.base s.log).term' ls (W64 0) [] vs []) (Or.inr (Or.inl rfl))
      $$ Hm Hrecv Hcr Hown with Hown
    imodintro; iframe Hregs Hown
  | sendWPre s m _ Hty _ =>
    iintro #Hrc Hregs Hrecv Hcr - Hown
    imod ownRaftGhost_step_sendW γ id s m (Or.inr (Or.inr Hty)) $$ [] Hrecv Hcr Hown with Hown
    · unfold isMessage; rw [Hty]; exact true_intro
    imodintro; iframe Hregs Hown
  | abandon s Hrole =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_abandon γ id s Hrole)))
  | zeroAck s dst =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_zeroAck γ id s dst)))
  | stepDown s Hrole =>
    exact tks_drop (rcpt_frame (regs_frame γ (ownRaftGhost_step_stepDown γ id s Hrole)))
  | readFwd m s Hty Hrole Hlead =>
    iintro #Hrc Hregs Hrecv Hcr - Hown
    ihave #Hm := recv_one $$ Hrecv
    rw [show rdCount [m] = 1 by simp [rdCount_singleton, Hty]]
    imod ownRaftGhost_step_read_fwd γ id s m Hty Hrole Hlead $$ Hm Hcr Hown with Hown
    imodintro; iframe Hregs Hown
  | readPend m s pm Hty Hrole Hsrc =>
    iintro #Hrc Hregs Hrecv Hcr - Hown
    ihave #Hm := recv_one $$ Hrecv
    rw [show rdCount [m] = 1 by simp [rdCount_singleton, Hty]]
    imod ownRaftGhost_step_read_pend γ id s m pm Hty Hrole $$ Hm Hcr Hown with Hown
    imodintro; iframe Hregs Hown
  | readArrive m s Hty Hrole Hct =>
    iintro #Hrc Hregs Hrecv Hcr - Hown
    ihave #Hm := recv_one $$ Hrecv
    rw [show rdCount [m] = 1 by simp [rdCount_singleton, Hty]]
    imod ownRaftGhost_step_read_arrive γ id s m Hty Hrole Hct $$ Hm Hcr Hown with Hown
    imodintro; iframe Hregs Hown
  | readRelease s Hrole Hct =>
    iintro #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_read_release γ id s Hrole Hct $$ Hown with Hown
    imodintro; iframe Hregs Hown
  | readAck m s N Hty Hto Hterm Hrole Hctx HN =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_read_ack γ c id s m N Hty Hto Hterm Hrole Hctx HN $$ [] Hm Hown with Hown
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hregs Hown
  | readState m s e Hty He =>
    iintro #Hrc Hregs Hrecv - - Hown
    ihave #Hm := recv_one $$ Hrecv
    imod ownRaftGhost_step_read_state γ id s m e Hty He $$ Hm Hown with Hown
    imodintro; iframe Hregs Hown
  | readSingle m s Hty Hrole Hct Hsg =>
    iintro #Hrc Hregs Hrecv Hcr - Hown
    ihave #Hm := recv_one $$ Hrecv
    rw [show rdCount [m] = 1 by simp [rdCount_singleton, Hty]]
    imod ownRaftGhost_step_read_single γ c id s m Hty Hrole Hct Hsg $$ [] Hm Hcr Hown with Hown
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hregs Hown
  | readReleaseSingle s Hrole Hct Hsg =>
    iintro #Hrc Hregs _ - - Hown
    imod ownRaftGhost_step_read_release_single γ c id s Hrole Hct Hsg $$ [] Hown with Hown
    · iapply dynEnv_static γ id c s HC
    imodintro; iframe Hregs Hown

/-- The refinement (see `ownRaftGhost_stepC_in`), at `⊤`, given one later credit (2026-10-14,
stage R): the commit invariant's registry half opened around the step (`regs_open`). -/
theorem ownRaftGhost_stepC (γ : RaftNames) (c : CfgM) (HC : CfgStatic γ c) (id : w64)
    (HT : TrackedOk γ c id)
    (B : Int) (HB : B < 2 ^ 64) (s : PState) (recv : List Msg) (s' : PState) :
    StepC c id B s recv s' →
    ⊢ ⧖ (B.toNat - γ.reBoot.length) -∗ ([∗list] m ∈ recv, isMessage (GF := GF) γ m) -∗
      rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗ £ 1 -∗
      ownRaftGhost γ id s md ={⊤}=∗
      ownRaftGhost γ id s' md := by
  intro Hstep
  iintro #Hrc Hrecv Hcr Htk Hlc Hown
  ihave #Hinv := ownRaftGhost_inv_md γ id s $$ Hown
  iapply regs_open γ iprop(([∗list] m ∈ recv, isMessage (GF := GF) γ m) ∗
      rdCred γ (rdCount recv) ∗ msgsTks γ recv ∗ ownRaftGhost γ id s md) (ownRaftGhost γ id s' md)
    $$ Hinv Hlc [] [Hrecv Hcr Htk Hown]
  · iintro Hregs ⟨Hrecv, Hcr, Htk, Hown⟩
    iapply ownRaftGhost_stepC_in γ c HC id HT B HB s recv s' Hstep $$ Hrc Hregs Hrecv Hcr Htk Hown
  · iframe Hrecv Hcr Htk Hown

end ghost

end EtcdGrove
end Perennial
