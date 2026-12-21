/-
(hraft_robust R4a: over the crash views; wip.) Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/Raft__appendEntries.lean (241f27e).
-/
/-
The proof of `raft.(*Raft).appendEntries`: the protocol steps of a follower handling a valid
AppendEntries request — `setTerm` (at the `currentTerm` store), `truncate` (at the log store's
`DeleteRange`), `followerStore` (at `StoreLogs`), `ack` (before responding success),
`learnCommit` + `setCidx` (at `setCommitIndex`, up to the last index the request vouches for).
-/
module

public import Proof.AbstractBullets
public import Hraft.Spec.github_com.hashicorp.raft.Raft__appendEntries
public import Hraft.Spec.github_com.hashicorp.raft.Raft__getRPCHeader
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getCurrentTerm
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getLastIndex
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getState
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setState
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setCurrentTerm
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLeader
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getLastEntry
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getLastSnapshot
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getLastLog
public import Hraft.Spec.github_com.hashicorp.raft.raftState__setLastLog
public import Hraft.Spec.github_com.hashicorp.raft.Raft__tryStageCommitIndex
public import Hraft.Spec.github_com.hashicorp.raft.Raft__processConfigurationLogEntry
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getCommitIndex
public import Hraft.Spec.github_com.hashicorp.raft.raftState__setCommitIndex
public import Hraft.Spec.github_com.hashicorp.raft.min
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setCommittedConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLatestConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.Raft__processLogs
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLastContact
public import Hraft.Spec.github_com.hashicorp.raft.RPC__Respond
public import Hraft.Proof.github_com.hashicorp.raft.handlers.Base
public import Hraft.Proof.github_com.hashicorp.raft.DurHelpers
public import Hraft.Proof.github_com.hashicorp.raft.handlers.CfgLog
public import Perennial.Spec.sync.atomic.Bool__Load
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -6% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 1.7s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

open github_com.hashicorp.raft proto gprot

namespace github_com.hashicorp.raft
namespace aeCfg

/-- The leader arm of `mainOwnAt` (state `st`, term `T`, log `L`, commit index `c`, FSM position
`a`, the configurations' indexes `cidx`, `li`). -/
def stArm (γ : GNames) (i : SID) (st : w32) (T : Nat) (L : RLog) (c a : Nat) (cidx li : w64) :
    IProp GF :=
  iprop(⌜st ≠ stLeader⌝ ∨ leaderIs γ T i ∗ (∃ m : Nat, pubHalf γ i T m ∗ ⌜m ≤ a⌝) ∗
      ccfgOwn γ i T (lastCfgIdx L) ∗
      ∃ n0 : Nat, len0Is γ T n0 ∗
        (⌜c ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ T k p ∗ ⌜c ≤ k⌝ ∗ pubLe γ T c) ∗
        (⌜cidx ≠ li ∨ uint.nat li ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ T k p ∗ ⌜uint.nat li ≤ k⌝))

/-- The persistent facts of the `configurations` field over the log `L` scanned up to `n`
(`mainOwnAt`'s at `n = |L|`). -/
def cfgFacts (γ : GNames) (L : RLog) (n a T : Nat) (cfg ccfg : Configuration) (cidx li : w64) :
    IProp GF :=
  iprop(cfgAtIs γ L (uint.nat li) cfg ∗ cfgAtIs γ L (uint.nat cidx) ccfg ∗
    ⌜uint.nat li = lastCfgIdx (L.take n) ∧
      (cidx = li ∨ (uint.nat cidx = lastCfgIdx (L.take (uint.nat li - 1)) ∧ a < uint.nat li))⌝ ∗
    cmtIdx γ T L (uint.nat cidx))

instance cfgFacts_persistent γ L n a T cfg ccfg cidx li :
    Persistent (cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li) := by
  unfold cfgFacts; infer_instance

theorem cfgAtIs_congr (γ : GNames) (L L2 : RLog) (p : Nat) (c : Configuration)
    (h : ent L2 p = ent L p) : cfgAtIs (GF := GF) γ L p c ⊢ cfgAtIs γ L2 p c := by
  unfold cfgAtIs
  iintro (H | ⟨%ss, %e, Hv, %He⟩)
  · ileft; iexact H
  · iright; iexists ss, e; iframe Hv; ipureintro; rw [h]; exact He

theorem cfgAtIs_le (γ : GNames) (L : RLog) (p : Nat) (c : Configuration) :
    cfgAtIs (GF := GF) γ L p c ⊢ ⌜p ≤ L.length⌝ := by
  unfold cfgAtIs
  iintro (⟨%H, -⟩ | ⟨%ss, %e, -, %He⟩)
  · ipureintro; omega
  · ipureintro
    have h := He.2.1
    unfold ent at h; split at h
    · simp at h
    · have := (List.getElem?_eq_some_iff.1 h).1; omega

/-- The initial facts (`mainOwnAt`'s, at the request's term `T ≥ s.term`). -/
theorem cfgFacts_init (γ : GNames) (L : RLog) (a T T0 : Nat) (cfg ccfg : Configuration) (cidx li : w64)
    (hT : T0 ≤ T)
    (hcc : uint.nat li = lastCfgIdx L ∧
      (cidx = li ∨ (uint.nat cidx = lastCfgIdx (L.take (uint.nat li - 1)) ∧ a < uint.nat li))) :
    cfgAtIs (GF := GF) γ L (uint.nat li) cfg ∗ cfgAtIs γ L (uint.nat cidx) ccfg ∗
      cmtIdx γ T0 L (uint.nat cidx) ⊢ cfgFacts γ L L.length a T cfg ccfg cidx li := by
  iintro ⟨#H1, #H2, #H3⟩
  unfold cfgFacts
  iframe H1 H2
  isplitr
  · ipureintro; rw [List.take_length]; exact hcc
  iapply cmtIdx_mono γ T0 T L L _ hT rfl $$ H3

/-- Everything is unchanged in a later term. -/
theorem cfgFacts_term (γ : GNames) (L : RLog) (n a T T' : Nat) (cfg ccfg : Configuration) (cidx li : w64)
    (hT : T ≤ T') :
    cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li ⊢ cfgFacts γ L n a T' cfg ccfg cidx li := by
  unfold cfgFacts
  iintro ⟨#H1, #H2, %H, #H3⟩
  iframe H1 H2
  isplitr; · ipureintro; exact H
  iapply cmtIdx_mono γ T T' L L _ hT rfl $$ H3

/-- Appending entries after the scanned prefix. -/
theorem cfgFacts_append (γ : GNames) (L X : RLog) (a T : Nat) (cfg ccfg : Configuration) (cidx li : w64) :
    cfgFacts (GF := GF) γ L L.length a T cfg ccfg cidx li ⊢
      cfgFacts γ (L ++ X) L.length a T cfg ccfg cidx li := by
  unfold cfgFacts
  iintro ⟨#H1, #H2, %H, #H3⟩
  ihave %hl1 := cfgAtIs_le γ L _ cfg $$ H1
  ihave %hl2 := cfgAtIs_le γ L _ ccfg $$ H2
  isplitr
  · iapply cfgAtIs_congr γ L _ _ cfg (ent_append_of_le L X _ hl1) $$ H1
  isplitr
  · iapply cfgAtIs_congr γ L _ _ ccfg (ent_append_of_le L X _ hl2) $$ H2
  isplitr
  · ipureintro
    rw [List.take_left' rfl]
    refine ⟨by rw [List.take_length] at H; exact H.1, ?_⟩
    rcases H.2 with h | ⟨h1, h2⟩
    · left; exact h
    · right; refine ⟨?_, h2⟩
      rw [h1, List.take_append_of_le_length (by omega)]
  iapply cmtIdx_mono γ T T L (L ++ X) _ (Nat.le_refl _) (ent_append_of_le L X _ hl2) $$ H3

/-- A truncation above the latest configuration. -/
theorem cfgFacts_trunc (γ : GNames) (L : RLog) (m a T : Nat) (cfg ccfg : Configuration) (cidx li : w64)
    (hm : uint.nat li ≤ m) :
    cfgFacts (GF := GF) γ L L.length a T cfg ccfg cidx li ⊢
      cfgFacts γ (L.take m) (L.take m).length a T cfg ccfg cidx li := by
  unfold cfgFacts
  iintro ⟨#H1, #H2, %H, #H3⟩
  rw [List.take_length] at H
  have hci : uint.nat cidx ≤ uint.nat li := by
    rcases H.2 with h | ⟨h1, -⟩
    · exact Nat.le_of_eq (congrArg _ h)
    · rw [h1, H.1]
      have := lastCfgIdx_le_length (L.take (lastCfgIdx L - 1))
      simp only [List.length_take] at this; omega
  isplitr
  · iapply cfgAtIs_congr γ L _ _ cfg (ent_take_of_le L m _ hm) $$ H1
  isplitr
  · iapply cfgAtIs_congr γ L _ _ ccfg (ent_take_of_le L m _ (by omega)) $$ H2
  isplitr
  · ipureintro
    rw [List.take_length]
    refine ⟨by rw [lastCfgIdx_take_of_le L m (by rw [← H.1]; exact hm)]; exact H.1, ?_⟩
    rcases H.2 with h | ⟨h1, h2⟩
    · left; exact h
    · right; refine ⟨?_, h2⟩
      rw [h1, List.take_take, Nat.min_eq_left (by omega)]
  iapply cmtIdx_mono γ T T L (L.take m) _ (Nat.le_refl _) (ent_take_of_le L m _ (by omega)) $$ H3

/-- The rollback: a truncation at `m` in `[cidx, li)`; the latest becomes the committed one. -/
theorem cfgFacts_rollback (γ : GNames) (L : RLog) (m a T : Nat) (cfg ccfg : Configuration) (cidx li : w64)
    (hc : uint.nat cidx ≤ m) (hm : m < uint.nat li) :
    cfgFacts (GF := GF) γ L L.length a T cfg ccfg cidx li ⊢
      cfgFacts γ (L.take m) (L.take m).length a T ccfg ccfg cidx cidx := by
  unfold cfgFacts
  iintro ⟨#H1, #H2, %H, #H3⟩
  rw [List.take_length] at H
  have hne : cidx ≠ li := by intro h; rw [h] at hc; omega
  have h1 : uint.nat cidx = lastCfgIdx (L.take (lastCfgIdx L - 1)) := by
    rcases H.2 with h | ⟨h1, -⟩
    · exact absurd h hne
    · rw [h1, H.1]
  isplitr
  · iapply cfgAtIs_congr γ L _ _ ccfg (ent_take_of_le L m _ hc) $$ H2
  isplitr
  · iapply cfgAtIs_congr γ L _ _ ccfg (ent_take_of_le L m _ hc) $$ H2
  isplitr
  · ipureintro
    rw [List.take_length]
    refine ⟨?_, Or.inl rfl⟩
    rw [lastCfgIdx_take_rollback L m (by rw [← h1]; exact hc) (by rw [← H.1]; exact hm), h1]
  iapply cmtIdx_mono γ T T L (L.take m) _ (Nat.le_refl _) (ent_take_of_le L m _ hc) $$ H3

/-- The scan of an entry that is no configuration entry. -/
theorem cfgFacts_step_other (γ : GNames) (L : RLog) (n a T : Nat) (cfg ccfg : Configuration)
    (cidx li : w64) (e : Entry) (he : ent L (n + 1) = some e) (hk : e.kind ≠ kConfig) :
    cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li ⊢ cfgFacts γ L (n + 1) a T cfg ccfg cidx li := by
  unfold cfgFacts
  iintro ⟨#H1, #H2, %H, #H3⟩
  iframe H1 H2 H3
  ipureintro
  rw [lastCfgIdx_take_succ L n e he, if_neg hk]
  exact H

/-- The scan of a configuration entry at `n + 1` (`processConfigurationLogEntry`): the latest becomes
the committed configuration (committed by `cfgPrevCommitted`), the entry the latest. -/
theorem cfgFacts_step_cfg (γ : GNames) (L : RLog) (n a T : Nat) (cfg ccfg c : Configuration)
    (cidx li : w64) (e : Entry) (ss : List Server) (he : ent L (n + 1) = some e)
    (hk : e.kind = kConfig) (hd : e.data = encodeServers ss) (hss : srvsOk γ ss) (ha : a < n + 1)
    (hn : n + 1 < 2 ^ 64) :
    cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li ∗ c.Servers' ↦*□ ss ∗
      cmtIdx γ T L (lastCfgIdx (L.take n)) ⊢
      cfgFacts γ L (n + 1) a T c cfg li (W64 (n + 1 : Nat)) := by
  unfold cfgFacts
  iintro ⟨⟨#H1, #H2, %H, #H3⟩, #Hc, #Hp⟩
  have hw : uint.nat (W64 (n + 1 : Nat)) = n + 1 := by word
  rw [hw]
  isplitr
  · unfold cfgAtIs
    iright
    iexists ss, e
    unfold cfgVal
    iframe Hc
    ipureintro; exact ⟨hss, by omega, he, hk, hd⟩
  iframe H1
  isplitr
  · ipureintro
    rw [lastCfgIdx_take_succ L n e he, if_pos hk]
    refine ⟨rfl, Or.inr ⟨?_, ha⟩⟩
    rw [Nat.add_sub_cancel]; exact H.1
  rw [H.1]; iexact Hp

/-- Reassembling `mainOwnAt` from the leader arm and the configurations' facts. -/
theorem mainOwnAtG_ae (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32)
    (a : Nat) (sst : StableAbs) (g : w64) (cfg ccfg : Configuration) (cidx li : w64) (lch : Loc)
    (γl : ChanNames) (bs : List Bool) (c : Nat) (hvm : voteMatches sst s) (hg : uint.nat g ≤ s.dur.1)
    (ha : a ≤ s.dur.1 ∧ s.cidx ≤ a) (hc : c ≤ a)
    (hcap : sint.Z γl.chanCap = 1 ∧ bs.length ≤ 1) (P : IProp GF) :
    srvV rc s ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗ stVS rc sst g ∗
      ghostVar rc.names.lastLog (1 : Qp).half (s.log.length, lastTerm s.log) ∗
      ghostVar rc.dur.role (1 : Qp).half st ∗ stArm γ i st s.term s.log s.cidx a cidx li ∗
      monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
      fsmProd γ rc a ∗ r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li ∗
      cfgFacts γ s.log s.log.length a s.term cfg ccfg cidx li ∗
      r.[Raft, go!"leaderCh"] ↦□ lch ∗ isChan lch γl Bool ∗
      ownChan γl Bool (.Buffered bs) ∗
      verifyRegistry γ rc i ∗
      ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
      monoNatAuthOwn rc.dur.comp (1 : Qp).half c ∗ P ⊢ mainOwnAtG r γ rc i s st P := by
  iintro ⟨Hs, Hpw, HS, Hll, Hst, Hstl, Happ, Hprod, Hcfgs, Hcf, #Hlch, #Hlchan, Hlown, Hvreg, Hpd,
    Hcomp, Htn⟩
  unfold cfgFacts stArm
  icases Hcf with ⟨#H1, #H2, %H, #H3⟩
  rw [List.take_length] at H
  iapply mainOwnAtG_intro' r γ rc i s st a sst g cfg ccfg cidx li lch γl bs c hvm hg ha hc H hcap P
  iframe
  iframe #

/-- A later FSM position (`processLogs`), below the latest configuration if it is not committed. -/
theorem cfgFacts_mono_a (γ : GNames) (L : RLog) (n a a' T : Nat) (cfg ccfg : Configuration)
    (cidx li : w64) (h : a < uint.nat li → a' < uint.nat li) :
    cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li ⊢ cfgFacts γ L n a' T cfg ccfg cidx li := by
  unfold cfgFacts
  iintro ⟨#H1, #H2, %H, #H3⟩
  iframe H1 H2 H3
  ipureintro
  refine ⟨H.1, ?_⟩
  rcases H.2 with h1 | ⟨h1, h2⟩
  · left; exact h1
  · right; exact ⟨h1, h h2⟩

theorem cfgFacts_cmt (γ : GNames) (L : RLog) (n a T : Nat) (cfg ccfg : Configuration) (cidx li : w64) :
    cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li ⊢ cmtIdx γ T L (uint.nat cidx) := by
  unfold cfgFacts
  iintro ⟨-, -, -, #H3⟩
  iexact H3

theorem cfgFacts_pure (γ : GNames) (L : RLog) (n a T : Nat) (cfg ccfg : Configuration) (cidx li : w64) :
    cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li ⊢ ⌜uint.nat li = lastCfgIdx (L.take n) ∧
      (cidx = li ∨ (uint.nat cidx = lastCfgIdx (L.take (uint.nat li - 1)) ∧ a < uint.nat li))⌝ := by
  unfold cfgFacts
  iintro ⟨-, -, %H, -⟩
  ipureintro; exact H

/-- The committed configuration's servers (the rollback's `setLatestConfiguration`). -/
theorem cfgFacts_ccfg (γ : GNames) (L : RLog) (n a T : Nat) (cfg ccfg : Configuration) (cidx li : w64) :
    cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li ⊢
      ∃ ss : List Server, ccfg.Servers' ↦*□ ss ∗ ⌜ss = [] ∨ srvsOk γ ss⌝ := by
  unfold cfgFacts cfgAtIs
  iintro ⟨-, (⟨-, #H⟩ | ⟨%ss, %e, #Hv, -⟩), -, -⟩
  · iexists []; iframe H; ipureintro; left; rfl
  · unfold cfgVal
    icases Hv with ⟨#Hv, %Hss⟩
    iexists ss; iframe Hv; ipureintro; right; exact Hss

theorem len_eq_of_break' (L : RLog) (prev pt : Nat) (ents : RLog) (k : Nat)
    (hp : prevMatch L prev pt) (hm : matchedUpTo L prev ents k) (hlt : L.length < prev + 1 + k) :
    L.length = prev + k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rcases hp with hp | ⟨hp, _⟩ <;> omega
  · have := (hm.2 (k - 1) (by omega)).1; omega

/-- The commit index reaching the latest configuration (`setCommittedConfiguration(latest)`). -/
theorem cfgFacts_commit (γ : GNames) (L : RLog) (n a a' T : Nat) (cfg ccfg : Configuration)
    (cidx li : w64) :
    cfgFacts (GF := GF) γ L n a T cfg ccfg cidx li ∗ cmtIdx γ T L (uint.nat li) ⊢
      cfgFacts γ L n a' T cfg cfg li li := by
  unfold cfgFacts
  iintro ⟨⟨#H1, #H2, %H, #H3⟩, #H4⟩
  iframe H1 H4
  ipureintro
  exact ⟨H.1, Or.inl rfl⟩

/-- (#68 H2b, helper rl) A follower's write in `appendEntries` (after the step-down check, `Hcase`; not its own
request as a candidate or leader, `¬ (st1 ≠ stFollower ∧ ℓ = i)`) is not made as the leader (`winRoleOk`). -/
theorem ae_notLeader {st st1 : w32} {ℓ i : SID} {T T0 : Nat}
    (hc : st1 = stFollower ∨ (st1 = st ∧ T = T0 ∧ st ≠ stFollower ∧ (ℓ ≠ i → st = stCandidate)))
    (hn : ¬ (st1 ≠ stFollower ∧ ℓ = i)) : st1 ≠ stLeader := by
  rcases hc with h | ⟨h1, -, h3, h4⟩
  · subst h; unfold stFollower stLeader; decide
  · subst h1
    by_cases hl : ℓ = i
    · exact absurd ⟨h3, hl⟩ hn
    · rw [h4 hl]; unfold stCandidate stLeader; decide

/-- The leader arm after `appendEntries`: unchanged unless the server is the leader of the request's
term `T` (then the request is its own, its log is unchanged, the new commit index `c'` is covered by
the request's `lciOk`). -/
theorem stArm_final (γ : GNames) (i ℓ : SID) (st : w32) (T : Nat) (L L' : RLog) (c c' a a' lci : Nat)
    (cidx li cidx' li' : w64)
    (hL : st ≠ stFollower → ℓ = i → L' = L ∧ li' = li) (ha : a ≤ a') (hc : c' = c ∨ c' ≤ lci)
    (hcl : (st ≠ stFollower → ℓ = i → cidx' = cidx) ∨ uint.nat li' ≤ c') :
    Inv (GF := GF) γ ∗ leaderIs γ T ℓ ∗ lciOk γ T lci ∗ stArm γ i st T L c a cidx li ⊢ |={⊤}=>
      stArm γ i st T L' c' a' cidx' li' := by
  iintro ⟨#HI, #Hl, #Hlci, Harm⟩
  by_cases hst : st = stLeader
  rotate_left
  · unfold stArm; imodintro; ileft; ipureintro; exact hst
  unfold stArm
  icases Harm with (%h | ⟨#Hli, ⟨%m, Hp, %hm⟩, Hcc, %n0, #Hn0, Hcm, Hcl⟩)
  · exact absurd hst h
  ihave %hℓ := leaderIs_agree γ T ℓ i $$ [$Hl $Hli]
  have hsf : st ≠ stFollower := by rw [hst]; decide
  obtain ⟨hL', hli'⟩ := hL hsf hℓ
  subst hL' hli'
  iright
  iframe Hli Hcc
  isplitl [Hp]
  · iexists m; iframe; ipureintro; omega
  iexists n0
  iframe Hn0
  -- the commit index
  ihave Hcm' : (|={⊤}=> ⌜c' ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ T k p ∗ ⌜c' ≤ k⌝ ∗ pubLe γ T c') $$ [Hcm]
  · rcases hc with hc | hc
    · subst hc; imodintro; iexact Hcm
    · by_cases hn : c' ≤ n0
      · imodintro; ileft; ipureintro; exact hn
      · imod lci_commit γ ⊤ (by simp) T c' lci n0 ℓ (by omega) hc $$ [$HI $Hl $Hn0 $Hlci]
          with ⟨%k', %p', %hk', #Hk'⟩
        -- (#68 H2b, helper ci) the request's commit index is within a publication: of `T` (else of an earlier
        -- term, within the election part)
        ihave #Hlci' := Hlci
        iunfold lciOk at Hlci'
        icases Hlci' with (%h0 | ⟨-, %T'', %k'', %hTk, #Hpb⟩)
        · exfalso; omega
        by_cases hTT : T'' = T
        · subst hTT
          imodintro; iright; iexists k', p'; iframe Hk'
          isplitr; · ipureintro; exact hk'
          unfold pubLe; iexists k''; iframe Hpb; ipureintro; omega
        · imod pubIs_old_len0 γ ⊤ (by simp) T T'' k'' n0 ℓ (by omega) $$ [$HI $Hl $Hn0 $Hpb] with %hle
          exfalso; omega
  imod Hcm' with #Hcm'
  imodintro
  iframe Hcm'
  rcases hcl with h1 | h1
  · have h1 := h1 hsf hℓ
    subst h1
    iexact Hcl
  · icases Hcm' with (%h2 | ⟨%k, %p, #Hk, %hk, -⟩)
    · ileft; ipureintro; right; omega
    · iright; iexists k, p; iframe Hk; ipureintro; omega

theorem aeValid_lciOk (γ : GNames) (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    aeValid (GF := GF) γ T prev pt ents lci ⊢ lciOk γ T lci := by
  unfold aeValid
  iintro ⟨-, -, -, #H, -⟩
  iexact H

/-- (#68, Antithesis's patch R4 (a)) **A previous entry the snapshot covers matches**: the snapshot's
index `x` is at most `lastApplied` (`applLb`), so within the durable prefix, where the log is the leader
log of its term (`cmtIdx_dur`, `cmtIdx_llog`): the request's previous entry, of that leader log, is the
log's. -/
theorem prevMatch_snap (rc : RCtx GF) (γ : GNames) (i : SID) (s : SState) (a x prev pt lci : Nat)
    (ents : RLog) (hx : prev ≤ x) (ha : a ≤ s.dur.1) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
      applLb rc x ∗ aeValid γ s.term prev pt ents lci ⊢
      |NC={⊤}=> srvV rc s ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜prevMatch s.log prev pt⌝ := by
  have hle : monoNatAuthOwn (GF := GF) rc.dur.applied (1 : Qp).half a ∗ applLb rc x ⊢ iprop(⌜x ≤ a⌝) := by
    iintro ⟨H1, H2⟩
    iunfold applLb at H2
    ihave %Hv := monoNatLbOwn_valid _ _ _ _ $$ H1 H2
    ipureintro; exact Hv.2
  iintro ⟨#HI, #Hd, Hs, Happ, #Hlb, #Hae⟩ Hnc
  ihave ⟨⟨Happ, -⟩, %hxa⟩ := persistent_entails_left hle $$ [Happ Hlb]
  · iframe; iframe #
  ihave H1 := cmtIdx_dur_R γ rc i gd_top s prev (by omega) $$ [$HI $Hd $Hs]
  imod H1 $$ Hnc with ⟨Hnc, Hs, #Hcm⟩
  ihave #Hae' := Hae
  iunfold aeValid at Hae'
  icases Hae' with ⟨-, Hprev, -, -⟩
  icases Hprev with (%h0 | ⟨%e, %he, #He⟩)
  · iframe Hnc
    imodintro
    iframe
    ipureintro; left; exact h0.1
  · ihave H2 := cmtIdx_llog_R γ rc i gd_top s prev prev e (Nat.le_refl _) $$ [$HI $Hd $Hs $Hcm $He]
    imod H2 $$ Hnc with ⟨Hnc, Hs, %hent⟩
    iframe Hnc
    imodintro
    iframe
    ipureintro; right
    exact ⟨(ent_some_bound _ _ _ hent).2, by rw [termAt_of_ent hent, he.2]⟩

/-- `prevMatch_snap` from `getLastSnapshot`'s answer `(si, stm)`, the previous entry `prev ≥ 1` at or
below it. -/
theorem prevMatch_snapOr (rc : RCtx GF) (γ : GNames) (i : SID) (s : SState) (a prev pt lci : Nat)
    (ents : RLog) (si stm : w64) (hx : prev ≤ uint.nat si) (hp : 0 < prev) (ha : a ≤ s.dur.1) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
      (⌜si = W64 0⌝ ∨ ∃ e : Entry, CIdx γ (uint.nat si) e ∗ ⌜e.term = uint.nat stm⌝ ∗
        applLb rc (uint.nat si) ∗ (durLb γ i (uint.nat si) ∨ snapFollow γ i (uint.nat si) (uint.nat stm))) ∗
      aeValid γ s.term prev pt ents lci ⊢
      |NC={⊤}=> srvV rc s ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜prevMatch s.log prev pt⌝ := by
  iintro ⟨#HI, #Hd, Hs, Happ, #Hsn, #Hae⟩
  icases Hsn with (%h0 | ⟨%e, -, -, #Hlb, -⟩)
  · exfalso; subst h0
    have : uint.nat (W64 0) = 0 := rfl
    omega
  · iapply prevMatch_snap rc γ i s a (uint.nat si) prev pt lci ents hx ha
    iframe; iframe #

/-- `prevMatch_snapOr` as an implication, for the main goroutine to take before it compares. -/
theorem prevMatch_snapImp (rc : RCtx GF) (γ : GNames) (i : SID) (s : SState) (a prev pt lci : Nat)
    (ents : RLog) (si stm : w64) (hp : 0 < prev) (ha : a ≤ s.dur.1) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
      (⌜si = W64 0⌝ ∨ ∃ e : Entry, CIdx γ (uint.nat si) e ∗ ⌜e.term = uint.nat stm⌝ ∗
        applLb rc (uint.nat si) ∗ (durLb γ i (uint.nat si) ∨ snapFollow γ i (uint.nat si) (uint.nat stm))) ∗
      aeValid γ s.term prev pt ents lci ⊢
      |NC={⊤}=> srvV rc s ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
        ⌜prev ≤ uint.nat si → prevMatch s.log prev pt⌝ := by
  by_cases hx : prev ≤ uint.nat si
  · iintro H Hnc
    imod (prevMatch_snapOr rc γ i s a prev pt lci ents si stm hx hp ha) $$ H Hnc with ⟨Hnc, Hs, Happ, %h⟩
    iframe Hnc
    imodintro
    iframe
    ipureintro; intro _; exact h
  · iintro ⟨-, -, Hs, Happ, -, -⟩ Hnc
    iframe Hnc
    imodintro
    iframe
    ipureintro; intro h; exact absurd h hx

/-- (#68 H2b, helper rb: sd's finding 2) **A previous entry within the durable prefix matches**, and the
snapshot `getLastSnapshot` answered, at it, has its term: what refutes the previous-entry check's failures
when `prev ≤ dur` (the log agrees with the leader log of its term within the durable prefix, and a committed
entry there is the log's). -/
theorem prevFail_dur (rc : RCtx GF) (γ : GNames) (i : SID) (s : SState) (prev pt lci : Nat) (ents : RLog)
    (si stm : w64) (hp : 0 < prev) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗
      (⌜si = W64 0⌝ ∨ ∃ e : Entry, CIdx γ (uint.nat si) e ∗ ⌜e.term = uint.nat stm⌝ ∗
        applLb rc (uint.nat si) ∗ (durLb γ i (uint.nat si) ∨ snapFollow γ i (uint.nat si) (uint.nat stm))) ∗
      aeValid γ s.term prev pt ents lci ⊢
      |NC={⊤}=> srvV rc s ∗
        ⌜prev ≤ s.dur.1 → prevMatch s.log prev pt ∧ (prev = uint.nat si → uint.nat stm = pt)⌝ := by
  by_cases hd : prev ≤ s.dur.1
  rotate_left
  · iintro ⟨-, -, Hs, -, -⟩ Hnc
    iframe Hnc; imodintro; iframe Hs; ipureintro; intro h; exact absurd h hd
  iintro ⟨#HI, #Hd, Hs, #Hsn, #Hae⟩ Hnc
  ihave H1 := cmtIdx_dur_R γ rc i gd_top s prev hd $$ [$HI $Hd $Hs]
  imod H1 $$ Hnc with ⟨Hnc, Hs, #Hcm⟩
  ihave #Hae' := Hae
  iunfold aeValid at Hae'
  icases Hae' with ⟨-, Hprev, -, -⟩
  icases Hprev with (%h0 | ⟨%e, %he, #He⟩)
  · exfalso; have := h0.1; omega
  ihave H2 := cmtIdx_llog_R γ rc i gd_top s prev prev e (Nat.le_refl _) $$ [$HI $Hd $Hs $Hcm $He]
  imod H2 $$ Hnc with ⟨Hnc, Hs, %hent⟩
  have hpm : prevMatch s.log prev pt :=
    Or.inr ⟨(ent_some_bound _ _ _ hent).2, by rw [termAt_of_ent hent, he.2]⟩
  by_cases hps : prev = uint.nat si
  rotate_left
  · iframe Hnc; imodintro; iframe Hs; ipureintro; intro _; exact ⟨hpm, fun h => absurd h hps⟩
  subst hps
  icases Hsn with (%h0 | ⟨%e0, #Hc0, %he0, -, -⟩)
  · exfalso; subst h0; have : uint.nat (W64 0) = 0 := rfl; omega
  imod gprot.cmtIdx_CIdx γ ⊤ (fun _ _ => CoPset.mem_full) s.term s.log (uint.nat si) $$ [HI Hcm] with H3
  · iframe #
  icases H3 with (%h3 | ⟨%e', %he', #Hc'⟩)
  · exfalso; omega
  ihave %hee := gprot.CIdx_agree γ (uint.nat si) e' e0 $$ [Hc' Hc0]
  · isplitr
    · iexact Hc'
    · iexact Hc0
  rw [hent] at he'
  cases he'
  iframe Hnc; imodintro; iframe Hs; ipureintro; intro _
  refine ⟨hpm, fun _ => ?_⟩
  rw [← he0, ← hee]; exact he.2

/-- (patch R4 (b)) `getLastSnapshot`'s index is at most `lastApplied`. -/
theorem snap_le_applied (rc : RCtx GF) (γ : GNames) (i : SID) (a : Nat) (si stm : w64) :
    monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
      (⌜si = W64 0⌝ ∨ ∃ e : Entry, CIdx γ (uint.nat si) e ∗ ⌜e.term = uint.nat stm⌝ ∗
        applLb rc (uint.nat si) ∗ (durLb γ i (uint.nat si) ∨ snapFollow γ i (uint.nat si) (uint.nat stm))) ⊢
      monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜uint.nat si ≤ a⌝ := by
  have hle : monoNatAuthOwn (GF := GF) rc.dur.applied (1 : Qp).half a ∗
      (⌜si = W64 0⌝ ∨ ∃ e : Entry, CIdx γ (uint.nat si) e ∗ ⌜e.term = uint.nat stm⌝ ∗
        applLb rc (uint.nat si) ∗ (durLb γ i (uint.nat si) ∨ snapFollow γ i (uint.nat si) (uint.nat stm))) ⊢
      iprop(⌜uint.nat si ≤ a⌝) := by
    iintro ⟨H1, H2⟩
    icases H2 with (%h0 | ⟨%e, -, -, H2, -⟩)
    · ipureintro; subst h0; exact Nat.zero_le _
    · iunfold applLb at H2
      ihave %Hv := monoNatLbOwn_valid _ _ _ _ $$ H1 H2
      ipureintro; exact Hv.2
  iintro H
  ihave ⟨⟨Happ, -⟩, %h⟩ := persistent_entails_left hle $$ H
  iframe; ipureintro; exact h

/-- (patch R4 (b)) An entry the snapshot covers is already in the log: within the durable prefix, where
a valid request matches the log (`aeValid_match_dur`). -/
theorem matched_skip (L ents : RLog) (prev k d : Nat) (e : Entry)
    (hmd : ∀ m, m < Min.min ents.length (d - prev) → ent L (prev + m + 1) = ents[m]?)
    (hm : matchedUpTo L prev ents k) (hk : k < ents.length) (hd : prev + 1 + k ≤ d)
    (he : ents[k]? = some e) : matchedUpTo L prev ents (k + 1) := by
  have h1 := hmd k (by omega)
  rw [he] at h1
  have h2 : ent L (prev + 1 + k) = some e := by rw [show prev + 1 + k = prev + k + 1 by omega]; exact h1
  apply matched_step L prev ents k hm hk (ent_some_bound _ _ _ h2).2
  rw [termAt_of_ent h2]
  have hee : ent ents (k + 1) = some e := by simp only [ent]; simp [he]
  rw [termAt_of_ent hee]

end aeCfg
end github_com.hashicorp.raft

omit hRB in
theorem aeValid_self_R [hRB : ReceiptBoundLe GF (2 ^ 62)] (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (prev pt : Nat) (ents : RLog) (lci j : Nat) (e : Entry) (he : ents[j]? = some e) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ∗ aeValid γ s.term prev pt ents lci ⊢
      |NC={⊤}=> srvV rc s ∗ ⌜ent s.log (prev + 1 + j) = some e⌝ := by
  iintro ⟨#HI, #Hd, Hs, #Hl, #Hae⟩
  ihave #He := aeValid_ent γ s.term prev pt ents lci j e he $$ Hae
  iapply llogIdx_leader_R γ rc i gd_top s (prev + 1 + j) e $$ [$HI $Hd $Hs $Hl $He]

set_option hygiene false in
/-- (#68 H2b, R5) The answer's `done` at the state `st'`, with success `ok'` and freshness `hf'`
(`respFire`, from the flight token `Hannf`). -/
macro "ae_done" st':term:max ok':term:max hf':term:max : tactic => `(tactic| (
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    ihave Hdn := respFire_pw γ rc i (.ae snd T prev pt ents lci) $ok' (SState.term $st') $st' γc Hlaw $hf' $$ [Hs Hannf Hch Hpw Hst]
    · iframe; iframe Hdur HI
    imod Hdn $$ Hnc with ⟨Hnc, Hs, Hdone, Hpw, Hst, Hw⟩
    iframe Hnc
    imodintro))

set_option hygiene false in
/-- (#68 H2b, helper fm: C3'') The same, with the program over (`wp_fupd` taken before `Respond`). -/
macro "ae_sentv" : tactic => `(tactic| (
    imod (respSent_pw rc _ _ _ _) $$ [Hpw Hst Hw Hsent] with ⟨Hpw, Hst⟩
    · iframe Hpw Hst Hw Hsent
    imodintro
    wp_auto))

set_option hygiene false in
/-- (#68 H2b, helper fm: C3'') The same, the program's rest left to `wp_end`. -/
macro "ae_sente" : tactic => `(tactic| (
    imod (respSent_pw rc _ _ _ _) $$ [Hpw Hst Hw Hsent] with ⟨Hpw, Hst⟩
    · iframe Hpw Hst Hw Hsent
    imodintro))

open github_com.hashicorp.raft.aeCfg in
set_option maxHeartbeats 4000000 in
theorem github_com.hashicorp.raft.Raft.appendEntries.wp_proof
    (wp_getRPCHeader : github_com.hashicorp.raft.Raft.getRPCHeader.spec (GF := GF) (hG := hG))
    (wp_getCurrentTerm : github_com.hashicorp.raft.raftState.getCurrentTerm.spec (GF := GF) (hG := hG))
    (wp_getLastIndex : github_com.hashicorp.raft.raftState.getLastIndex.spec (GF := GF) (hG := hG))
    (wp_getState : github_com.hashicorp.raft.raftState.getState.spec (GF := GF) (hG := hG))
    (wp_setState : github_com.hashicorp.raft.Raft.setState.spec (GF := GF) (hG := hG))
    (wp_setCurrentTerm : github_com.hashicorp.raft.Raft.setCurrentTerm.spec (GF := GF) (hG := hG))
    (wp_setLeader : github_com.hashicorp.raft.Raft.setLeader.spec (GF := GF) (hG := hG))
    (wp_getLastEntry : github_com.hashicorp.raft.raftState.getLastEntry.spec (GF := GF) (hG := hG))
    (wp_getLastLog : github_com.hashicorp.raft.raftState.getLastLog.spec (GF := GF) (hG := hG))
    (wp_getLastSnapshot : github_com.hashicorp.raft.raftState.getLastSnapshot.spec (GF := GF) (hG := hG))
    (wp_setLastLog : github_com.hashicorp.raft.raftState.setLastLog.spec (GF := GF) (hG := hG))
    (wp_tryStageCommitIndex : github_com.hashicorp.raft.Raft.tryStageCommitIndex.spec (GF := GF) (hG := hG))
    (wp_processConfigurationLogEntry :
      github_com.hashicorp.raft.Raft.processConfigurationLogEntry.spec (GF := GF) (hG := hG))
    (wp_getCommitIndex : github_com.hashicorp.raft.raftState.getCommitIndex.spec (GF := GF) (hG := hG))
    (wp_setCommitIndex : github_com.hashicorp.raft.raftState.setCommitIndex.spec (GF := GF) (hG := hG))
    (wp_min : github_com.hashicorp.raft.min.spec (GF := GF) (hG := hG))
    (wp_setCommittedConfiguration :
      github_com.hashicorp.raft.Raft.setCommittedConfiguration.spec (GF := GF) (hG := hG))
    (wp_setLatestConfiguration :
      github_com.hashicorp.raft.Raft.setLatestConfiguration.spec (GF := GF) (hG := hG))
    (wp_processLogs : github_com.hashicorp.raft.Raft.processLogs.spec (GF := GF) (hG := hG))
    (wp_setLastContact : github_com.hashicorp.raft.Raft.setLastContact.spec (GF := GF) (hG := hG))
    (wp_Respond : github_com.hashicorp.raft.RPC.Respond.spec (GF := GF) (hG := hG))
    (wp_Bool_Load : sync.atomic.Bool.Load.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.appendEntries.spec (GF := GF) (hG := hG) :=
  fun r γ rc i rpc p rq snd T prev pt ents lci ss γc s st tid F b o => by
  wp_start as ⟨#Hr, Hm, HF, %HFo, Htok, #Hp, Hreq, Hbag, Hann, Hch⟩
  iStructNamed Hp
  iunfold reqAnn at Hann
  icases Hann with ⟨#HannT, Hannq, Hannf⟩
  ihave %Hlaw := isRaft_respLaw r γ rc i $$ Hr
  iunfold mainOwnAtV at Hm
  iunfold mainOwnAtG at Hm
  icases Hm with ⟨%a, %sst, %cfg, %ccfg, %cidx, %cli, %lch, %γl, %bs, %cmp, Hs, Hpw, ⟨%g, HS, %Hg⟩, %Hvm, Hll, Hst, Hstl,
    Htn, Hvreg, Happ, %Ha, Hprod, Hpnd, Hcomp, %Hcmp, Hcfgs, #Hcfl, #Hcfc, %Hccfg, #Hcmi, #Hlch, #Hlchan,
    Hlown, %Hcap⟩
  -- (#68 H2b, helper hr: O5) the election tokens, relative to the entry's
  ihave Htn := mslotJ_keep rc.hk i st b o $$ Htn
  unfold aeReq
  icases Hreq with ⟨%Hnums, #Hhdr, #Hlead, ⟨%ptrs, #Hents, %Hplen, #Hptrs⟩, #Hae, #Hss⟩
  obtain ⟨HTe, Hpreve, Hpte, Hlcie⟩ := Hnums
  ihave ⟨#HI, #Hvi⟩ := isRaft_proto r γ rc i $$ Hr
  ihave #Htc := isRaft_termCell r γ rc i $$ Hr
  ihave #Hcc := isRaft_cidxCell r γ rc i $$ Hr
  ihave #Hdur := isRaft_durInv r γ rc i $$ Hr
  ihave #Hpeek := logPeek_dur γ rc i $$ Hdur
  ihave #Hsc := isRaft_stateCell r γ rc i $$ Hr
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply wp_getRPCHeader r γ rc i $$ [$Hr] as %h0 #Hh0
  wp_apply wp_getCurrentTerm.1 r γ rc i s $$ [$HI $Htc $Hdur $Hs] as Hs
  wp_apply wp_getLastIndex.1 r γ rc i s a $$ [$Hr $Hll $Hs $Happ] as %li ⟨%Hli, Hll, Hs, Happ⟩
  · ipureintro; exact Ha.1
  irename «$r0» => Hrsp
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave H1 := srvV_termLb γ rc i (E := ⊤) (fun _ _ => CoPset.mem_full) s $$ [$Hdur $Hs]
  imod H1 $$ Hnc with ⟨Hnc, Hs, #Htlb0⟩
  ihave H2 := srvOwn_facts_R γ rc i gd_top s $$ [$HI $Hdur $Hs]
  imod H2 $$ Hnc with ⟨Hnc, Hs, -, %Hsf⟩
  iframe Hnc
  imodintro
  have Hst62 : s.term < 2 ^ 62 := Hsf.2.2.2.2.2.1
  ihave Hrsp : (∃ rv0 : AppendEntriesResponse, «$r0_ptr» ↦ rv0 ∗
      ⌜rv0.RPCHeader' = h0 ∧ rv0.Success' = false ∧ uint.nat rv0.Term' = s.term⌝ ∗
      ⌜uint.nat rv0.LastLog' = s.log.length⌝ ∗ termOk γ (uint.nat rv0.Term')) $$ [Hrsp]
  · iexists _; iframe Hrsp; isplitr; · ipureintro; refine ⟨rfl, rfl, ?_⟩; simp only [uint.nat]; word
    isplitr; · ipureintro; exact Hli
    iapply termOk_of_termLb γ i _ s.term (by word) $$ [$Hvi $Htlb0]
  icases Hrsp with ⟨%rv0, Hrsp, %Hrv0, %Hll0, #Hrv0t⟩
  ihave #Hsnn := isRaft_snapNone r γ rc i $$ Hr
  wp_apply wp_getCurrentTerm.1 r γ rc i s $$ [$HI $Htc $Hdur $Hs] as Hs
  wp_if_destruct
  · ae_done s false ⟨rfl, fun h => by cases h⟩
    ihave Hdone : rc.hk.net.done i (.ae snd T prev pt ents lci) γc rv0.Success' (uint.nat rv0.Term') $$ [Hdone]
    · rw [Hrv0.2.1, Hrv0.2.2]; iexact Hdone
    iapply wp_fupd
    wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [$rpc $Hbag Hrsp Hdone] as ⟨rpc, Hsent⟩
    · iapply aeRespP_intro $$ [$Hrsp Hdone]
      isplitr
      · iapply aeFail_pure
        right; right; right; rw [Hrv0.2.2, ← HTe]; word
      isplitl [Hdone]; · iexact Hdone
      iframe Hrv0t
      isplitr; · ileft; ipureintro; exact Hrv0.2.1
      rw [Hrv0.1]; unfold hdrOk; iexact Hh0
    ae_sente
    wp_end
    ihave Hmo := mainOwnAtG_intro' r γ rc i s st a sst g cfg ccfg cidx cli lch γl bs cmp Hvm Hg Ha Hcmp Hccfg Hcap (mslotJ rc.hk i st b o st)
        $$ [Hs Hpw HS Hll Hst Hstl Happ Hprod Hcfgs Hlown Hvreg Hpnd Hcomp Htn]
    · iframe; iframe #
    icases mainOwnAtG_J r γ rc i s st st b o $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
    iexists s, st, b', o'
    iframe Htok Hmo HF
    isplitr; · ipureintro; exact Hrel
    ileft; ipureintro; right; exact ⟨rfl, rfl, rfl⟩
  ipersist r
  ipersist a
  ipersist resp
  have HT : s.term ≤ T := by
    rw [← HTe]; have : uint.Z (W64 (s.term : Int)) = s.term := by word
    simp only [uint.nat]; word
  ihave ⟨%ℓ, #Hlead_l⟩ := aeValid_leader γ T prev pt ents lci $$ Hae
  wp_join iprop(∃ (st1 : w32) (sst1 : StableAbs) (rv : AppendEntriesResponse),
      srvV rc { s with term := T } ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half st1 ∗
      mslotJ rc.hk i st b o st1 ∗ cftH rc F ∗ ⌜st1 = stCandidate → F = true⌝ ∗
      ⌜st1 = stFollower ∨ (st1 = st ∧ T = s.term ∧ st ≠ stFollower ∧ (ℓ ≠ i → st = stCandidate))⌝ ∗
      stArm γ i st1 T s.log s.cidx a cidx cli ∗
      stVS rc sst1 g ∗ ⌜voteMatches sst1 { s with term := T }⌝ ∗ «$r0_ptr» ↦ rv ∗
      ⌜rv.RPCHeader' = h0 ∧ rv.Success' = false ∧ uint.nat rv.Term' = T⌝ ∗ ⌜uint.nat rv.LastLog' = s.log.length⌝ ∗
      termOk γ (uint.nat rv.Term') ∗ termLb γ i T ∗
      rtok tid) at next with [Hs Hpw Hst Htn HF Hstl HS Hrsp Htok]
    as ⟨%st1, %sst1, %rv, Hs, Hpw, Hst, Htn, HF, %HcF, %Hcase, Hstl, HS, %Hvm1, Hrsp, %Hrv, %Hllr, #Hrvt, #HtlbT, Htok⟩
  · wp_apply wp_getCurrentTerm.1 r γ rc i s $$ [$HI $Htc $Hdur $Hs] as Hs
    wp_if_destruct
    · -- a newer term
      rw [show (Follower : val) = #stFollower from rfl]
      wp_apply wp_setState r γ rc i _ stFollower s $$ [$Hr $Hst $Htok Htn] as ⟨Hst, -, Htok, Htn⟩
      · isplitr; · unfold ldrArg; ileft; ipureintro; left; rfl
        isplitr; · iapply obsArg_state γ i s stFollower (Or.inl rfl)
        iapply mslotJ_tnIn $$ Htn
      ihave Htn := mslotJ_down rc.hk i st b o $$ Htn
      ihave #HokT := termOk_of_aeValid γ T prev pt ents lci $$ Hae
      wp_apply wp_setCurrentTerm r γ rc i s sst g rq.Term' (.set T) $$ [$Hr $Hs $Hpw $HS $Hst] as ⟨Hs, Hpw, Hst, #HtlbT, HS, -⟩
      · isplitl []
        · simp only [tpRes]; iexact HokT
        isplitl []
        · unfold pendAnn; iright; iexists snd; iexact HannT
        isplitl []
        · unfold winElect; itrivial
        · ipureintro; left; exact ⟨by rw [HTe], by rw [HTe]; exact HT, fun _ => rfl, by decide⟩
      wp_join_done
      iexists stFollower, _, { rv0 with Term' := rq.Term' }
      rw [HTe]
      iframe
      iframe HtlbT
      isplitr
      · ipureintro; intro h; exact absurd h (by decide)
      isplitr
      · ipureintro; left; rfl
      isplitr
      · unfold stArm; ileft; ipureintro; decide
      isplitr
      · ipureintro; exact voteMatches_term sst s rq.Term' T Hvm HT
      isplitr
      · ipureintro; exact ⟨Hrv0.1, Hrv0.2.1, by first | exact HTe | rfl⟩
      isplitr
      · ipureintro; exact Hll0
      iapply termOk_of_termLb γ i T T (Nat.le_refl _) $$ [$Hvi $HtlbT]
    · -- the same term: become a follower unless already one (or a transfer candidate)
      have HTs : T = s.term := by
        rw [← HTe]; have : uint.Z (W64 (s.term : Int)) = s.term := by word
        simp only [uint.nat]; word
      wp_apply wp_getState.1 r rc i st $$ [$Hsc $Hst] as Hst
      wp_if_destruct
      · -- already a follower
        wp_join_done
        iexists _, sst, rv0
        have hs : { s with term := T } = s := by rw [HTs]
        rw [hs]
        iframe
        isplitr
        · ipureintro; intro h; exact absurd h (by decide)
        isplitr
        · ipureintro; left; rfl
        isplitl [Hstl]
        · unfold stArm; rw [HTs]; iexact Hstl
        rw [HTs]
        iframe Htlb0 Hrv0t
        ipureintro; exact ⟨Hvm, Hrv0, Hll0⟩
      · ihave #Hcft := isRaft_cells r γ rc i $$ Hr
        unfold raftCells
        icases Hcft with ⟨-, -, -, -, -, #Hcft, -⟩
        -- (#68 H2b, helper hr: P5-G3) the flag read with its mirror: a set flag comes with the epoch closed
        wp_apply wp_Bool_Load
        unfold cftCell
        iinv Hcft with ⟨%bf, Hb, >HbP⟩ Hclose
        all_goals first | exact Iris.CoPset.subseteq_top | skip
        iunfold cftH at HF
        icombine HbP HF gives %Hag
        have hbf : bf = F := Hag.2
        subst hbf
        ihave HF : cftH rc bf $$ [HF]
        · unfold cftH; iexact HF
        imod fupd_mask_subseteq (E1 := ⊤ \ ↑cftN) (E2 := ∅) Iris.Std.LawfulSet.empty_subset with Hmask
        imodintro
        inext
        iexists bf
        iframe Hb
        iintro Hb
        imod Hmask
        imod Hclose $$ [Hb HbP] with -
        · inext; iexists bf; iframe Hb; iexact HbP
        imodintro
        wp_auto
        cases bf
        · -- step down
          simp only [Bool.not_false]
          wp_auto
          rw [show (Follower : val) = #stFollower from rfl]
          wp_apply wp_setState r γ rc i _ stFollower s $$ [$Hr $Hst $Htok Htn] as ⟨Hst, -, Htok, Htn⟩
          · isplitr; · unfold ldrArg; ileft; ipureintro; left; rfl
            isplitr; · iapply obsArg_state γ i s stFollower (Or.inl rfl)
            iapply mslotJ_tnIn $$ Htn
          ihave Htn := mslotJ_down rc.hk i st b o $$ Htn
          ihave #HokT := termOk_of_aeValid γ T prev pt ents lci $$ Hae
          wp_apply wp_setCurrentTerm r γ rc i s sst g rq.Term' (.set T) $$ [$Hr $Hs $Hpw $HS $Hst] as ⟨Hs, Hpw, Hst, #HtlbT, HS, -⟩
          · isplitl []
            · simp only [tpRes]; iexact HokT
            isplitl []
            · unfold pendAnn; iright; iexists snd; iexact HannT
            isplitl []
            · unfold winElect; itrivial
            · ipureintro; left; exact ⟨by rw [HTe], by rw [HTe]; exact HT, fun _ => rfl, by decide⟩
          wp_join_done
          iexists stFollower, _, { rv0 with Term' := rq.Term' }
          rw [HTe]
          iframe
          iframe HtlbT
          isplitr
          · ipureintro; intro h; exact absurd h (by decide)
          isplitr
          · ipureintro; left; rfl
          isplitr
          · unfold stArm; ileft; ipureintro; decide
          isplitr
          · ipureintro; exact voteMatches_term sst s rq.Term' T Hvm HT
          isplitr
          · ipureintro; exact ⟨Hrv0.1, Hrv0.2.1, by first | exact HTe | rfl⟩
          isplitr
          · ipureintro; exact Hll0
          iapply termOk_of_termLb γ i T T (Nat.le_refl _) $$ [$Hvi $HtlbT]
        · -- a candidate from a leadership transfer: no step down
          imod stateCell_val r rc i st $$ [$Hsc $Hst] with ⟨Hst, %Hsv⟩
          simp only [Bool.not_true]
          wp_auto
          ihave %Hcand : ⌜ℓ ≠ i → st = stCandidate⌝ $$ [Hstl]
          · icases Hstl with (%Hnl | ⟨#Hli, -⟩)
            · ipureintro; intro _
              rcases Hsv with h | h | h
              · exact absurd h Hif
              · exact h
              · exact absurd h Hnl
            · rw [← HTs]
              ihave %Heq := leaderIs_agree γ T ℓ i $$ [$Hlead_l $Hli]
              ipureintro; intro h; exact absurd Heq h
          wp_join_done
          iexists st, sst, rv0
          have hs : { s with term := T } = s := by rw [HTs]
          rw [hs]
          iframe
          isplitr
          · ipureintro; intro _; first | rfl | trivial
          isplitr
          · ipureintro; right; exact ⟨rfl, HTs, Hif, Hcand⟩
          isplitl [Hstl]
          · unfold stArm; rw [HTs]; iexact Hstl
          rw [HTs]
          iframe Htlb0 Hrv0t
          ipureintro; exact ⟨Hvm, Hrv0, Hll0⟩
  ihave #Hcf0 := cfgFacts_init γ s.log a T s.term cfg ccfg cidx cli HT Hccfg $$ [$Hcfl $Hcfc $Hcmi]
  ihave #Hconf := isRaft_conf r γ rc i $$ Hr
  unfold raftConf
  icases Hconf with ⟨%cc0, -, -, #HlcI⟩
  -- save the leader
  iStructNamed RPCHeader
  ihave ⟨%xtr, %rpcCh, #Htr, #Hrpcf, #Htrans⟩ := isRaft_transport r γ rc i $$ Hr
  unfold isTransport
  icases Htrans with ⟨-, -, -, -, #Hdec, -⟩
  unfold hdrOk
  icases Hhdr with ⟨%Hpv, #Hid, #Haddr⟩
  wp_auto
  wp_join with [Htok]
  · wp_apply Hdec $$ Haddr
    iintro Haddr'
    wp_auto
    wp_apply wp_bytes_to_string $$ Hid as Hid'
    wp_apply wp_setLeader r γ rc i _ _ $$ [$Hr $Htok] as Htok
    wp_join_done
  · wp_apply Hdec $$ Hlead
    iintro Hlead'
    wp_auto
    wp_apply wp_bytes_to_string $$ Hid as Hid'
    wp_apply wp_setLeader r γ rc i _ _ $$ [$Hr $Htok] as Htok
    wp_join_done
  -- the previous entry
  ihave ⟨%xls, #Hlsf, #Hls, -⟩ := isRaft_logStore r γ rc i $$ Hr
  unfold isLogStoreH
  icases Hls with ⟨-, -, #HgetLog, #HstoreLogs, -, #HdelRange, -⟩
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ srvV rc { s with term := T } ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
        ghostVar rc.names.lastLog (1 : Qp).half (s.log.length, lastTerm s.log) ∗
        monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
        «$r0_ptr» ↦ rv ∗ rtok tid ∗ ⌜prevMatch s.log prev pt⌝) ∨
      (⌜v = returnVal #()⌝ ∗ srvV rc { s with term := T } ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
        ghostVar rc.names.lastLog (1 : Qp).half (s.log.length, lastTerm s.log) ∗
        monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
        «$r0_ptr» ↦ { rv with NoRetryBackoff' := true } ∗ rtok tid ∗
        ⌜rc.hk.noSnap = false ∨ s.dur.1 < prev⌝)))
    at next with [Hs Hpw Hll Hrsp Htok Happ]
  · wp_if_destruct
    · -- prev > 0
      have hp0 : 0 < prev := by rw [← Hpreve]; word
      wp_apply wp_getLastEntry r γ rc i { s with term := T } a $$ [$Hr $Hll $Hs $Happ]
        as %lx %ly ⟨%Hlxy, Hll, Hs, Happ⟩
      · ipureintro; exact Ha.1
      simp only at Hlxy
      -- (patch R4 (a)) the snapshot counts as log
      wp_apply wp_getLastSnapshot r γ rc i $$ [$Hr] as %si %stm #Hsn
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave Hpm := aeCfg.prevMatch_snapImp rc γ i { s with term := T } a prev pt lci ents si stm hp0 Ha.1
        $$ [$HI $Hdur $Hs $Happ $Hsn $Hae]
      imod Hpm $$ Hnc with ⟨Hnc, Hs, Happ, %Hpm⟩
      ihave Hpf := aeCfg.prevFail_dur rc γ i { s with term := T } prev pt lci ents si stm hp0
        $$ [$HI $Hdur $Hs $Hsn $Hae]
      imod Hpf $$ Hnc with ⟨Hnc, Hs, %Hpf⟩
      iframe Hnc
      imodintro
      simp only at Hpm
      wp_if_destruct
      · -- prev is the last index
        wp_if_destruct
        · q_exec
          iframe
          ipureintro
          right
          constructor
          · have := Hlxy.1; omega
          · rw [← Hpreve, Hlxy.1, ← Hpte, Hlxy.2]; rfl
        · q_ret; iframe
          -- (#68 H2b, helper rb) within the durable prefix the entry matches: the failure is past it
          ipureintro; right
          apply Classical.byContradiction; intro hc
          obtain ⟨hpm, -⟩ := Hpf (by simp only at hc ⊢ <;> omega)
          rcases hpm with h0 | ⟨-, ht⟩
          · omega
          apply Hif
          have h1 : prev = s.log.length := by rw [← Hpreve, Hlxy.1]
          rw [h1] at ht
          have h2 : uint.nat rq.PrevLogTerm' = uint.nat ly := by rw [Hpte, Hlxy.2, ← ht]; rfl
          word
      wp_if_destruct
      · -- prev is the snapshot's index: its term is the snapshot's; the entry matches (`prevMatch_snap`)
        wp_if_destruct
        · q_exec; iframe; ipureintro; exact Hpm (by rw [← Hpreve]; word)
        · q_ret; iframe
          ipureintro; right
          apply Classical.byContradiction; intro hc
          obtain ⟨-, hst⟩ := Hpf (by simp only at hc ⊢ <;> omega)
          apply Hif
          have h2 : uint.nat rq.PrevLogTerm' = uint.nat stm := by rw [Hpte, hst (by rw [← Hpreve] <;> word)]
          word
      wp_if_destruct
      · -- prev is below the snapshot's index: committed, the request's term
        q_exec; iframe; ipureintro; exact Hpm (by rw [← Hpreve]; word)
      -- read the previous entry from the store
      wp_apply_core HgetLog $$ prevLog Htok
      iapply logRead_main_ns γ rc i { s with term := T } _ $$ Hdur Hsnn Hs
      iintro %A %HA Hs
      unfold getLogPost
      split
      · -- found
        rename_i e he
        iintro %err ⟨%Herr, %lv, Hplv, #Hlv⟩ Htok
        unfold logIs
        icases Hlv with ⟨%Hlvf, #Hlvd⟩
        rw [Herr]
        wp_auto
        wp_if_destruct
        · q_exec
          iframe
          ipureintro
          right
          have he' : ent s.log prev = some e := by rw [← Hpreve]; exact HA.1 _ _ he
          refine ⟨(ent_some_bound _ _ _ he').2, ?_⟩
          rw [termAt_of_ent he', ← Hpte, ← Hlvf.2.1, Hif]
        · q_ret; iframe
          ipureintro; right
          apply Classical.byContradiction; intro hc
          obtain ⟨hpm, -⟩ := Hpf (by simp only at hc ⊢ <;> omega)
          have he' : ent s.log prev = some e := by rw [← Hpreve]; exact HA.1 _ _ he
          rcases hpm with h0 | ⟨-, ht⟩
          · omega
          apply Hif
          rw [termAt_of_ent he'] at ht
          have h2 : uint.nat rq.PrevLogTerm' = uint.nat lv.Term' := by rw [Hpte, Hlvf.2.1, ht]
          word
      · -- not found: (patch R4 (g)) the snapshot index is read again
        rename_i hmiss
        iintro %err ⟨%Herr, -, %lv, Hplv⟩ Htok
        cases err with
        | nil => exact absurd rfl Herr
        | ok ee =>
          wp_auto
          wp_apply wp_getLastSnapshot r γ rc i $$ [$Hr] as %si2 %stm2 #Hsn2
          iapply wp_ncfupd _ _ rfl
          iintro Hnc
          ihave Hpm := aeCfg.prevMatch_snapImp rc γ i { s with term := T } a prev pt lci ents si2 stm2 hp0 Ha.1
            $$ [$HI $Hdur $Hs $Happ $Hsn2 $Hae]
          imod Hpm $$ Hnc with ⟨Hnc, Hs, Happ, %Hpm2⟩
          ihave Hpf2 := aeCfg.prevFail_dur rc γ i { s with term := T } prev pt lci ents si2 stm2 hp0
            $$ [$HI $Hdur $Hs $Hsn2 $Hae]
          imod Hpf2 $$ Hnc with ⟨Hnc, Hs, %Hpf2⟩
          iframe Hnc
          imodintro
          simp only at Hpm2
          wp_if_destruct
          · -- a snapshot of its own was finished meanwhile, at prev
            wp_if_destruct
            · q_exec; iframe; ipureintro; exact Hpm2 (by rw [← Hpreve]; word)
            · q_ret; iframe
              ipureintro; right
              apply Classical.byContradiction; intro hc
              obtain ⟨-, hst⟩ := Hpf2 (by simp only at hc ⊢ <;> omega)
              apply Hif
              have h2 : uint.nat rq.PrevLogTerm' = uint.nat stm2 := by rw [Hpte, hst (by rw [← Hpreve] <;> word)]
              word
          wp_if_destruct
          · -- below the new snapshot's index
            q_exec; iframe; ipureintro; exact Hpm2 (by rw [← Hpreve]; word)
          · q_ret; iframe
            -- (#68 H2b, helper rb) with the hook `noSnap`, the store holds the whole log: not past `dur`
            ipureintro
            cases hns : rc.hk.noSnap
            · left; rfl
            right
            apply Classical.byContradiction; intro hc
            have hdl := Hsf.2.1
            have hst := HA.2 hns prev (by omega) (by simp only at hc ⊢ <;> omega)
            rw [Hpreve] at hmiss
            rw [hmiss] at hst
            unfold ent at hst
            rw [if_neg (by omega), List.getElem?_eq_getElem (by simp only at hc ⊢ <;> omega)] at hst
            cases hst
    · -- prev = 0
      q_exec
      iframe
      ipureintro
      left
      rw [← Hpreve]; word
  rename_i v
  iintro (⟨%Hv, Hs, Hpw, Hll, Happ, Hrsp, Htok, %Hpm⟩ | ⟨%Hv, Hs, Hpw, Hll, Happ, Hrsp, Htok, %Hfd⟩)
  rotate_left
  · -- the previous entry did not match: respond (failure)
    subst Hv
    wp_auto
    -- (#68 H2b, helper rb) the failure's witness: a snapshot of now, the durable prefix below `prev`
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    ihave Hncl := srvOwn_now_R γ rc i gd_top { s with term := T } ss $$ [$HI $Hdur $Hs $Hss]
    imod Hncl $$ Hnc with ⟨Hnc, Hs, %sf, #Hsfw, %Hsfw⟩
    iframe Hnc
    imodintro
    ihave #Hfail : aeFail γ rc.hk.noSnap { rv with NoRetryBackoff' := true } i T prev (isHb prev ents lci) $$ []
    · rcases Hfd with hn | hd
      · iapply aeFail_pure; left; exact hn
      · iunfold aeFail
        iright
        unfold failW
        iexists sf
        iframe Hsfw
        ipureintro
        simp only at Hsfw ⊢
        have h62 := Hsf.2.2.2.2.2.2.1
        have hdl := Hsf.2.1
        refine ⟨Hsfw.2.1, by rw [Hsfw.2.2]; exact hd, by rw [Hsfw.2.2, Hllr]; exact hdl, by rw [Hllr]; omega⟩
    ae_done ({ s with term := T }) false ⟨rfl, fun h => by cases h⟩
    ihave Hdone : rc.hk.net.done i (.ae snd T prev pt ents lci) γc rv.Success' (uint.nat rv.Term') $$ [Hdone]
    · rw [Hrv.2.1, Hrv.2.2]; iexact Hdone
    iapply wp_fupd
    wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [$rpc $Hbag Hrsp Hdone] as ⟨rpc, Hsent⟩
    · iapply aeRespP_intro $$ [$Hrsp Hdone]
      isplitr; · iexact Hfail
      isplitl [Hdone]; · iexact Hdone
      iframe Hrvt
      isplitr
      · ileft; ipureintro; exact Hrv.2.1
      rw [Hrv.1]; unfold hdrOk; iexact Hh0
    ae_sentv
    iapply HΦ
    ihave Hmo := mainOwnAtG_ae r γ rc i { s with term := T } st1 a sst1 g cfg ccfg cidx cli lch γl bs cmp Hvm1 Hg
        Ha Hcmp Hcap (mslotJ rc.hk i st b o st1)
        $$ [Hs HS Hll Hst Hstl Happ Hprod Hcfgs Hlown Hpw Hvreg Hpnd Hcomp Htn]
    · iframe; iframe #
    icases mainOwnAtG_J r γ rc i { s with term := T } st1 st b o $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
    iexists { s with term := T }, st1, b', o'
    iframe Htok Hmo HF
    isplitr; · ipureintro; exact Hrel
    iapply ae_post γ i ℓ st st1 s { s with term := T } T Hcase rfl (fun _ _ => rfl) $$ Hlead_l
  subst Hv
  -- (#68 H2b, helper hr: P5-G3) the epoch is closed (a follower's, or a transfer candidate's: the flag set), lent with
  -- the flight token to the log writes' windows (`winFlight`)
  icases mslotJ_pvNone rc.hk i st b o st1 (by
      by_cases h : st1 = stCandidate
      · exact Or.inr (HFo (HcF h))
      · exact Or.inl h) $$ Htn with ⟨Hpv, Htnb⟩
  clear HFo HcF
  ihave Hannf : rc.hk.net.flight i (.ae snd T prev pt ents lci) ∗ rc.hk.elect.pvSt i none $$ [Hannf Hpv]
  · iframe
  -- the new entries
  ihave %Hentslen := ownSlice_len _ _ _ $$ Hents
  wp_auto
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ ∃ (L' : RLog) (d' : Nat × Nat) (g' : w64) (cfg' ccfg' : Configuration) (cidx' li' : w64),
        srvV rc { s with term := T, log := L', dur := d' } ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
        stVS rc sst1 g' ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜s.dur.1 ≤ d'.1 ∧ uint.nat g' ≤ d'.1⌝ ∗
        ghostVar rc.names.lastLog (1 : Qp).half (L'.length, lastTerm L') ∗
        «$r0_ptr» ↦ rv ∗ rtok tid ∗ (rc.hk.net.flight i (.ae snd T prev pt ents lci) ∗ rc.hk.elect.pvSt i none) ∗ r.[Raft, go!"configurations"] ↦ configurations.mk ccfg' cidx' cfg' li' ∗
        cfgFacts γ L' L'.length a T cfg' ccfg' cidx' li' ∗
        ⌜prevMatch L' prev pt ∧ matchedUpTo L' prev ents ents.length ∧
          (st1 ≠ stFollower → ℓ = i → L' = s.log ∧ cidx' = cidx ∧ li' = cli)⌝ ∗
        ghostVar rc.dur.role (1 : Qp).half st1) ∨
      (⌜v = returnVal #()⌝ ∗ ∃ (L' : RLog) (d' : Nat × Nat) (g' : w64) (cfg' ccfg' : Configuration) (cidx' li' : w64),
        srvV rc { s with term := T, log := L', dur := d' } ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
        stVS rc sst1 g' ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜s.dur.1 ≤ d'.1 ∧ uint.nat g' ≤ d'.1⌝ ∗
        ghostVar rc.names.lastLog (1 : Qp).half (L'.length, lastTerm L') ∗
        «$r0_ptr» ↦ rv ∗ rtok tid ∗ (rc.hk.net.flight i (.ae snd T prev pt ents lci) ∗ rc.hk.elect.pvSt i none) ∗ r.[Raft, go!"configurations"] ↦ configurations.mk ccfg' cidx' cfg' li' ∗
        cfgFacts γ L' L'.length a T cfg' ccfg' cidx' li' ∗
        ⌜st1 ≠ stFollower → ℓ = i → L' = s.log ∧ cidx' = cidx ∧ li' = cli⌝ ∗
        ghostVar rc.dur.role (1 : Qp).half st1 ∗ ⌜rc.hk.noSnap = false⌝)))
    at next with [Hs Hpw HS Happ Hll Hrsp Htok Hcfgs Hst Hannf]
  · wp_if_destruct
    · wp_apply wp_getLastLog.1 r γ rc i _ _ $$ [$Hr $Hll] as %lx %ly ⟨%Hlxy, Hll⟩
      -- (patch R4 (b)) the snapshot's index: entries at or below it are in the log (within `dur`)
      wp_apply wp_getLastSnapshot r γ rc i $$ [$Hr] as %si %stm #Hsn
      ihave ⟨Happ, %Hsia⟩ := aeCfg.snap_le_applied rc γ i a si stm $$ [$Happ $Hsn]
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave Hmd := aeValid_match_dur_R γ rc i gd_top { s with term := T } prev pt ents lci Hpm
        $$ [$HI $Hdur $Hs $Hae]
      imod Hmd $$ Hnc with ⟨Hnc, Hs, %Hmd⟩
      iframe Hnc
      imodintro
      simp only at Hmd
      rename_i i_ptr gi_ptr
      ihave %Hentswf := ownSlice_wf _ _ _ $$ Hents
      wp_join (Q := fun v => iprop(
          (⌜v = executeVal⌝ ∗ ∃ ns : GoSlice, newEntries_ptr ↦ ns ∗ rtok tid ∗
            (rc.hk.net.flight i (.ae snd T prev pt ents lci) ∗ rc.hk.elect.pvSt i none) ∗
            ghostVar rc.dur.role (1 : Qp).half st1 ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗ stVS rc sst1 g ∗
            monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
            ((⌜ns = slice.nil⌝ ∗ srvV rc { s with term := T } ∗
               ⌜matchedUpTo s.log prev ents ents.length⌝ ∗
               r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg cli) ∨
             (∃ (j : Nat) (L' : RLog) (cfg' ccfg' : Configuration) (cidx' li' : w64),
                ⌜ns = slice.slice rq.Entries' Loc (W64 j) rq.Entries'.len ∧
                j < ents.length ∧ L'.length = prev + j ∧ prevMatch L' prev pt ∧
                matchedUpTo L' prev ents j ∧ s.dur.1 < prev + 1 + j ∧
                ¬ (st1 ≠ stFollower ∧ ℓ = i)⌝ ∗
                srvV rc { s with term := T, log := L' } ∗
                r.[Raft, go!"configurations"] ↦ configurations.mk ccfg' cidx' cfg' li' ∗
                cfgFacts γ L' L'.length a T cfg' ccfg' cidx' li'))) ∨
          (⌜v = returnVal #()⌝ ∗ srvV rc { s with term := T } ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
            stVS rc sst1 g ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ rtok tid ∗
            (rc.hk.net.flight i (.ae snd T prev pt ents lci) ∗ rc.hk.elect.pvSt i none) ∗
            ghostVar rc.dur.role (1 : Qp).half st1 ∗
            r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg cli ∗ ⌜rc.hk.noSnap = false⌝)))
        at next with [-Hll Hrsp]
      · irename : (gi_ptr ↦ (Perennial.zero_val w64 : w64) : IProp GF) => Hgi
        ihave HI : (∃ (k : w64) (ev : Loc) (gv : w64) (sv : w64), "i" ∷ i_ptr ↦ k ∗ "entry" ∷ entry_ptr ↦ ev ∗
            "Hgi" ∷ gi_ptr ↦ gv ∗ "snapIdx" ∷ snapIdx_ptr ↦ sv ∗ "%Hsv" ∷ ⌜uint.nat sv ≤ s.dur.1⌝ ∗
            "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z rq.Entries'.len ∧
              matchedUpTo s.log prev ents (sint.nat k)⌝ : IProp GF) $$ [i entry Hgi snapIdx]
        · iexists W64 0, _, _, si
          iframe
          isplitr; · ipureintro; have := Ha.1; omega
          ipureintro
          refine ⟨by decide, by word, ?_⟩
          exact matched_zero _ _ _
        wp_for HI
        wp_if_destruct
        · simp only [Hk.1, Hif, _root_.and_self, ↓reduceIte]
          have hkl : sint.nat k < ptrs.length := by rw [Hentslen.1]; clear Hll0 Hllr; word
          obtain ⟨pk, Hpk_lookup⟩ : ∃ pk, ptrs[sint.nat k]? = some pk :=
            ⟨_, List.getElem?_eq_getElem hkl⟩
          wp_apply wp_load_slice_index rq.Entries' (sint.Z k) ptrs _ pk Hk.1 $$ [Hents] as -
          · iframe Hents; ipureintro
            rw [show (sint.Z k).toNat = sint.nat k from by word]; exact Hpk_lookup
          ihave Hpk := BigSepL.bigSepL_lookup Hpk_lookup $$ Hptrs
          icases Hpk with ⟨%e, %He, #Hlp⟩
          unfold logPtr
          icases Hlp with ⟨%lv, #Hlv, #Hlvi⟩
          unfold logIs
          icases Hlvi with ⟨%Hlvf, #Hlvd, #Hlve⟩
          iStructNamedSuffix Hlv "_e"
          wp_auto
          wp_if_destruct
          · -- (patch R4 (b)) the snapshot has this entry: skip it (it is in the log, within `dur`)
            wp_for_post
            iframe
            iexists k + W64 1, _, _, _
            iframe
            isplitr; · ipureintro; exact Hsv
            ipureintro
            have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by
              have := Hentslen.1; word
            refine ⟨by word, by word, ?_⟩
            rw [hk1]
            exact aeCfg.matched_skip s.log ents prev (sint.nat k) s.dur.1 e Hmd.2 Hk.2.2
              (by rw [← Hplen, Hentslen.1]; word) (by have := Hlvf.1; word) He
          wp_if_destruct
          · -- past the end of the log: store from here
            simp only [show (0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z rq.Entries'.len ∧
                sint.Z rq.Entries'.len ≤ sint.Z rq.Entries'.cap) from ⟨Hk.1, Hk.2.1, Hentswf.2⟩,
              _root_.and_self, ↓reduceIte]
            by_cases Hns : st1 ≠ stFollower ∧ ℓ = i
            · obtain ⟨Hsc1, rfl⟩ := Hns
              ihave #Hli : leaderIs γ ({ s with term := T } : SState).term ℓ $$ [Hlead_l]
              · iexact Hlead_l
              iapply wp_ncfupd _ _ rfl
              iintro Hnc
              ihave Hncl := aeValid_self_R γ rc ℓ { s with term := T } prev pt ents lci (sint.nat k) e He $$ [$HI $Hdur $Hs $Hli $Hae]
              imod Hncl $$ Hnc with ⟨Hnc, -, %Hent⟩
              iframe Hnc
              imodintro
              have hb := (ent_some_bound _ _ _ Hent).2
              exfalso; have h1 := Hlvf.1; have h2 := Hlxy.1; simp only at hb; word
            wp_auto
            wp_for_post
            q_exec
            iexists _
            iframe newEntries Htok Hannf Hst Hpw HS Happ
            iright
            iexists sint.nat k, s.log, cfg, ccfg, cidx, cli
            iframe Hs Hcfgs Hcf0
            ipureintro
            have hlen := len_eq_of_break' s.log prev pt ents (sint.nat k) Hpm Hk.2.2
              (by have := Hlvf.1; rw [← Hlxy.1]; word)
            refine ⟨by congr 1; (clear_props_except [Hplen, Hpreve, Hli, Hsf, Hll0, Hllr, Hentslen, Hif, Hlxy, Hentswf, Hk, hkl, Hlvf, hlen]; word), by rw [← Hplen, Hentslen.1]; word, hlen, Hpm, Hk.2.2, ?_, Hns⟩
            have := Hsf.2.1; omega
          · -- an entry the log may have: compare terms
            rename_i storeEntry_ptr
            have hidx : uint.nat lv.Index' ≤ s.log.length := by have := Hlxy.1; word
            wp_apply_core HgetLog $$ storeEntry Htok
            iapply logRead_main_ns γ rc i { s with term := T } _ $$ Hdur Hsnn Hs
            iintro %A %HA Hs
            unfold getLogPost
            split
            · rename_i e2 he2
              iintro %err ⟨%Herr, %lv2, Hplv2, #Hlv2⟩ Htok
              unfold logIs
              icases Hlv2 with ⟨%Hlv2f, #Hlv2d, #Hlv2e⟩
              rw [Herr]
              wp_auto
              wp_if_destruct
              · -- same term: continue
                wp_for_post
                iframe
                iexists k + W64 1, _, _, _
                iframe
                isplitr; · ipureintro; exact Hsv
                ipureintro
                have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by
                  have := Hentslen.1; word
                refine ⟨by (clear_props_except [hk1]; word), by (clear_props_except [Hplen, Hentslen, Hif, hkl, hk1]; word), ?_⟩
                rw [hk1]
                have he2' : ent s.log (prev + 1 + sint.nat k) = some e2 := by
                  rw [← Hlvf.1]; exact HA.1 _ _ he2
                apply matched_step _ _ _ _ Hk.2.2 (by rw [← Hplen, Hentslen.1]; word)
                  (ent_some_bound _ _ _ he2').2
                rw [termAt_of_ent he2']
                have hee : ent ents (sint.nat k + 1) = some e := by
                  simp only [ent]; simp [He]
                rw [termAt_of_ent hee, ← Hlv2f.2.1, ← Hlvf.2.1]
                rw [Hif]
              · -- a conflict at prev+1+k: truncate
                have he2' : ent s.log (prev + 1 + sint.nat k) = some e2 := by
                  rw [← Hlvf.1]; exact HA.1 _ _ he2
                have hb := (ent_some_bound _ _ _ he2').2
                have hee : ent ents (sint.nat k + 1) = some e := by
                  simp only [ent]; simp [He]
                have hne : termAt s.log (prev + 1 + sint.nat k) ≠ termAt ents (sint.nat k + 1) := by
                  rw [termAt_of_ent he2', termAt_of_ent hee, ← Hlv2f.2.1, ← Hlvf.2.1]
                  intro h; apply Hif; apply BitVec.eq_of_toNat_eq; exact h.symm
                have hklen : sint.nat k < ents.length := by rw [← Hplen, Hentslen.1]; word
                have hpre : prevMatch s.log prev pt ∧ matchedUpTo s.log prev ents (sint.nat k) ∧
                    sint.nat k < ents.length ∧ prev + 1 + sint.nat k ≤ s.log.length ∧
                    termAt s.log (prev + 1 + sint.nat k) ≠ termAt ents (sint.nat k + 1) :=
                  ⟨Hpm, Hk.2.2, hklen, hb, hne⟩
                by_cases Hns : st1 ≠ stFollower ∧ ℓ = i
                · obtain ⟨Hsc1, rfl⟩ := Hns
                  ihave #Hli : leaderIs γ ({ s with term := T } : SState).term ℓ $$ [Hlead_l]
                  · iexact Hlead_l
                  iapply wp_ncfupd _ _ rfl
                  iintro Hnc
                  ihave Hncl := aeValid_self_R γ rc ℓ { s with term := T } prev pt ents lci (sint.nat k) e He $$ [$HI $Hdur $Hs $Hli $Hae]
                  imod Hncl $$ Hnc with ⟨Hnc, -, %Hent⟩
                  iframe Hnc
                  imodintro
                  exfalso; apply hne
                  simp only at Hent
                  rw [termAt_of_ent Hent, termAt_of_ent hee]
                iapply wp_ncfupd _ _ rfl
                iintro Hnc
                ihave Hncl := truncate_gt_dur_R γ rc i gd_top { s with term := T } prev pt ents lci (sint.nat k) hpre $$ [$HI $Hdur $Hs $Hae]
                imod Hncl $$ Hnc with ⟨Hnc, Hs, %Hgt⟩
                iframe Hnc
                imodintro
                -- the truncation point is above the committed configuration's index (cmtIdx_llog)
                ihave #Hle : llogIdx γ ({ s with term := T } : SState).term (prev + 1 + sint.nat k) e $$ []
                · iapply aeValid_ent γ T prev pt ents lci (sint.nat k) e He $$ Hae
                ihave #Hcm0 : cmtIdx γ ({ s with term := T } : SState).term ({ s with term := T } : SState).log
                    (uint.nat cidx) $$ []
                · iapply cfgFacts_cmt γ s.log s.log.length a T cfg ccfg cidx cli $$ Hcf0
                ihave %Hcf0p := cfgFacts_pure γ s.log s.log.length a T cfg ccfg cidx cli $$ Hcf0
                by_cases hci : prev + 1 + sint.nat k ≤ uint.nat cidx
                · iapply wp_ncfupd _ _ rfl
                  iintro Hnc
                  ihave Hncl := cmtIdx_llog_R γ rc i gd_top { s with term := T } (uint.nat cidx) (prev + 1 + sint.nat k) e hci $$ [$HI $Hdur $Hs $Hcm0 $Hle]
                  imod Hncl $$ Hnc with ⟨Hnc, -, %Hent⟩
                  iframe Hnc
                  imodintro
                  exfalso; apply hne
                  simp only at Hent
                  rw [termAt_of_ent Hent, termAt_of_ent hee]
                have Hcix : uint.nat cidx < prev + 1 + sint.nat k := by omega
                ihave Hmn : (⌜uint.nat lx < 2 ^ 64 - 1⌝ : IProp GF) $$ []
                · ipureintro; have := Hsf.2.2.2.2.2.2.1; rw [Hlxy.1]; omega
                icases Hannf with ⟨Hannf, Hpv⟩
                ihave Hwin := deleteRange_trunc_win γ rc i { s with term := T } prev pt ents lci (sint.nat k)
                  snd sst1 g hpre (ae_notLeader Hcase Hns)
                  iprop(ghostVar rc.dur.pw 1 (none : Option Pend) ∗
                    srvV rc { s with term := T, log := s.log.take (prev + sint.nat k) } ∗ stVS rc sst1 g ∗
                    ghostVar rc.dur.role (1 : Qp).half st1 ∗
                    (rc.hk.net.flight i (.ae snd T prev pt ents lci) ∗ rc.hk.elect.pvSt i none))
                  $$ HI Hdur Hpw Hs HS [Hae] Hst [Hannf] [Hpv]
                · simp only [pendHyps]; iexact Hae
                · iexact Hannf
                · iexact Hpv
                ihave Hwin2 := Hwin $$ []
                · iintro Hst Hfl Hpv Hpw Hs HS -; imodintro; iframe Hst Hpw Hs HS Hfl Hpv
                imod Hwin2 with ⟨HW, HAU⟩
                have hmn : uint.nat lv.Index' = prev + 1 + sint.nat k := Hlvf.1
                have hmx : uint.nat lx = ({ s with term := T } : SState).log.length := Hlxy.1
                ihave HW' : logWin γ rc i (LogOp.del true (uint.nat lv.Index') (uint.nat lx)) $$ [HW]
                · rw [hmn, hmx]; iexact HW
                wp_apply_core HdelRange $$ Hmn Htok Hpeek HW'
                rw [hmn, hmx]
                iintro HW Hnc
                imod HAU $$ HW Hnc with ⟨Hnc, HAU⟩
                iframe Hnc
                imodintro
                inext
                icases HAU with ⟨%A, Hown, Hcl⟩
                iexists A
                iframe Hown
                iintro %hi' ⟨Hown, Har⟩
                imod Hcl $$ %hi' [Hown Har] with ⟨Hcli, Hpw, Hs, HS, Hst, Hannf⟩
                · iframe
                imodintro
                iframe Hcli
                iintro Htok
                wp_auto
                wp_join iprop(∃ (cfg' ccfg' : Configuration) (cidx' li' : w64),
                    r.[Raft, go!"configurations"] ↦ configurations.mk ccfg' cidx' cfg' li' ∗
                    cfgFacts γ (s.log.take (prev + sint.nat k)) (s.log.take (prev + sint.nat k)).length a T
                      cfg' ccfg' cidx' li') with [Hcfgs] as ⟨%cfg', %ccfg', %cidx', %li', Hcfgs, #Hcf1⟩
                · -- the rollback: the latest configuration becomes the committed one
                  ihave ⟨%ssc, #Hssc, %Hssc⟩ := cfgFacts_ccfg γ s.log s.log.length a T cfg ccfg cidx cli $$ Hcf0
                  wp_apply wp_setLatestConfiguration false r γ ccfg cfg cidx cli ccfg cidx ssc DFrac.discard null
                    $$ [$Hcfgs $Hssc] as ⟨Hcfgs, -, -⟩
                  · simp only [Bool.false_eq_true, ↓reduceIte]; iframe HlcI; ipureintro; exact Hssc
                  wp_join_done
                  iexists ccfg, ccfg, cidx, cidx
                  iframe Hcfgs
                  iapply cfgFacts_rollback γ s.log (prev + sint.nat k) a T cfg ccfg cidx cli (by omega)
                    (by have := Hlvf.1; (clear_props_except [Hccfg, Hlvf, Hlv2f, Hcf0p, Hif]; word)) $$ Hcf0
                · iexists cfg, ccfg, cidx, cli
                  iframe Hcfgs
                  iapply cfgFacts_trunc γ s.log (prev + sint.nat k) a T cfg ccfg cidx cli
                    (by have := Hlvf.1; (clear_props_except [Hccfg, Hlvf, Hlv2f, Hcf0p, Hif]; word)) $$ Hcf0
                simp only [show (0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z rq.Entries'.len ∧
                    sint.Z rq.Entries'.len ≤ sint.Z rq.Entries'.cap) from ⟨Hk.1, Hk.2.1, Hentswf.2⟩,
                  _root_.and_self, ↓reduceIte]
                wp_auto
                wp_for_post
                q_exec
                iexists _
                iframe newEntries Htok Hannf Hst Hpw HS Happ
                iright
                iexists sint.nat k, s.log.take (prev + sint.nat k), cfg', ccfg', cidx', li'
                iframe Hs Hcfgs Hcf1
                ipureintro
                obtain ⟨h1, h2, h3⟩ := matched_trunc s.log prev pt ents (sint.nat k) Hpm Hk.2.2 hb
                exact ⟨by congr 1; word, hklen, h3, h1, h2, Hgt, Hns⟩
            · rename_i hmiss2
              iintro %err ⟨%Herr, -, %lv2, Hplv2⟩ Htok
              cases err with
              | nil => exact absurd rfl Herr
              | ok ee =>
                try wp_auto
                -- (patch R4 (g)) a snapshot finished meanwhile may have this entry
                wp_apply wp_getLastSnapshot r γ rc i $$ [$Hr] as %si2 %stm2 #Hsn2
                ihave ⟨Happ, %Hsia2⟩ := aeCfg.snap_le_applied rc γ i a si2 stm2 $$ [$Happ $Hsn2]
                wp_if_destruct
                · -- it has: skip it
                  wp_for_post
                  iframe
                  iexists k + W64 1, _, _, si2
                  iframe
                  isplitr; · ipureintro; have := Ha.1; omega
                  ipureintro
                  have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by
                    have := Hentslen.1; word
                  refine ⟨by (clear_props_except [hk1]; word), by (clear_props_except [Hplen, Hentslen, Hif, hkl, hk1]; word), ?_⟩
                  rw [hk1]
                  have hsd : uint.nat si2 ≤ s.dur.1 := by have := Ha.1; omega
                  exact aeCfg.matched_skip s.log ents prev (sint.nat k) s.dur.1 e Hmd.2 Hk.2.2
                    (by rw [← Hplen, Hentslen.1]; word) (by have := Hlvf.1; (clear_props_except [Hlvf, Hif, hsd]; word)) He
                · wp_for_post
                  q_ret
                  iframe
                  -- (#68 H2b, helper rb) with the hook `noSnap`, the store holds the whole log: no miss
                  ipureintro
                  cases hns : rc.hk.noSnap
                  · rfl
                  exfalso
                  have hst := HA.2 hns (uint.nat lv.Index') (by rw [Hlvf.1]; omega) hidx
                  rw [hmiss2] at hst
                  unfold ent at hst
                  simp only at hst
                  rw [if_neg (by rw [Hlvf.1]; omega), List.getElem?_eq_getElem (by rw [Hlvf.1] at hidx ⊢; omega)] at hst
                  cases hst
        · -- every entry was already in the log
          q_exec
          iexists _
          iframe newEntries Htok Hannf Hst Hpw HS Happ
          ileft
          iframe Hs Hcfgs
          isplitr
          · ipureintro; rfl
          ipureintro
          have : sint.nat k = ents.length := by rw [← Hplen, Hentslen.1]; word
          rw [← this]; exact Hk.2.2
      rename_i v2
      iintro (⟨%Hv2, %ns, newEntries, Htok, Hannf, Hst, Hpw, HS, Happ, Hns⟩ | ⟨%Hv2, Hs, Hpw, HS, Happ, Htok, Hannf, Hst, Hcfgs, %Hnsf⟩)
      rotate_left
      · subst Hv2
        wp_auto
        q_ret
        iexists s.log, s.dur, g, cfg, ccfg, cidx, cli
        iframe Hcf0
        iframe
        ipureintro; exact ⟨⟨Nat.le_refl _, Hg⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, Hnsf⟩
      subst Hv2
      icases Hns with (⟨%Hns, Hs, %Hmf, Hcfgs⟩ |
        ⟨%j, %L', %cfg', %ccfg', %cidx', %li', ⟨%Hns, %Hj, %HL', %HpL, %HmL, %Hdj, %Hnself⟩, Hs, Hcfgs, #Hcf'⟩)
      · subst Hns
        wp_auto
        q_exec
        iexists s.log, s.dur, g, cfg, ccfg, cidx, cli
        iframe Hcf0
        iframe
        ipureintro; exact ⟨⟨Nat.le_refl _, Hg⟩, Hpm, Hmf, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
      subst Hns
      ihave Hsub := (ownSlice_slice (W64 j) rq.Entries'.len rq.Entries' DFrac.discard ptrs
        ⟨by (clear_props_except [Hplen, Hrv0, Hentslen, Hif, Hentswf, Hj]; word), by (clear_props_except [Hplen, Hrv0, Hentslen, Hif, Hentswf, Hj]; word), by word⟩).1 $$ Hents
      icases Hsub with ⟨-, #Hsub, -⟩
      have Hjl : j < ptrs.length := by rw [Hplen]; exact Hj
      have hjw : sint.nat (W64 (j : Int)) = j := by rw [Hentslen.1] at Hjl; (clear_props_except [Hplen, Hentslen, Hif, Hentswf, Hj]; word)
      have hss : subslice (sint.nat (W64 (j : Int))) (sint.nat rq.Entries'.len) ptrs = ptrs.drop j := by
        rw [hjw, ← Hentslen.1]; simp [subslice]
      ihave #Hsub2 : (slice.slice rq.Entries' Loc (W64 (j : Int)) rq.Entries'.len ↦*□ ptrs.drop j : IProp GF) $$ []
      · rw [← hss]; iexact Hsub
      have hsslen : (slice.slice rq.Entries' Loc (W64 (j : Int)) rq.Entries'.len).len =
          rq.Entries'.len - W64 (j : Int) := rfl
      wp_auto
      wp_if_destruct
      rotate_left
      · exfalso; rw [Hentslen.1] at Hjl; apply Hif; (clear_props_except [Hjl, Hentswf]; word)
      have Hlen' := Hentslen.1
      rw [Hplen] at Hlen'
      have hb1 : 0 ≤ sint.Z (rq.Entries'.len - W64 (j : Int) - W64 1) ∧
          sint.Z (rq.Entries'.len - W64 (j : Int) - W64 1) < sint.Z (rq.Entries'.len - W64 (j : Int)) := by
        constructor <;> word
      rw [if_pos hb1]
      have hNj : (sint.Z (rq.Entries'.len - W64 (j : Int) - W64 1)).toNat = ents.length - 1 - j := by (clear_props_except [Hlen', Hj, Hentswf]; word)
      obtain ⟨pL, HpLk⟩ : ∃ pL, ptrs[ents.length - 1]? = some pL :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      wp_apply wp_load_slice_index _ _ (ptrs.drop j) _ pL hb1.1 $$ [Hsub2] as -
      · iframe Hsub2; ipureintro; rw [hNj, List.getElem?_drop, ← HpLk]; congr 1; omega
      ihave HpLp := BigSepL.bigSepL_lookup HpLk $$ Hptrs
      icases HpLp with ⟨%eL, %HeL, #HlpL⟩
      unfold logPtr
      icases HlpL with ⟨%lvL, #HlvL, #HlviL⟩
      unfold logIs
      icases HlviL with ⟨%HlvLf, #HlvLd, #HlvLe⟩
      iStructNamedSuffix HlvL "_L"
      wp_auto
      wp_apply wp_min
      wp_apply wp_tryStageCommitIndex r γ rc i _ sst1 g $$ [$Hr $HS] as ⟨%g', HS, %Hg'⟩
      ihave #Hpd := ptrs_drop ptrs ents prev j $$ [Hptrs]
      · unfold logPtr logIs; iexact Hptrs
      unfold logPtr logIs
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave Hncl := srvOwn_facts_R γ rc i gd_top _ $$ [$HI $Hdur $Hs]
      imod Hncl $$ Hnc with ⟨Hnc, Hs, -, %HsfL⟩
      iframe Hnc
      imodintro
      have hLb : L'.length < 2 ^ 62 := HsfL.2.2.2.2.2.2.1
      have hEb : ents.length < 2 ^ 63 := by rw [← Hplen, Hentslen.1]; word
      -- the staged commit index: unchanged (`lc = none`), or the request's, learnt with the entries
      obtain ⟨lc, hlcpre, hlcn, hlcs⟩ : ∃ lc : Option Nat,
          (∀ v, lc = some v → v ≤ prev + ents.length ∧ 0 < Min.min lci v) ∧
          (lc = none → uint.nat g' ≤ s.dur.1) ∧ (∀ v, lc = some v → uint.nat g' ≤ Min.min lci v) := by
        by_cases hgd : uint.nat g' ≤ s.dur.1
        · exact ⟨none, ⟨fun _ h => by simp at h, fun _ => hgd, fun _ h => by simp at h⟩⟩
        · have hg'c : g' ≠ g := fun h => hgd (h ▸ Hg)
          have hc := Hg'.resolve_right hg'c
          have hmin : uint.nat g' = Min.min lci (prev + ents.length) := by
            show uint.nat g' = Nat.min lci (prev + ents.length)
            rw [hc, ← Hlcie]; have := HlvLf.1; split <;> (simp only [Nat.min_def]; split <;> word)
          refine ⟨some (prev + ents.length), ⟨fun v hv => ?_, fun h => by simp at h, fun v hv => ?_⟩⟩
          · simp only [Option.some.injEq] at hv; subst hv
            refine ⟨Nat.le_refl _, ?_⟩; omega
          · simp only [Option.some.injEq] at hv; subst hv; omega
      icases Hannf with ⟨Hannf, Hpv⟩
      ihave Hwin := storeLogs_fstore_win γ rc i { s with term := T, log := L' } prev pt ents lci j lc snd sst1 g'
          ⟨HpL, HmL, Or.inl ⟨Hj, HL'⟩, hlcpre⟩ Hj ⟨hlcn, hlcs⟩ (ae_notLeader Hcase Hnself)
          iprop(∃ d : Nat × Nat, ghostVar rc.dur.pw 1 (none : Option Pend) ∗
            srvV rc { s with term := T, log := L' ++ ents.drop j, dur := d } ∗ stVS rc sst1 g' ∗
            ⌜s.dur.1 ≤ d.1 ∧ uint.nat g' ≤ d.1⌝ ∗ ghostVar rc.dur.role (1 : Qp).half st1 ∗
            (rc.hk.net.flight i (.ae snd T prev pt ents lci) ∗ rc.hk.elect.pvSt i none))
          $$ HI Hdur Hpw Hs HS [Hae] Hst [Hannf] [Hpv]
      · simp only [pendHyps]; iexact Hae
      · iexact Hannf
      · iexact Hpv
      ihave Hwin2 := Hwin $$ []
      · iintro Hst Hfl Hpv %d Hpw Hs HS %hd -
        imodintro; iexists d; iframe Hpw Hs HS Hst; isplitr; · ipureintro; exact ⟨hd.1, hd.2.1⟩
        iframe Hfl Hpv
      imod Hwin2 with ⟨HW, HAU⟩
      rw [show prev + j + 1 = prev + 1 + j by omega]
      have hEb : ents.length < 2 ^ 63 := by rw [← Hplen, Hentslen.1]; word
      ihave Hpre : (⌜1 ≤ prev + 1 + j ∧ (ptrs.drop j).length = (ents.drop j).length ∧
          prev + 1 + j + (ents.drop j).length < 2 ^ 64 ∧ ents.drop j ≠ []⌝ : IProp GF) $$ []
      · ipureintro
        have hne : ents.drop j ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have h3 : 1 ≤ prev + 1 + j ∧ (ptrs.drop j).length = (ents.drop j).length ∧
            prev + 1 + j + (ents.drop j).length < 2 ^ 64 := by simp [Hplen]; omega
        exact ⟨h3.1, h3.2.1, h3.2.2, hne⟩
      wp_apply_core HstoreLogs $$ Hpre Hsub2 Hpd HW
      iintro HW Hnc
      imod HAU $$ HW Hnc with ⟨Hnc, HAU⟩
      iframe Hnc
      imodintro
      inext
      icases HAU with ⟨%A, Hown, Hcl⟩
      iexists A
      iframe Hown
      iintro ⟨Hown, Har⟩
      imod Hcl $$ [Hown Har] with ⟨Hcli, %d, Hpw, Hs, HS, %hd, Hst, Hannf⟩
      · iframe
      imodintro
      iframe Hcli
      iintro -
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave Hncl := srvOwn_facts_R γ rc i gd_top _ $$ [$HI $Hdur $Hs]
      imod Hncl $$ Hnc with ⟨Hnc, Hs, -, %Hsf2⟩
      iframe Hnc
      imodintro
      wp_auto
      ihave %Hsub2len := ownSlice_len _ _ _ $$ Hsub2
      ihave %Hcv := isRaft_cv r γ rc i $$ Hr
      ihave HI2 : (∃ (m : w64) (ne : Loc) (cfgm ccfgm : Configuration) (cidxm lim : w64),
          "i" ∷ i_ptr ↦ m ∗ "newEntry" ∷ newEntry_ptr ↦ ne ∗
          "Hcfgs" ∷ r.[Raft, go!"configurations"] ↦ configurations.mk ccfgm cidxm cfgm lim ∗
          "#Hcfm" ∷ cfgFacts γ (L' ++ ents.drop j) (prev + j + sint.nat m) a T cfgm ccfgm cidxm lim ∗
          "%Hm" ∷ ⌜0 ≤ sint.Z m ∧ sint.Z m ≤ sint.Z (rq.Entries'.len - W64 (j : Int))⌝ : IProp GF)
          $$ [i newEntry Hcfgs]
      · iexists W64 0, _, cfg', ccfg', cidx', li'
        iframe
        isplitr
        · rw [show prev + j + sint.nat (W64 0) = L'.length by rw [HL']; rfl]
          iapply cfgFacts_append γ L' (ents.drop j) a T cfg' ccfg' cidx' li' $$ Hcf'
        ipureintro; constructor <;> word
      wp_for HI2
      try simp only [if_decide_bool_eq_false, if_decide_bool_eq_true]
      wp_if_destruct
      · have hm1 : 0 ≤ sint.Z m ∧ sint.Z m < sint.Z (rq.Entries'.len - W64 (j : Int)) := ⟨Hm.1, by simpa using Hif⟩
        rw [if_pos hm1]
        have hml : j + sint.nat m < ptrs.length := by rw [Hplen, Hlen']; word
        obtain ⟨pm, Hpm_lookup⟩ : ∃ pm, ptrs[j + sint.nat m]? = some pm :=
          ⟨_, List.getElem?_eq_getElem hml⟩
        wp_apply wp_load_slice_index _ _ (ptrs.drop j) _ pm hm1.1 $$ [Hsub2] as -
        · iframe Hsub2; ipureintro
          rw [show (sint.Z m).toNat = sint.nat m from by word, List.getElem?_drop]; exact Hpm_lookup
        ihave Hpmp := BigSepL.bigSepL_lookup Hpm_lookup $$ Hptrs
        icases Hpmp with ⟨%em, %Hem, %lvm, #Hlvm, %Hlvmf, #Hlvmd, #Hlvme⟩
        have Hent := ent_store L' ents prev j (sint.nat m) HL'
        rw [Hem] at Hent
        have hkind2 := Hsf2.2.2.2.2.2.2.2.2 _ em Hent
        have hn1 : prev + 1 + j + sint.nat m = (prev + j + sint.nat m) + 1 := by omega
        rw [hn1] at Hent
        have hnL := (ent_some_bound _ _ _ Hent).2
        have hnb : prev + j + sint.nat m + 1 < 2 ^ 64 := by have := Hsf2.2.2.2.2.2.2.1; simp only at hnL this; omega
        have hm1' : sint.nat (m + W64 1) = sint.nat m + 1 := by (clear_props_except [hm1]; word)
        have ht := Hlvmf.2.2
        have hty23 : lvm.Type' ≠ W8 2 ∧ lvm.Type' ≠ W8 3 := by
          simp only [kCommand, kNoop, kBarrier, kConfig] at hkind2
          refine ⟨?_, ?_⟩ <;> intro h <;> rw [h] at ht <;> simp at ht <;> omega
        by_cases hk : em.kind = kConfig
        · -- a configuration entry: the latest becomes the committed configuration, the entry the latest
          have hcv := Hsf2.2.2.2.2.2.2.2.1 _ em Hent hk
          obtain ⟨ss, hd, hss⟩ := cfgDec_valid γ.srvs em.data (by rw [← Hcv]; exact hcv.1)
          iapply wp_ncfupd _ _ rfl
          iintro Hnc
          ihave Hncl := cfgPrevCommitted_R γ rc i gd_top { s with term := T, log := L' ++ ents.drop j, dur := d } (prev + j + sint.nat m + 1) em Hent hk $$ [$HI $Hdur $Hs]
          imod Hncl $$ Hnc with ⟨Hnc, Hs, #Hpc⟩
          iframe Hnc
          imodintro
          wp_apply wp_processConfigurationLogEntry false r γ pm lvm DFrac.discard ccfgm cfgm cidxm lim null
            $$ [$Hlvm $Hcfgs] as ⟨-, Hpost⟩
          · isplitr; · ipureintro; exact hty23
            iright
            isplitr
            · iexists ss; rw [← hd]; iframe Hlvmd; ipureintro; exact hss
            simp only [Bool.false_eq_true, ↓reduceIte]; iexact HlcI
          icases Hpost with (⟨%Hne, -⟩ | ⟨%c, %ss', ⟨%Hty, %Hss'⟩, Hcfgs, #Hd', Hcs, -⟩)
          · exfalso; apply Hne; simp only [kConfig] at hk; rw [hk] at ht; word
          wp_for_post_core
          imod ownSlice_persist $$ Hcs with #Hcs
          ihave %hd' := ownSlice_agree _ _ _ _ _ $$ Hlvmd Hd'
          ihave #Hcf2 := cfgFacts_step_cfg γ (L' ++ ents.drop j) (prev + j + sint.nat m) a T cfgm ccfgm c
            cidxm lim em ss' Hent hk hd' Hss' (by have := Ha.1; omega) hnb $$ [Hcfm Hcs Hpc]
          · iframe Hcfm Hcs
            simp only [Nat.add_sub_cancel]
            iexact Hpc
          have hix : lvm.Index' = W64 ((prev + j + sint.nat m + 1 : Nat) : Int) := by
            have hIdx := Hlvmf.1; (clear_props_except [hIdx, hnb]; word)
          try wp_auto
          iframe
          iexists m + W64 1, _, c, cfgm, lim, lvm.Index'
          iframe
          rw [hm1', hix, show prev + j + (sint.nat m + 1) = prev + j + sint.nat m + 1 by omega]
          iframe Hcf2
          ipureintro; constructor <;> word
        · wp_apply wp_processConfigurationLogEntry false r γ pm lvm DFrac.discard ccfgm cfgm cidxm lim null
            $$ [$Hlvm $Hcfgs] as ⟨-, Hpost⟩
          · isplitr; · ipureintro; exact hty23
            ileft; ipureintro
            intro h; apply hk; rw [h] at ht; simp only [kConfig]; word
          icases Hpost with (⟨%Hne, Hcfgs⟩ | ⟨%c, %ss', ⟨%Hty, -⟩, -⟩)
          rotate_left
          · exfalso; apply hk; rw [Hty] at ht; simp only [kConfig]; word
          ihave #Hcf2 := cfgFacts_step_other γ (L' ++ ents.drop j) (prev + j + sint.nat m) a T cfgm ccfgm
            cidxm lim em Hent hk $$ Hcfm
          wp_for_post
          iframe
          iexists m + W64 1, _, cfgm, ccfgm, cidxm, lim
          iframe
          rw [hm1', show prev + j + (sint.nat m + 1) = prev + j + sint.nat m + 1 by omega]
          iframe Hcf2
          ipureintro; constructor <;> word
      · rw [if_pos hb1]
        wp_apply wp_load_slice_index _ _ (ptrs.drop j) _ pL hb1.1 $$ [Hsub2] as -
        · iframe Hsub2; ipureintro; rw [hNj, List.getElem?_drop, ← HpLk]; congr 1; omega
        wp_apply wp_setLastLog r γ rc i _ a lvL.Index' lvL.Term' $$ [$Hr $Hll $Happ] as ⟨Hll, Happ⟩
        · ipureintro; have := Ha.1; have := HlvLf.1; omega
        q_exec
        iexists L' ++ ents.drop j, d, g', cfgm, ccfgm, cidxm, lim
        have hEL := ent_store L' ents prev j (ents.length - 1 - j) HL'
        rw [show j + (ents.length - 1 - j) = ents.length - 1 by omega, HeL] at hEL
        have hlenL : (L' ++ ents.drop j).length = prev + ents.length := by simp; omega
        have hlast : lastTerm (L' ++ ents.drop j) = eL.term := by
          unfold lastTerm; rw [hlenL]
          rw [show prev + ents.length = prev + 1 + j + (ents.length - 1 - j) by omega]
          exact termAt_of_ent hEL
        rw [show (uint.nat lvL.Index', uint.nat lvL.Term') = ((L' ++ ents.drop j).length,
            lastTerm (L' ++ ents.drop j)) by rw [hlenL, hlast, HlvLf.1, HlvLf.2.1]; congr 1; omega]
        have hmn : prev + j + sint.nat m = (L' ++ ents.drop j).length := by
          rw [hlenL]; have := Hm.2; have := Hlen'; word
        rw [hmn]
        iframe Hcfm
        iframe
        ipureintro
        exact ⟨hd, (matched_store L' prev pt ents j HpL HmL HL' (by omega)).1,
          (matched_store L' prev pt ents j HpL HmL HL' (by omega)).2,
          fun h1 h2 => absurd ⟨h1, h2⟩ Hnself⟩
    · q_exec
      iexists s.log, s.dur, g, cfg, ccfg, cidx, cli
      iframe Hcf0
      iframe
      ipureintro
      refine ⟨⟨Nat.le_refl _, Hg⟩, Hpm, ?_, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
      have : ents.length = 0 := by rw [← Hplen, Hentslen.1]; word
      rw [this]; exact matched_zero _ _ _
  rename_i v3
  ihave #Hlciok := aeValid_lciOk γ T prev pt ents lci $$ Hae
  iintro (⟨%Hv3, %L5, %d5, %g5, %cfg5, %ccfg5, %cidx5, %li5, Hs, Hpw, HS, Happ, %Hd5, Hll, Hrsp, Htok, Hannf, Hcfgs, #Hcf5, %Hm5, Hst⟩ |
    ⟨%Hv3, %L5, %d5, %g5, %cfg5, %ccfg5, %cidx5, %li5, Hs, Hpw, HS, Happ, %Hd5, Hll, Hrsp, Htok, Hannf, Hcfgs, #Hcf5, %Hl5, Hst, %Hnsf5⟩)
  all_goals (icases Hannf with ⟨Hannf, Hpv⟩; ihave Htn := Htnb $$ Hpv)
  rotate_left
  · -- reading the store failed: respond (failure)
    subst Hv3
    wp_auto
    imod stArm_final γ i ℓ st1 T s.log L5 s.cidx s.cidx a a lci cidx cli cidx5 li5
      (fun h1 h2 => ⟨(Hl5 h1 h2).1, (Hl5 h1 h2).2.2⟩) (Nat.le_refl _) (Or.inl rfl)
      (Or.inl fun h1 h2 => (Hl5 h1 h2).2.1) $$ [$HI $Hlead_l $Hlciok $Hstl] with Hstl
    ae_done ({ s with term := T, log := L5, dur := d5 }) false ⟨rfl, fun h => by cases h⟩
    ihave Hdone : rc.hk.net.done i (.ae snd T prev pt ents lci) γc rv.Success' (uint.nat rv.Term') $$ [Hdone]
    · rw [Hrv.2.1, Hrv.2.2]; iexact Hdone
    iapply wp_fupd
    wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [$rpc $Hbag Hrsp Hdone] as ⟨rpc, Hsent⟩
    · iapply aeRespP_intro $$ [$Hrsp Hdone]
      isplitr; · iapply aeFail_pure; left; exact Hnsf5
      isplitl [Hdone]; · iexact Hdone
      iframe Hrvt
      isplitr
      · ileft; ipureintro; exact Hrv.2.1
      rw [Hrv.1]; unfold hdrOk; iexact Hh0
    ae_sentv
    iapply HΦ
    ihave Hmo := mainOwnAtG_ae r γ rc i { s with term := T, log := L5, dur := d5 } st1 a sst1 g5 cfg5 ccfg5 cidx5 li5
        lch γl bs cmp Hvm1 Hd5.2 ⟨Nat.le_trans Ha.1 Hd5.1, Ha.2⟩ Hcmp Hcap (mslotJ rc.hk i st b o st1)
        $$ [Hs HS Hll Hst Hstl Happ Hprod Hcfgs Hlown Hpw Hvreg Hpnd Hcomp Htn]
    · iframe; iframe #
    icases mainOwnAtG_J r γ rc i { s with term := T, log := L5, dur := d5 } st1 st b o $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
    iexists { s with term := T, log := L5, dur := d5 }, st1, b', o'
    iframe Htok Hmo HF
    isplitr; · ipureintro; exact Hrel
    iapply ae_post γ i ℓ st st1 s { s with term := T, log := L5, dur := d5 } T Hcase rfl (fun h1 h2 => (Hl5 h1 h2).1) $$ Hlead_l
  subst Hv3
  wp_auto
  -- (#68 H2b, helper rx: sd's finding 1) the follower's acknowledgement, before the commit index is set
  -- (so a follower commit's provenance, `cidxWhy`, carries it)
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hncl := ackFollower_R γ rc i gd_top { s with term := T, log := L5, dur := d5 } prev pt ents lci ⟨Hm5.1, Hm5.2.1⟩ $$ [$HI $Hdur $Hs $Hae]
  imod Hncl $$ Hnc with ⟨Hnc, Hs, #Hack⟩
  iframe Hnc
  imodintro
  ihave #HackT : ackIs γ i T (prev + ents.length) $$ [Hack]
  · iexact Hack
  -- (#68 H2b, helper hc: FC1) the success answer is decided before the commit index moves: the client's `done`
  -- (`respLaw`) on the request's channel `γc`, from its flight token (its `fseen` minted first); a follower
  -- commit's provenance (`cidxWhy`) names it, and the half of the pending-write record the client keeps freezes
  -- raft's durable state from here to the send
  ihave ⟨Hannf, #Hseen⟩ := rc.hk.net.fseen_mint i (.ae snd T prev pt ents lci) $$ Hannf
  ae_done ({ s with term := T, log := L5, dur := d5 }) true ⟨rfl, fun _ => ⟨rfl, Hm5.1, Hm5.2.1⟩⟩
  ihave #Hdone : rc.hk.net.done i (.ae snd T prev pt ents lci) γc true T $$ [Hdone]
  · iexact Hdone
  wp_join iprop(∃ (d : Nat × Nat) (c : Nat) (a6 : Nat) (ccfg6 : Configuration) (cidx6 : w64),
      srvV rc { s with term := T, log := L5, dur := d, cidx := c } ∗
      monoNatAuthOwn rc.dur.applied (1 : Qp).half a6 ∗
      ⌜a6 ≤ d.1 ∧ a ≤ a6 ∧ c ≤ a6 ∧ (c = s.cidx ∨ c ≤ lci) ∧ (cidx6 = cidx5 ∨ uint.nat li5 ≤ c) ∧ d5.1 ≤ d.1⌝ ∗
      fsmProd γ rc a6 ∗
      r.[Raft, go!"configurations"] ↦ configurations.mk ccfg6 cidx6 cfg5 li5 ∗
      cfgFacts γ L5 L5.length a6 T cfg5 ccfg6 cidx6 li5 ∗
      rtok tid ∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half cmp ∗
      cidxLb rc (Nat.min lci (prev + ents.length)))
    at next with [Hs Happ Hprod Hcfgs Htok Hpw Hcomp]
    as ⟨%d6, %c6, %a6, %ccfg6, %cidx6, Hs, Happ, %Ha6, Hprod, Hcfgs, #Hcf6, Htok, Hpw, Hcomp, #HcLm⟩
  · iapply wp_ncfupd _ _ rfl
    iintro Hnc
    ihave Hncl := srvOwn_facts_R γ rc i gd_top _ $$ [$HI $Hdur $Hs]
    imod Hncl $$ Hnc with ⟨Hnc, Hs, -, %Hsf5⟩
    iframe Hnc
    imodintro
    -- (patch R5) `idx := min(LeaderCommitIndex, PrevLogEntry + len(Entries))`, set only if above the commit index
    have hpl : prev + ents.length < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos ents.length with h0 | hpos
      · rw [h0, ← Hpreve]; word
      · have h1 := (Hm5.2.1.2 (ents.length - 1) (by omega)).1
        have h2 := Hsf5.2.2.2.2.2.2.1
        simp only at h2
        omega
    have hsum : uint.nat (rq.PrevLogEntry' + rq.Entries'.len) = prev + ents.length := by
      have h1 := Hentslen.1
      rw [Hplen] at h1
      have h2 := Hentslen.2
      have h3 := hpl
      rw [← Hpreve, h1] at h3 ⊢
      (clear_props_except [Hplen, Hpreve, Hentslen, hpl, h2]; word)
    wp_apply wp_min
    have hidx : uint.nat (if uint.Z rq.LeaderCommitIndex' ≤ uint.Z (rq.PrevLogEntry' + rq.Entries'.len)
        then rq.LeaderCommitIndex' else rq.PrevLogEntry' + rq.Entries'.len) =
        Nat.min lci (prev + ents.length) := by
      rw [← Hlcie, ← hsum]; split <;> (simp only [Nat.min_def]; split <;> word)
    generalize hI : (if uint.Z rq.LeaderCommitIndex' ≤ uint.Z (rq.PrevLogEntry' + rq.Entries'.len)
        then rq.LeaderCommitIndex' else rq.PrevLogEntry' + rq.Entries'.len) = idx at hidx ⊢
    wp_apply wp_getCommitIndex.1 r γ rc i { s with term := T, log := L5, dur := d5 } $$ [$HI $Hcc $Hdur $Hs] as Hs
    -- (#68 H2b, helper hc: FC2) the commit index's lower bound now (for the branch that keeps it)
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod (cidxCell_lb_R γ rc i r { s with term := T, log := L5, dur := d5 }) $$ [$Hdur $Hcc $Hs] Hnc
      with ⟨Hnc, Hs, #HcLs⟩
    iframe Hnc
    imodintro
    wp_if_destruct
    · -- learn the commit index, up to the last index the request covers
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave Hlearn : (|NC={⊤}=> ∃ d : Nat × Nat, srvV rc { s with term := T, log := L5, dur := d } ∗
          ⌜uint.nat idx ≤ d.1 ∧ d5.1 ≤ d.1⌝) $$ [Hs]
      · by_cases h0 : 0 < Nat.min lci (prev + ents.length)
        · iapply ncfupd_wand
          isplitl [Hs]
          · iapply learnCommitFollower_R γ rc i gd_top { s with term := T, log := L5, dur := d5 } prev pt ents lci
              (prev + ents.length) ⟨Hm5.1, Hm5.2.1, Nat.le_refl _, h0⟩ $$ [$HI $Hdur $Hs $Hae]
          iintro ⟨%d, Hs, -, %Hd⟩
          iexists d
          iframe
          ipureintro; rw [hidx]
          simp only at Hd
          rw [Hd]; exact ⟨Nat.le_max_right _ _, Nat.le_max_left _ _⟩
        · iintro Hnc'
          imodintro
          iframe Hnc'
          iexists d5
          iframe
          ipureintro; rw [hidx]; exact ⟨by have := Hsf5.2.2.1; omega, Nat.le_refl _⟩
      imod Hlearn $$ Hnc with ⟨Hnc, %d, Hs, %Hd⟩
      -- (#68 H2b, helper rx) the new commit index is durable (`durLb`)
      ihave Hdl := srvOwn_durLb_R γ rc i gd_top { s with term := T, log := L5, dur := d } $$ [$HI $Hdur $Hs]
      imod Hdl $$ Hnc with ⟨Hnc, Hs, #Hdl⟩
      iframe Hnc
      imodintro
      ihave #Hdli : durLb γ i (uint.nat idx) $$ [Hdl]
      · iapply durLb_mono γ i d.1 (uint.nat idx) Hd.1 $$ Hdl
      -- (#68 hook R4) the commit index's provenance: a follower commit, within the request's
      -- (#68 hook R5) the request in flight's `fseen`, (helper hc: FC1) and its answer's `done`
      ihave #Hcwhy : ⌜uint.nat idx = 0⌝ ∨ cidxWhy γ rc i (uint.nat idx) $$ []
      · unfold cidxWhy; iright; iright; ileft
        iexists T, prev, pt, ents, lci, snd, γc
        iframe #
        ipureintro; rw [hidx]
        constructor <;> (simp only [Nat.min_def]; split <;> omega)
      wp_apply wp_setCommitIndex r γ rc i idx
        iprop(srvV rc { s with term := T, log := L5, dur := d, cidx := uint.nat idx }) $$ [$Hcc Hs] as ⟨Hs, #HcL⟩
      · iintro %c0 Hc0
        iapply ncfupd_wand
        isplitl [Hs Hc0]
        · iapply setCidx_R γ rc i gd_diff_cidxN { s with term := T, log := L5, dur := d } (uint.nat idx) c0 Hd.1
            $$ [$HI $Hdur $Hs $Hc0]
        iintro ⟨Hs, Hc0, %hc0⟩
        iframe Hc0 Hs
        isplitr
        · ipureintro; rw [hc0]; simp only; have := Hif; word
        iapply cidxProv_intro γ rc i (uint.nat idx) $$ [$Hcwhy $Hdli]
      ihave %Hcf5p := cfgFacts_pure γ L5 L5.length a T cfg5 ccfg5 cidx5 li5 $$ Hcf5
      wp_join iprop(∃ (ccfg6 : Configuration) (cidx6 : w64),
          srvV rc { s with term := T, log := L5, dur := d, cidx := uint.nat idx } ∗
          r.[Raft, go!"configurations"] ↦ configurations.mk ccfg6 cidx6 cfg5 li5 ∗
          cfgFacts γ L5 L5.length (Max.max a (uint.nat idx)) T cfg5 ccfg6 cidx6 li5 ∗
          ⌜cidx6 = cidx5 ∨ uint.nat li5 ≤ uint.nat idx⌝)
        with [Hs Hcfgs] as ⟨%ccfg6, %cidx6, Hs, Hcfgs, #Hcf6, %Hcl6⟩
      · -- the commit index reaches the latest configuration: it is the committed one
        have hli : uint.nat li5 ≤ uint.nat idx := by word
        iapply wp_ncfupd _ _ rfl
        iintro Hnc
        ihave Hncl := cmtIdx_dur_R γ rc i gd_top { s with term := T, log := L5, dur := d, cidx := uint.nat idx } (uint.nat li5) (by simp only; omega) $$ [$HI $Hdur $Hs]
        imod Hncl $$ Hnc with ⟨Hnc, Hs, #Hcl⟩
        iframe Hnc
        imodintro
        wp_apply wp_setCommittedConfiguration r ccfg5 cfg5 cidx5 li5 cfg5 li5 $$ [$Hcfgs] as Hcfgs
        wp_join_done
        iexists cfg5, li5
        iframe Hcfgs Hs
        isplitl
        · iapply cfgFacts_commit γ L5 L5.length a (Max.max a (uint.nat idx)) T cfg5 ccfg5 cidx5 li5
            $$ [$Hcf5 Hcl]
          iexact Hcl
        ipureintro; right; exact hli
      · iexists ccfg5, cidx5
        iframe Hcfgs Hs
        isplitl
        · iapply cfgFacts_mono_a γ L5 L5.length a (Max.max a (uint.nat idx)) T cfg5 ccfg5 cidx5 li5
            (fun h => by word) $$ Hcf5
        ipureintro; left; rfl
      wp_apply wp_processLogs r γ rc i idx _ ∅ _ a cmp tid $$ [$Hr $Hs $Hprod $Happ $Htok $Hcomp]
        as ⟨Hs, Hprod, Happ, Hcomp, Htok, -⟩
      · isplitr; · ipureintro; exact Hd.1
        isplitr; · iexact HcL
        isplitr; · ipureintro; exact Hcmp
        isplitr; · ileft; ipureintro; exact ⟨rfl, rfl⟩
        iapply BigSepM.bigSepM_empty.2; iempintro
      -- (#68 H2b, helper hc: FC2) the commit index's lower bound the answer carries
      ihave #HcLm : cidxLb rc (Nat.min lci (prev + ents.length)) $$ [HcL]
      · rw [← hidx]; iexact HcL
      wp_join_done
      iexists d, uint.nat idx, Max.max a (uint.nat idx), ccfg6, cidx6
      iframe HcLm
      iframe Hcf6
      iframe
      ipureintro
      refine ⟨Nat.max_le.2 ⟨by have := Ha.1; omega, Hd.1⟩, Nat.le_max_left _ _, Nat.le_max_right _ _,
        Or.inr (by rw [hidx]; exact Nat.min_le_left _ _), Hcl6, Hd.2⟩
    · -- (#68 H2b, helper hc: FC2) the commit index already covers the request's: its lower bound
      have hle : uint.nat idx ≤ s.cidx := by
        have := Hif; have h1 := Hsf5.2.2.1; have h2 := Hsf5.2.1; have h3 := Hsf5.2.2.2.2.2.2.1
        simp only at h1 h2 h3; (clear_props_except [Hsf5, hI, hidx, Hif]; word)
      ihave #HcLm : cidxLb rc (Nat.min lci (prev + ents.length)) $$ [HcLs]
      · rw [← hidx]; iapply cidxLb_le rc _ _ hle $$ HcLs
      wp_join_done
      iexists d5, s.cidx, a, ccfg5, cidx5
      iframe HcLm
      iframe Hcf5
      iframe
      ipureintro; exact ⟨Nat.le_trans Ha.1 Hd5.1, Nat.le_refl _, Ha.2, Or.inl rfl, Or.inl rfl, Nat.le_refl _⟩
  -- success: acknowledge, then respond
  imod stArm_final γ i ℓ st1 T s.log L5 s.cidx c6 a a6 lci cidx cli cidx6 li5
    (fun h1 h2 => ⟨(Hm5.2.2 h1 h2).1, (Hm5.2.2 h1 h2).2.2⟩) Ha6.2.1 Ha6.2.2.2.1
    (by rcases Ha6.2.2.2.2 with h | h
        · left; intro h1 h2; rw [h]; exact (Hm5.2.2 h1 h2).2.1
        · right; exact h) $$ [$HI $Hlead_l $Hlciok $Hstl] with Hstl
  wp_apply wp_setLastContact r γ rc i $$ [$Hr]
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hncl := srvOwn_now_R γ rc i gd_top _ ss $$ [$HI $Hdur $Hs $Hss]
  imod Hncl $$ Hnc with ⟨Hnc, Hs, %sq, #Hsq, %Hsq⟩
  iframe Hnc
  imodintro
  ihave Hdone : rc.hk.net.done i (.ae snd T prev pt ents lci) γc true (uint.nat rv.Term') $$ [Hdone]
  · rw [Hrv.2.2]; iexact Hdone
  iapply wp_fupd
  wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [$rpc $Hbag Hrsp Hdone] as ⟨rpc, Hsent⟩
  · iapply aeRespP_intro $$ [$Hrsp Hdone]
    isplitr; · iapply aeFail_pure; right; right; left; rfl
    isplitl [Hdone]; · iexact Hdone
    iframe Hrvt
    isplitr
    · iright
      isplitr
      · iright; iexact Hack
      isplitr
      · unfold respWit
        iexists sq
        iframe Hsq
        ipureintro; exact ⟨Hsq.1, Hsq.2.1⟩
      -- (#68 H2b, helper hc: FC2) the commit lower bound, of the ghost the client's tie names
      ihave #HtieC := srvDurInv_tieC γ rc i $$ Hdur
      iexists rc.dur.ci
      isplitr; · iexact HtieC
      iexact HcLm
    rw [Hrv.1]; unfold hdrOk; iexact Hh0
  ae_sentv
  iapply HΦ
  ihave Hmo := mainOwnAtG_ae r γ rc i { s with term := T, log := L5, dur := d6, cidx := c6 } st1 a6 sst1 g5
      cfg5 ccfg6 cidx6 li5 lch γl bs cmp Hvm1 (Nat.le_trans Hd5.2 Ha6.2.2.2.2.2) ⟨Ha6.1, Ha6.2.2.1⟩ (by omega) Hcap (mslotJ rc.hk i st b o st1)
      $$ [Hs HS Hll Hst Hstl Happ Hprod Hcfgs Hlown Hpw Hvreg Hpnd Hcomp Htn]
  · iframe; iframe #
  icases mainOwnAtG_J r γ rc i { s with term := T, log := L5, dur := d6, cidx := c6 } st1 st b o $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
  iexists { s with term := T, log := L5, dur := d6, cidx := c6 }, st1, b', o'
  iframe Htok Hmo HF
  isplitr; · ipureintro; exact Hrel
  iapply ae_post γ i ℓ st st1 s { s with term := T, log := L5, dur := d6, cidx := c6 } T Hcase rfl
    (fun h1 h2 => (Hm5.2.2 h1 h2).1) $$ Hlead_l
