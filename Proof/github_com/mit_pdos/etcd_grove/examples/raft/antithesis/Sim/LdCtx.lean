/-
Lean-first (no Rocq counterpart).

# A reported `Ready`'s context, node-local (`LdCtx`)

`RdCtx` (`Ready.lean`) is what a reported `Ready` starts from in B1: the whole relation `AntSim` at
the state after `GC`, every node's disk raft's state. The leader kinds' `InMemory` evaluations read
less: the binding's facts (`BindingOk`, `GlobalOk`), the network's and the node's own facts, the node's
disk its raft state, and the uniqueness of a term's leader. `LdCtx` is that part, with the network
read at `liftC S1` (the commits raised to the announced ones: the state a B1 lemma reads
while other nodes have writes queued, parity B2's `-parallel`). B1's `RdCtx` gives it
(`RdCtx.toLd`: no write is queued, `liftC S1 = S1`); so does the B2 relation for a `-parallel`
leader with no write queued (`MemCtx.lean`) (#33 parity B2, Sim round 10).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Ready
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.LiftC
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.BindM

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3 AntCheck

section ldctx
variable [GooseExts]

/-- `commit_recorded` over `BindingOkM` (the conjuncts it reads are `BindingOk`'s). -/
theorem commit_recordedM {R : RunCfg} {dec : CCDec} {S : State} {n : Fin R.N} {lg : List EntryM} {c : Nat}
    (hb : BindingOkM R dec S)
    (hlg : S.log[n.val]! = logOf lg) (hc : (c : Int) ≤ S.commitIndex[n.val]!) :
    c = 0 ∨ (c ≤ lg.length ∧ c ≤ S.chain.length ∧
      (∃ x ∈ S.termLen, x.1 ≤ S.currentTerm[n.val]! ∧ (c : Int) ≤ x.2) ∧
      S.chain.take c = (logOf lg).take c) := by
  obtain ⟨h1, h2⟩ := hb.2.2.1 n
  rcases hb.2.2.2.1 n with h0 | ⟨x, hx, hx1, hx2⟩
  · left; omega
  · right
    have hlen := congrArg List.length h2
    rw [hlg] at h2 hlen
    simp only [List.length_take, logOf_length] at hlen
    refine ⟨by omega, by omega, ⟨x, hx, hx1, by omega⟩, ?_⟩
    have e : c = min c (S.commitIndex[n.val]!).toNat := by omega
    rw [e, ← List.take_take, ← List.take_take, h2]

/-- **A reported `Ready`'s node-local context** at node `n`, at the binding's state `S1` (after
`GC`): `RdCtx` without the checker's prefix, the `GC` run and the whole relation; in their place the
binding's and the node's facts at `S1`, the network's at `liftC S1`, the node's disk its raft state,
and a term's leader unique. -/
structure LdCtx (R : RunCfg) (dec : CCDec) (V : Fin R.N → NodeView) (net : List Msg)
    (xnet : List XMsg) (G : RaftFacts) (n : Fin R.N) (r₁ : RState) (rd : ReadyD)
    (S1 : State) : Prop where
  hl : RaftLaws G
  hgo1 : GlobalOk R S1 net G
  hsh : Shape R S1
  hb : BindingOkM R dec S1
  hnet : NetOk R (liftC S1) net
  hv : NodeOk R dec S1 net n (V n)
  hdn : (V n).dur = durOf (V n).r
  hlu : ∀ k : Fin R.N, S1.role[k.val]! = leader →
    S1.leaders.contains { server := nameOf (nodeId n), term := S1.currentTerm[k.val]! } = true → k = n
  hc : S1.cfg = R.cfg
  hn3 : n.val < S1.role.length
  hct3 : n.val < S1.currentTerm.length
  hlg3 : n.val < S1.log.length
  d1 : S1.currentTerm[n.val]! = uint.Z (V n).ps.term
  d2 : S1.vote n.val = nameOf (V n).ps.vote
  d3 : S1.log[n.val]! = logOf (V n).ps.log
  d4 : S1.commitIndex[n.val]! = uint.Z (V n).ps.commit
  d5 : S1.role[n.val]! = roleOf (V n).ps.role
  d7 : (V n).ps.outbox = []
  d8 : (V n).ps.base = base0
  d9 : LogIdx (V n).ps.log
  hconf : S1.config[n.val]! = confView R.N (V n).r.cfg
  hcf : (V n).r.cfg.cfg = CfgM.simple R.voters0 ∅
  hcc : R.md.confChanges = false
  hsnf : R.md.snapshots = false
  hq0 : S1.queue[n.val]! = []
  hpre : rd.pre = true → r₁.p.role = .follower
  hsn : rd.snap = none
  hfl : r₁.full = r₁.p.log
  hrf : ReadyFacts G (nodeId n) r₁
  hr : ReachP (R.k n) (CfgM.simple R.voters0 ∅) (nodeId n) net xnet (V n) r₁.p
  hro : ReadyOutP R n (V n) r₁ rd
  htold : (V n).byE = go!"recv" → (V n).told = true
  htb : uint.Z (V n).ps.term + 1 < 2 ^ 64
  hin : ∀ m ∈ net, RdTy m.ty → InMsg m
  hqs : ∀ q ∈ (V n).qs, q.ty ≠ .preVoteResp → SelfMsg (nodeId n) (V n).ps.term q
  hqc : (V n).ps.role = .candidate → ∀ q ∈ (V n).qs, q.ty ≠ .preVoteResp → q.ty = .voteResp
  hso : SelfOut (CfgM.simple R.voters0 ∅) (R.k n) (nodeId n) r₁.p
  hvs : (V n).ps.role ≠ .follower → (V n).ps.vote = nodeId n
  hvs1 : r₁.p.role ≠ .follower → r₁.p.vote = nodeId n
  hk : ReadyKind (CfgM.simple R.voters0 ∅) (nodeId n) net xnet (V n) r₁.p rd

/-- **What a reported `Ready` at node `n` starts from** (below `mskB1`, `rdCtx_of`; parity B2,
`rdCtxD_of`): the node-local context `LdCtx`, the kind-independent fields of the new view
(`AfterOk`), every leader's own record in `leaders`, C4's leader commits over the announced ones
(`LeadCommitMsgOkD`) and the transfer messages' terms. The kind proofs read nothing else, so they
conclude `ReadyGoal` (`Ready`'s evaluation and `ReadyOk`), which B1 (`ready_finish`) and B2
(`ready_relD`) finish (#33 parity B2, Sim round 25). -/
structure RdCtx (R : RunCfg) (dec : CCDec) (V : Fin R.N → NodeView) (net : List Msg)
    (xnet : List XMsg) (G : RaftFacts) (n : Fin R.N) (r₁ : RState) (rd : ReadyD) (S1 : State) : Prop
    extends LdCtx R dec V net xnet G n r₁ rd S1 where
  ha : AfterOk R dec V n ((V n).afterReady r₁ rd)
  hlk : ∀ k : Fin R.N, S1.role[k.val]! = leader →
    S1.leaders.contains { server := nameOf (nodeId k), term := S1.currentTerm[k.val]! } = true
  hlc : LeadCommitMsgOkD R.N S1 net
  hxn : XNetOk R S1 xnet

section rdctx
variable {R : RunCfg} {dec : CCDec} {V : Fin R.N → NodeView} {net : List Msg} {xnet : List XMsg}
  {G : RaftFacts} {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {S1 : State}

theorem RdCtx.toLd (hx : RdCtx R dec V net xnet G n r₁ rd S1) : LdCtx R dec V net xnet G n r₁ rd S1 :=
  hx.toLdCtx

end rdctx

/-- **A `Ready`'s evaluation and side conditions**: `Ready` at `S1` of the report `ev` is
`rdS (odS …) r` with `ReadyOk` for the view `w`. -/
def ReadyResAt (R : RunCfg) (dec : CCDec) (V : Fin R.N → NodeView) (net : List Msg) (G : RaftFacts)
    (n : Fin R.N) (S1 : State) (ev : Event) (w : NodeView) : Prop :=
  ∃ (t1 : Int) (vo : Option Str) (L1 : List Entry) (c1 : Int) (ro : List Str) (cf : Confirmed)
    (M : List Fact) (Vs : List VoteRec) (ld : List LeaderRec) (ll : TermFn (List Entry)) (p : Pre)
    (ch : List Entry) (tl : TermFn Int) (vi : SSet) (r : MemResult),
    S1.ready n.val ev = .ok (some (rdS (odS S1 n.val t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi) r)) ∧
    ReadyOk R dec S1 V net G n w t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi r

/-- What each kind of a reported `Ready` concludes: its report's evaluation at `S1`, the `Ready`'s
fields read off its state (`ReadyOutP`), with `ReadyOk` for the view after it. -/
def ReadyGoal (R : RunCfg) (dec : CCDec) (V : Fin R.N → NodeView) (net : List Msg) (G : RaftFacts)
    (n : Fin R.N) (r₁ : RState) (rd : ReadyD) (S1 : State) : Prop :=
  ReadyResAt R dec V net G n S1
    (evReady (nodeId n) (V n).byE (roleStr rd.pre r₁.p.role) r₁.p.term r₁.p.vote r₁.p.commit rd.ents)
    ((V n).afterReady r₁ rd)

/-- A kind's last step: `Ready`'s evaluation at the reported role, a pre-candidate's report the
same (`ready_pre_eq`). -/
theorem RdCtx.finish {R : RunCfg} {dec : CCDec} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} {G : RaftFacts} {n : Fin R.N} {r₁ : RState} {rd : ReadyD}
    {S1 : State} (hx : RdCtx R dec V net xnet G n r₁ rd S1) {w : NodeView} {b : Str}
    {t v c : w64} {es : List EntryM} {t1 : Int} {vo : Option Str} {L1 : List Entry} {c1 : Int}
    {ro : List Str} {cf : Confirmed} {M : List Fact} {Vs : List VoteRec} {ld : List LeaderRec}
    {ll : TermFn (List Entry)} {p : Pre} {ch : List Entry} {tl : TermFn Int} {vi : SSet}
    {r : MemResult}
    {rl : Role} (hrl : r₁.p.role = rl)
    (h : S1.ready n.val (evReady (nodeId n) b (roleOf rl) t v c es) =
      .ok (some (rdS (odS S1 n.val t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi) r)))
    (hok : ReadyOk R dec S1 V net G n w t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi r) :
    ReadyResAt R dec V net G n S1 (evReady (nodeId n) b (roleStr rd.pre rl) t v c es) w := by
  refine ⟨t1, vo, L1, c1, ro, cf, M, Vs, ld, ll, p, ch, tl, vi, r, ?_, hok⟩
  cases hp : rd.pre
  · exact h
  · have hf : rl = .follower := hrl.symm.trans (hx.hpre hp)
    subst hf
    show S1.ready n.val (evReady (nodeId n) b go!"precandidate" t v c es) = _
    rw [ready_pre_eq]; exact h

/-- The `Ready`'s state keeps the base `base0` (`ReadyOutP`, snapshots off). -/
theorem LdCtx.base1 {R : RunCfg} {dec : CCDec} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} {G : RaftFacts} {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {S1 : State}
    (hx : LdCtx R dec V net xnet G n r₁ rd S1) : r₁.p.base = base0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsnapC, -⟩ := hx.hro
  exact (hsnapC hx.hsnf).1

/-- The `Ready`'s log's indices are its positions (`ReadyOutP`'s `LogIdx`, no ghost prefix). -/
theorem LdCtx.logIdx1 {R : RunCfg} {dec : CCDec} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} {G : RaftFacts} {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {S1 : State}
    (hx : LdCtx R dec V net xnet G n r₁ rd S1) : LogIdx r₁.p.log := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hidx, -⟩ := hx.hro
  rw [hx.hfl] at hidx; exact hidx

/-- Bootstrapped, a `Ready`'s term at least the node's old one is past `0`. -/
theorem LdCtx.boot1 {R : RunCfg} {dec : CCDec} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} {G : RaftFacts} {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {S1 : State}
    (hx : LdCtx R dec V net xnet G n r₁ rd S1)
    (hle : uint.Z (V n).ps.term ≤ uint.Z r₁.p.term) : R.boot = true → 1 ≤ uint.Z r₁.p.term := by
  intro hb
  have h1 := hx.hb.bootTermOk.1 n
  have e1 : S1.bootTerm = 1 := by
    unfold State.bootTerm; rw [hx.hc]; show (if R.boot = true then (1 : Int) else 0) = 1; simp [hb]
  rw [hx.d1] at h1; omega

section rdctx2
variable {R : RunCfg} {dec : CCDec} {V : Fin R.N → NodeView} {net : List Msg} {xnet : List XMsg}
  {G : RaftFacts} {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {S1 : State}

theorem RdCtx.base1 (hx : RdCtx R dec V net xnet G n r₁ rd S1) : r₁.p.base = base0 := hx.toLdCtx.base1
theorem RdCtx.logIdx1 (hx : RdCtx R dec V net xnet G n r₁ rd S1) : LogIdx r₁.p.log := hx.toLdCtx.logIdx1
theorem RdCtx.boot1 (hx : RdCtx R dec V net xnet G n r₁ rd S1)
    (hle : uint.Z (V n).ps.term ≤ uint.Z r₁.p.term) : R.boot = true → 1 ≤ uint.Z r₁.p.term :=
  hx.toLdCtx.boot1 hle

end rdctx2

/-- The binding's facts at `liftC S1` but the commits are `S1`'s. -/
theorem liftC_msgs (S : State) : (liftC S).msgs = S.msgs := rfl

/-- `InMemory` does not read the commits: it is the same at `liftC S`. -/
theorem inMemory_liftC (S : State) (n : Nat) (ev : Event) :
    (liftC S).inMemory n ev = S.inMemory n ev := rfl

end ldctx

end AntSim
end EtcdGrove
end Perennial
