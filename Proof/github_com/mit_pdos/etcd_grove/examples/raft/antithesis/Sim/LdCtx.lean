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

/-- **Election safety in the binding**: a leader `k` at its term, and a leader record of `n` at that
term, are the same node (`GlobalOk`'s leaders are raft's, `RaftLaws`' election safety). -/
theorem lead_unique {R : RunCfg} {dec : CCDec} {S : State} {V : Fin R.N → NodeView} {net : List Msg}
    {xnet : List XMsg} {G : RaftFacts} {n k : Fin R.N}
    (hs : AntSim R dec S V net xnet) (hgo : GlobalOk R S net G) (hl : RaftLaws G)
    (hdk : ∀ k : Fin R.N, (V k).dur = durOf (V k).r)
    (hk : S.role[k.val]! = leader)
    (hn : S.leaders.contains { server := nameOf (nodeId n), term := S.currentTerm[k.val]! } = true) :
    k = n := by
  have hv := hs.2.2.2.2 k
  have hvk : (V k).ps.role = .leader := by
    have h := hv.mem.1
    rw [hk] at h
    exact (roleOf_leader_iff _).mp h.symm
  have hkm := List.contains_iff_mem.mp (hv.leader hvk).1
  have hnm := List.contains_iff_mem.mp hn
  have hct : S.currentTerm[k.val]! = uint.Z (V k).ps.term := by rw [hv.disk.1, hdk k]; rfl
  have h := hgo.leader_server hl hnm hkm hct
  exact name_inj h.symm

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

/-- **`RdCtx` from `antSim_ready`'s premises** below `mskB1`: `GC` to `S1`, the relation and
`GlobalOk` there, no `mem` queued, and the context. -/
theorem rdCtx_of {msk : SimMask} (hmsk : msk ≤ mskB1) {R : RunCfg} {dec : CCDec} {S : State}
    {V : Fin R.N → NodeView} {net : List Msg} {xnet : List XMsg} {evs : List Event} {G : RaftFacts}
    {n : Fin R.N} {r₁ : RState} {rd : ReadyD} {Adm : List EntryM → CCState → Prop}
    (hin : InMask msk R net xnet) (hpre : SimPre R dec S V net xnet evs G)
    (hr : ReachIn msk R dec Adm net xnet n (V n) r₁) (hro : ReadyOutP R n (V n) r₁ rd)
    (hrep : Reported (V n) rd) (htold : Told (V n)) (hrf : ReadyFacts G (nodeId n) r₁)
    (htb : TermRoom (V n)) :
    ∃ S1, Prefix R.cfg evs S ∧ gcLoop (gcFuel S) S = .ok (S1, none) ∧ AntSim R dec S1 V net xnet ∧
      GlobalOk R S1 net G ∧ RaftLaws G ∧ (∀ k : Fin R.N, S1.queue[k.val]! = []) ∧
      RdCtx R dec V net xnet G n r₁ rd S1 := by
  obtain ⟨hp, hs, hl, hgo⟩ := hpre
  obtain ⟨hmd, hbt, hpar, hspl, -, hty⟩ := hin.b1 hmsk
  have ha := afterOk_of hmsk hin hs hr hro
  have hfp : r₁.fp = [] := ha.hfp
  obtain ⟨S1, hgc, hs1, hgo1⟩ := antSim_gc R dec S V net xnet G hs hl hgo
  have hv := hs1.2.2.2.2 n
  have hnet := hs1.2.2.1
  have hsh := hs1.1
  have hsy := hv.sync (by rw [hmd]) hbt hspl hpar
  have hsn0 := hv.facts.snap0 (by rw [hmd])
  have hfp0 : (V n).r.fp = [] := hsn0.2.1
  have hdur : (V n).dur = durOf (V n).r := hsy.2.1
  have hdk : ∀ k : Fin R.N, (V k).dur = durOf (V k).r := fun k =>
    ((hs1.2.2.2.2 k).sync (by rw [hmd]) hbt hspl hpar).2.1
  have hqa : ∀ k : Fin R.N, S1.queue[k.val]! = [] := fun k => by
    rw [(hs1.2.2.2.2 k).queue, ((hs1.2.2.2.2 k).sync (by rw [hmd]) hbt hspl hpar).1]; rfl
  have hL : liftC S1 = S1 := liftC_self fun i hi => by
    rw [hsh.2.2.2.2.2.1] at hi
    exact hqa ⟨i, hi⟩
  have hdl : (V n).dur.log = (V n).ps.log := by
    rw [hdur]; show (V n).r.fp ++ (V n).r.p.log = _; rw [hfp0]; rfl
  have hfl : r₁.full = r₁.p.log := by unfold RState.full; rw [hfp]; rfl
  have hro' := hro
  obtain ⟨hR, hpre', -, -, -, -, -, -, -, -, -, -, -, -, hsnapC, -, -⟩ := hro'
  have hpf : rd.pre = true → rd.role = .follower := fun h => (hpre' h).1
  have hsnr : rd.snap = none := (hsnapC (by rw [hmd])).2.1
  have hcf : (V n).r.cfg.cfg = CfgM.simple R.voters0 ∅ := (hv.facts.conf0 (by rw [hmd])).1
  have hrP := ReachIn.toP hmsk hin hnet hv hr
  rw [hcf] at hrP
  obtain ⟨e1, e2, e3, e4⟩ := hv.disk
  obtain ⟨m1, -, m3, -⟩ := hv.mem
  have hcv : (V n).conf = (V n).r.cfg := by
    rcases hv.confLag with h | ⟨h, -⟩
    · exact h.1
    · rw [hsn0.2.2] at h; cases h
  have d7 : (V n).ps.outbox = [] := hv.facts.outbox
  have d8 : (V n).ps.base = base0 := hsn0.1
  have hin' : ∀ m ∈ net, RdTy m.ty → InMsg m := fun m hm h4 => ⟨h4, hnet.2.2.1 m hm⟩
  have hqs : ∀ q ∈ (V n).qs, q.ty ≠ .preVoteResp → SelfMsg (nodeId n) (V n).ps.term q :=
    fun q hq hne => (hv.qs q hq).self hne
  have hqc : (V n).ps.role = .candidate → ∀ q ∈ (V n).qs, q.ty ≠ .preVoteResp → q.ty = .voteResp :=
    fun hc q hq hne => by
      rcases ((hv.qs q hq).notPre hne).2.2.2.2 with ⟨-, hl, -⟩ | ⟨h, -⟩
      · rw [hc] at hl; cases hl
      · exact h
  have hkd : ReadyKind (CfgM.simple R.voters0 ∅) (nodeId n) net xnet (V n) r₁.p rd := by
    by_cases hch : Changed (V n) r₁.p
    · exact ready_kind hrP hro hfl hdl hsnr hch d8 (nodeId_ne_zero n) hv.voteSelf hin' hqs hqc d7
    · exact kind_preFlag hro hfl hdl hch hrep hdur hsnr hv.facts.preRole
  refine ⟨S1, hp, hgc, hs1, hgo1, hl, hqa, {
    hl := hl, hgo1 := hgo1, hsh := hsh, hb := bindingOkM_of_B1 hqa hs1.2.1
    hnet := by rw [hL]; exact hnet
    hv := hv, hdn := hdur
    hlu := fun k hk hn => lead_unique hs1 hgo1 hl hdk hk hn
    hc := hsh.1
    hn3 := by rw [hsh.2.2.2.2.2.2.1]; exact n.isLt
    hct3 := by rw [hsh.2.1]; exact n.isLt
    hlg3 := by rw [hsh.2.2.2.2.1]; exact n.isLt
    d1 := by rw [e1, hdur]; rfl
    d2 := by rw [e2, hdur]; rfl
    d3 := by rw [e3, hdl]
    d4 := by rw [e4, hdur]; rfl
    d5 := m1
    d7 := d7, d8 := d8
    d9 := hdl ▸ hv.facts.logIdx
    hconf := by rw [m3, hcv]
    hcf := hcf
    hcc := by rw [hmd]
    hsnf := by rw [hmd]
    hq0 := hqa n
    hpre := fun h => hR.symm.trans (hpf h)
    hsn := hsnr, hfl := hfl, hrf := hrf, hr := hrP, hro := hro
    htold := htold, htb := htb, hin := hin', hqs := hqs, hqc := hqc
    hso := selfOut_reach hrP d7 hv.leadOk.1 hin' (fun m hm => (hnet.2.2.1 m hm).2.1) hqs
    hvs := hv.voteSelf
    hvs1 := voteSelf_kind hkd hv.voteSelf
    hk := hkd
    ha := ha
    hlk := fun k hk => by
      have hvk' := hs1.2.2.2.2 k
      have hvk : (V k).ps.role = .leader := (roleOf_leader_iff _).mp (by rw [← hvk'.mem.1]; exact hk)
      have hct : S1.currentTerm[k.val]! = uint.Z (V k).ps.term := by rw [hvk'.disk.1, hdk k]; rfl
      rw [hct]; exact (hvk'.leader hvk).1
    hlc := fun m hm hty i hi hro hct =>
      ⟨_, memCommit_nil (hqa i), hnet.2.2.2.1 m hm hty i hi hro hct⟩
    hxn := hs1.2.2.2.1 }⟩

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
