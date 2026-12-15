-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/InvNodeChan.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Lean-first (no Rocq counterpart).

# `node.go`: the concurrent `Node` over a `RawNode` (2026-10-10)

`node.run` is one goroutine that owns the `RawNode`; clients talk to it over channels:
`propc` (a proposal and, for `Propose`, a buffered result channel), `recvc` (a message from
the network), `tickc` (buffered, a tick dropped when full), `readyc` (the next `Ready`),
`advancec` (the application's "done with that `Ready`"), `confc`/`confstatec` (a conf change
to apply and the resulting `ConfState`, `confcP`/`confstateP`: since 2026-10-13 in the static
mode a change that keeps the voters; since 2026-10-15, stage N, in the dynamic mode any change
the driver applies in order), and `done`, `stop`, `status` (shutdown and status: out of scope,
never used).

Since 2026-10-15 (stage N) `node.go` is verified in either mode of the `RawNode`
(`NodeNames.mode`). In the dynamic mode `run` and the driver also share the committed log handed
out (`dlm`, a `mono_list`: `run`'s authority, the driver's `dlvLb`), the configuration as of the
last applied conf change (`cap`, halves: `run`'s in `runCfg`, the driver's in `nodeCfg`) with its
index as a monotone nat (`cam`), and an answer slot (`ccq`); see `confcP`, `confstateP`,
`advanceP` and `runCfg`.

## The ghost state

- **The term budget** (`BudgetNames`, one per cluster): `RawNode.Tick` needs `term + 1 <
  2^64`, and `RawNode.Step` moves a node's term to at most a message's. The invariant
  `isBudget` holds a monotone bound `M` (`monoNatAuthOwn`) backed by time receipts (D19b,
  2026-10-18: `k` receipts with `M ≤ k + 1`, under `receiptBound GF ≤ 2 ^ 64 - 2`; until then
  the number `c` of tick credits handed out, `● c`, with `M + c < 2^64 - 1`). A tick credit
  (`tickCred bud 1`, a time receipt since D19b) is what `Node.Tick` spends (`budget_spend`): it
  raises `M` by
  at most one past a term. Every node's term ceiling (`RNState.tc`, 2026-10-17; until then its
  term) is at most `M` (`termLB`, a lower bound on `M`, persistent), and so is every message's
  term a `Ready` hands out (`readyData`): a receiver raises its ceiling to the message's term
  (`ownRawNode_raise_tc`) and its `Step` keeps its term under it; a tick raises the ceiling by
  one with its credit (a pre-campaign's requests are of the next term). The application creates the budget once
  (`budget_alloc`); since D19b a tick's caller takes the credit, a receipt, from a Go step of
  its own (until then `budget_alloc` handed out as many credits as it would ever tick).
- **The `Ready`/`Advance` hand-shake** between `run` and the single *driver* (the
  application's loop over `Node.Ready()`): `dlv` (halves: `run`'s and the driver's) is the
  committed log handed out so far, `rof` (halves: `run` keeps one) records the last
  `Ready`'s `(delivered, committed entries, entries)`. A `Ready` carries `run`'s `dlv` half
  and the other `rof` half (`readyP`): the driver, holding both `dlv` halves, learns that
  the `Ready`'s committed entries come right after what it applied, and moves `dlv` on
  (`node_ready_receive`). `Advance` carries a `dlv` half back with the `rof` half and the
  receipt of the storage append (`advanceP`): `run` recognizes its own record (`rof`) and so
  the receipt is for the entries it handed out. (D22 S-d4, 2026-10-21) With a snapshot (at a node
  that takes them, `NodeNames.snapIn`) the record names the loan (`SnapLoan`), the `Ready` hands
  out half the snapshot, the committed log up to it (`dlvAfter`), the storage itself and the
  snapshot's certificate (`readySnapData`), and the receipt is the storage at the snapshot
  (`advReceipt`, `snapReceipt`).
- **The channels**: Perennial's `Handshake` idiom for the unbuffered ones (the payload `P`
  from the sender, nothing back), with `P := False` for the channels nobody sends on; the
  tick channel's own invariant (`tickInv`: one credit per buffered tick); a proposal's
  result channel is a `Handoff` (`Proof/go_etcd_io/etcd/cache/v3/Handoff.lean`).

`isNodeChan γ id n` (persistent) is the node struct (read-only), the raft struct's two shared
fields (`raftOwn`, `rawNodeOwn`: `Tick`'s warning reads them), the channels' invariants and
the budget. `nodeDriverChan γ n ds` is the driver's token.

**Raft v3.7 (2026-10-16, stage R5 of the retarget, `notes/decisions.md`, "The node layer over
pointer messages").** Ported from the old proof's file. What changed: the channels carry
pointers (`recvc`, `confc`, `confstatec` a `Loc`; `propc` a `msgWithResult` whose `m` is a
`*pb.Message`), so the payloads are over the pointed-to objects: `fwdP γ ml`/`netP γ id ml` an
owned message (`msgIn`) and its state's facts (`NetMsgOk` on the state, `InvRawnode.lean`),
`propP γ pm` the message `Propose` builds (`propMsgM`, one entry `propEntryM d` holding the
data's bytes, D6), `confcP γ v` a read-only `*pb.ConfChangeV2` (`ownConfChangeV2 v □ ccm`, the changes
`ccm.changes`), `confstateP γ cs` the fresh `*pb.ConfState` `applyConfChange` returns (`csPts cs
1 c true`), with `confstateOk`/`confstateS` pure over its record; `readyData` hands out the
messages (D8, at `readyDq`), the hard state (`hsOpt`), the entries `entsRO`, the read states
`readStatesPts`. D6 retired the proposed slices: `propDataInv`, `propDataN`,
`propData_register`, `propData_heap`, `propDataInv_alloc`, `node_read_register` are gone (a
read context, an entry's data, is its bytes); `node_readState_data`/`node_entData_heap` read
them off the records. The countability instances of the old Goose message types are gone (no
channel carries one).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApiCtx
public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApiVocab
public import RaftNoAx.Proof.go_etcd_io.raft.v3.CCApply
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvConfchange
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvStorage
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvStatus
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeReady
public import RaftNoAx.Proof.go_etcd_io.raft.v3.NetMsgOk
-- (2026-11-12, trace-check implementation step 1) the token escrow, gated (`NodeNames.esc`)
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRtk
-- (2026-10-16, stage R5) `netStepTypes`, `NetMsgOk`, `DynCCPreOp`, `propEntryM` are
-- `InvRawnode.lean`'s (until then `RawNode__Step`'s, `RawNode__Propose`'s,
-- `RawNode__ApplyConfChange`'s)
public import Perennial.Golang.Theory.Chan.Idioms.Handshake
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Std.Qextra
public import Proof.go_etcd_io.etcd.cache.v3.Handoff
public import Perennial.Ghost.MonoNat
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Facts
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApplyConf
public import Perennial.Ghost.MonoList

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI OFE ORA Iris.ProofMode go_etcd_io.raft.v3

/-! ## Countability of the channels' element types -/

section countable
variable [GooseExts]

-- (2026-10-16, stage R5) the instances for `raftpb.HardState`, `ConfState`,
-- `SnapshotMetadata`, `Snapshot`, `Message`, `ConfChangeV2` are gone: the channels carry
-- pointers to them.

instance msgWithResult_countable : Pos.Countable msgWithResult :=
  countableOfLeftInverse (fun m : msgWithResult => (m.m', m.result'))
    (fun p => ⟨p.1, p.2⟩) (fun _ => rfl)

-- (2026-10-28) `ready_countable` moved to `ApiVocab.lean` (the node API's `isReadyChan_recvAu`
-- states the `Ready` channel)

/-- (2026-10-15, stage N) a configuration, for the run loop's configuration shared with the
driver (`NodeNames.cap`). -/
instance cfgM_countable : Pos.Countable CfgM :=
  countableOfLeftInverse
    (fun c : CfgM => (c.incoming, c.outgoing, c.learners, c.learnersNext, c.autoLeave))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩) (fun _ => rfl)

instance ccState_countable : Pos.Countable CCState :=
  countableOfLeftInverse (fun c : CCState => (c.cfg, c.prs)) (fun p => ⟨p.1, p.2⟩)
    (fun _ => rfl)

/-- (2026-10-28, the conf-change decision switch) A decision map, by its bindings. -/
instance decMap_countable : Pos.Countable DecMap :=
  .ofInjective (fun m => Pos.Countable.encode m.toList) (fun m1 m2 h => by
    have h := Pos.encode_inj h
    apply GMap.ext; intro k
    cases h1 : m1.lookup k with
    | none =>
      cases h2 : m2.lookup k with
      | none => rfl
      | some v =>
        have h3 := (GMap.mem_toList m2 k v).2 h2
        rw [← h] at h3
        have h4 := (GMap.mem_toList m1 k v).1 h3
        exact absurd (h1.symm.trans h4) (by simp)
    | some v =>
      have h3 := (GMap.mem_toList m1 k v).2 h1
      rw [h] at h3
      exact ((GMap.mem_toList m2 k v).1 h3).symm)

/-- (D22 S-d4, 2026-10-21) A snapshot `Ready`'s loan, in `run`'s record of its last `Ready`
(`NodeNames.rof`). -/
instance snapLoan_countable : Pos.Countable SnapLoan :=
  .ofInjective (fun l => Pos.Countable.encode
      (((((((((((l.ptr, l.snap.Data'), l.snap.Metadata'.ConfState'.Voters'),
        l.snap.Metadata'.ConfState'.Learners'), l.snap.Metadata'.ConfState'.VotersOutgoing'),
        l.snap.Metadata'.ConfState'.LearnersNext'), l.snap.Metadata'.ConfState'.AutoLeave'),
        l.snap.Metadata'.Index'), l.snap.Metadata'.Term'), l.fl), l.dlv), l.decs))
    (fun ⟨_, ⟨_, ⟨⟨_, _, _, _, _⟩, _, _⟩⟩, _, _, _⟩ ⟨_, ⟨_, ⟨⟨_, _, _, _, _⟩, _, _⟩⟩, _, _, _⟩ h => by
      have h := Pos.encode_inj h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      rfl)

end countable

/-! ## The term budget -/

/-- Ghost names of a cluster's term budget (D19b, 2026-10-18: until then also the tick credits'
`Auth Nat`, `creds`; the credits are time receipts now). -/
structure BudgetNames where
  /-- the bound `M` on every term (a monotone nat) -/
  bound : GName

def budgetN : Namespace := nroot.@"raft_budget"


section budget
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- See the file header. The bound `M` is backed by time receipts (D19b, 2026-10-18): `k`
receipts with `M ≤ k + 1` (the `+ 1` the bootstrap term), and the receipts' bound is at most
`2 ^ 64 - 2`, so `M < 2 ^ 64 - 1`. Until D19b: `M + c < 2 ^ 64 - 1` with `c` the tick credits
handed out (an `Auth Nat`), minted by the application up front. -/
def budgetInv (bud : BudgetNames) : IProp GF :=
  iprop(∃ (M k : Nat), monoNatAuthOwn bud.bound 1 M ∗ ⧗ k ∗
    ⌜M ≤ k + 1 ∧ receiptBound GF ≤ 2 ^ 64 - 2⌝)

/-- `n` tick credits: `Node.Tick` spends one. Since D19b (2026-10-18) `n` time receipts (`bud`
unused): a tick's caller takes one from a Go step of its own. -/
def tickCred (_bud : BudgetNames) (n : Nat) : IProp GF := ⧗ n

/-- The budget's bound is at least `t` (persistent): every node's term, every message's. -/
def termLB (bud : BudgetNames) (t : w64) : IProp GF :=
  monoNatLbOwn bud.bound (uint.nat t)

instance termLB_persistent (bud : BudgetNames) (t : w64) :
    Persistent (termLB (GF := GF) bud t) := by
  unfold termLB; infer_instance

instance budgetInv_timeless (bud : BudgetNames) : Timeless (budgetInv (GF := GF) bud) := by
  unfold budgetInv; infer_instance

theorem tickCred_split (bud : BudgetNames) (a b : Nat) :
    tickCred (GF := GF) bud (a + b) ⊣⊢ tickCred bud a ∗ tickCred bud b := by
  unfold tickCred
  exact receipt_add a b

theorem tickCred_zero (bud : BudgetNames) : ⊢ |==> tickCred (GF := GF) bud 0 := by
  unfold tickCred
  exact receipt_zero

theorem termLB_le (bud : BudgetNames) (t t' : w64) (h : uint.Z t' ≤ uint.Z t) :
    ⊢ termLB (GF := GF) bud t -∗ termLB bud t' := by
  unfold termLB
  iapply monoNatLbOwn_le
  have := uint_nat_eq t
  have := uint_nat_eq t'
  omega

/-- The budget at bound `m ≤ 1`, created once per cluster (D19b: under the receipts' bound;
until then with `N` credits). -/
theorem budget_alloc_at (m : Nat) (hm : m ≤ 1) (Hb : receiptBound GF ≤ 2 ^ 64 - 2)
    (E : CoPset) :
    ⊢ |={E}=> ∃ bud : BudgetNames, inv budgetN (budgetInv (GF := GF) bud) ∗
      monoNatLbOwn bud.bound m := by
  imod mono_nat_own_alloc (GF := GF) m with ⟨%γM, HM, #HMlb⟩
  imod receipt_zero (GF := GF) with H0
  imod inv_alloc budgetN E (budgetInv (GF := GF) ⟨γM⟩) $$ [HM H0] with #Hinv
  · inext
    unfold budgetInv
    iexists m, 0
    iframe HM H0
    ipureintro; omega
  imodintro
  iexists ⟨γM⟩
  iframe Hinv HMlb

/-- The budget, created once per cluster. -/
theorem budget_alloc (Hb : receiptBound GF ≤ 2 ^ 64 - 2) (E : CoPset) :
    ⊢ |={E}=> ∃ bud : BudgetNames, inv budgetN (budgetInv (GF := GF) bud) ∗
      termLB bud (W64 0) := by
  imod budget_alloc_at 0 (by omega) Hb E with ⟨%bud, #Hinv, #Hlb⟩
  imodintro
  iexists bud
  iframe Hinv
  unfold termLB
  iExactEq Hlb
  rfl

/-- The budget of a new cluster (2026-10-16, stage R8b, `StartNode`): its bound at the bootstrap
term `1` from the start (`RawNode.Bootstrap`'s `becomeFollower(1, None)`), so that `run` starts
with `termLB bud 1`. -/
theorem budget_alloc_boot (Hb : receiptBound GF ≤ 2 ^ 64 - 2) (E : CoPset) :
    ⊢ |={E}=> ∃ bud : BudgetNames, inv budgetN (budgetInv (GF := GF) bud) ∗
      termLB bud (W64 1) := by
  imod budget_alloc_at 1 (by omega) Hb E with ⟨%bud, #Hinv, #Hlb⟩
  imodintro
  iexists bud
  iframe Hinv
  unfold termLB
  iExactEq Hlb
  rfl

/-- Term `0` is within the budget (2026-10-13: a local read-index request's). -/
theorem termLB_zero (bud : BudgetNames) : ⊢ |==> termLB (GF := GF) bud (W64 0) := by
  unfold termLB
  exact monoNatLbOwn_0 bud.bound

/-- A term at most the budget's bound is not the last one. -/
theorem termLB_bound (bud : BudgetNames) (t : w64) (E : CoPset) (HE : ↑budgetN ⊆ E) :
    ⊢ inv budgetN (budgetInv (GF := GF) bud) -∗ termLB bud t ={E}=∗ ⌜uint.Z t < 2 ^ 64 - 1⌝ := by
  iintro #Hinv #Hlb
  iinv Hinv with >Hi Hclose
  unfold budgetInv
  icases Hi with ⟨%M, %k, HM, Hk, %Hb⟩
  unfold termLB
  ihave %Hle := monoNatLbOwn_valid bud.bound 1 M (uint.nat t) $$ HM Hlb
  imod receipt_snapshot k $$ Hk with ⟨Hk, #Hp⟩
  ihave %Hkl := preceipt_lt k $$ Hp
  imod Hclose $$ [HM Hk] with -
  · inext; iexists M, k; iframe HM Hk; ipureintro; exact Hb
  imodintro
  ipureintro
  have := uint_nat_eq t
  omega

/-- Spending a tick credit (a time receipt): the bound covers one term more (`Node.Tick`'s). -/
theorem budget_spend (bud : BudgetNames) (t : w64) (E : CoPset) (HE : ↑budgetN ⊆ E) :
    ⊢ inv budgetN (budgetInv (GF := GF) bud) -∗ tickCred bud 1 -∗ termLB bud t ={E}=∗
      ⌜uint.Z t + 1 < 2 ^ 64 - 1⌝ ∗ termLB bud (t + W64 1) := by
  iintro #Hinv Hcr #Hlb
  iinv Hinv with >Hi Hclose
  unfold budgetInv
  icases Hi with ⟨%M, %k, HM, Hk, %Hb⟩
  unfold termLB tickCred
  ihave %Hle := monoNatLbOwn_valid bud.bound 1 M (uint.nat t) $$ HM Hlb
  icases receipt_add_one_lt k $$ [Hcr Hk] with ⟨%Hlt, Hk⟩
  · iframe
  have := uint_nat_eq t
  have Hnw : uint.Z t + 1 < 2 ^ 64 - 1 := by omega
  imod mono_nat_own_update (max M (uint.nat (t + W64 1))) (Nat.le_max_left _ _) $$ HM
    with ⟨HM, #HMlb⟩
  imod Hclose $$ [HM Hk] with -
  · inext
    iexists max M (uint.nat (t + W64 1)), k + 1
    iframe HM Hk
    ipureintro
    have : uint.Z (t + W64 1) = uint.Z t + 1 := by word
    have := uint_nat_eq (t + W64 1)
    omega
  imodintro
  isplitr
  · ipureintro; exact Hnw
  iapply monoNatLbOwn_le $$ HMlb
  exact Nat.le_max_right _ _

/-- (2026-10-13) A step of a message of term `t2` at a node of term `t1`, with a tick credit
if `P` (a `MsgTimeoutNow`, which campaigns one term past both): neither term is the last
one, and the bound covers the larger, one more if `P`. -/
theorem budget_step (bud : BudgetNames) (t1 t2 : w64) (P : Prop) [Decidable P] (E : CoPset)
    (HE : ↑budgetN ⊆ E) :
    ⊢ inv budgetN (budgetInv (GF := GF) bud) -∗ termLB bud t1 -∗ termLB bud t2 -∗
      tickCred bud (if P then 1 else 0) ={E}=∗
      ⌜uint.Z t1 + 1 < 2 ^ 64 ∧ uint.Z t2 + 1 < 2 ^ 64⌝ ∗
      ∃ tb : w64, termLB bud tb ∗
        ⌜max (uint.Z t1) (uint.Z t2) + (if P then 1 else 0) ≤ uint.Z tb⌝ := by
  iintro #Hinv #Hl1 #Hl2 Hcr
  imod termLB_bound bud t1 E HE $$ Hinv Hl1 with %Hb1
  imod termLB_bound bud t2 E HE $$ Hinv Hl2 with %Hb2
  have Hmx : ∃ tm : w64, uint.Z tm = max (uint.Z t1) (uint.Z t2) ∧
      (tm = t1 ∨ tm = t2) := by
    rcases Int.le_total (uint.Z t1) (uint.Z t2) with h | h
    · exact ⟨t2, by rw [Int.max_eq_right h], .inr rfl⟩
    · exact ⟨t1, by rw [Int.max_eq_left h], .inl rfl⟩
  obtain ⟨tm, Htm, Htm'⟩ := Hmx
  ihave #Hlm : termLB bud tm $$ []
  · rcases Htm' with rfl | rfl
    · iexact Hl1
    · iexact Hl2
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    imod budget_spend bud tm E HE $$ Hinv Hcr Hlm with ⟨%Hb, #Hl⟩
    imodintro
    isplitr
    · ipureintro; omega
    iexists tm + W64 1
    iframe Hl
    ipureintro
    have : uint.Z (tm + W64 1) = uint.Z tm + 1 := by word
    omega
  · simp only [hP, ↓reduceIte]
    imodintro
    isplitr
    · ipureintro; omega
    iexists tm
    iframe Hlm
    ipureintro
    omega

end budget

/-! ## The node's ghost names and channel payloads -/

/-- Ghost names (and the storage) of one node. -/
structure NodeNames [GooseExts] where
  raft : RaftNames
  bud : BudgetNames
  /-- the node's `Storage` (`RNState.storage`), for the append right and its receipt -/
  stor : Storage
  /-- (U8 v2, 2026-10-29) raft's ghost names for its storage (`RNState.sn`): the floor's and the
  certified terms' -/
  sn : StorNames := {}
  propc : ChanNames
  recvc : ChanNames
  confc : ChanNames
  /-- (2026-10-13) `confstatec`: the `ConfState` `run` answers a conf change with -/
  confstatec : ChanNames
  readyc : ChanNames
  advancec : ChanNames
  tick : ChanNames
  done : ChanNames
  stop : ChanNames
  status : ChanNames
  /-- (2026-10-29, stage U9a) whether the node is stopped (`nodeLiveRaw`, `nodeStoppedRaw`): `false`
  while it runs, in halves, the client's (`nodeLiveRaw γ 1`, the API's `nodeRunning`) and `run`'s;
  `true`, discarded, once `run` received the client's half on `stop` -/
  live : GName
  /-- the committed log handed out so far: `run`'s half and the driver's -/
  dlv : GName
  /-- `run`'s record of its last `Ready` `(delivered, committed entries, entries)`; (D22l) and the
  hard state after it; (D22 S-d4) and its snapshot's loan, if any (`RNState.slent`) -/
  rof : GName
  /-- (2026-10-15, stage N) the `RawNode`'s mode (`RNState.mode`): static, or dynamic with its
  decoder and initial configuration -/
  mode : RNMode
  /-- (2026-10-15) the committed log handed out so far, as a `mono_list`: `run` holds the
  authority, the driver lower bounds (`dlvLb`), by which `run` checks a conf change's entry -/
  dlm : GName
  /-- (2026-10-15) the configuration index and configuration as of the last applied conf change
  (`(ca, cfg)`): halves, `run`'s and the driver's (`nodeCfg`) -/
  cap : GName
  /-- (2026-10-15) a conf change's expected answer `(k + 1, cs')`, by which the driver
  recognizes `run`'s answer on `confstatec`: the driver holds it whole between changes -/
  ccq : GName
  /-- (2026-10-15) the configuration index of `cap`, as a monotone nat: `run` holds the
  authority, the driver lower bounds, by which `run` checks A1 at `Advance` -/
  cam : GName
  /-- (D19i part 1) the driver's request on `advancec` when it arrives first: (2026-10-28, stage
  U4a; until then its length) the committed log it was handed, whole with the driver between `Advance`s, a half in the channel
  while its offer waits (`advInv`); (D22 S-d4) `none` after a snapshot `Ready`, which asks for
  no floor (`reqOf`) -/
  req : GName
  /-- (2026-10-22, D38a) the node's id (`isNodeChan`'s): the sender of the messages its `Ready`s hand
  out (`isRaftMsg`, whose `MsgApp`s are from it) -/
  id : w64
  /-- (2026-11-01, durability stage I-1/I-3, R8) the node's generation of its id's slot
  (`slotLive`), fixed at its start: `nodeLiveRaw`'s shares hold it, *enter* and the cut need it,
  the stop consumes it whole -/
  gen : Nat := 0
  /-- (2026-11-21, the crash invariant) the names of the arm of its id's crash invariant the node
  was started from (`nodeVacantA`): `nodeLiveRaw`'s and `run`'s shares of the generation are views
  of the arm's (`genView`) -/
  cx : CrashNames := default
  /-- (2026-11-01, durability stage I-3/I-8) the durable state and the role the driver last
  recorded (`NodeDriverState.durable`, `.role`): halves, the driver's and `run`'s, which travels
  with a `Ready` (`readyCut`) and comes back at `Advance` (`advanceP`), so that `run` cuts the next
  batch from the client's durable state -/
  dur : GName := 0
  /-- (2026-11-01, durability stage I-3, R7) the virtual maps of the batch last cut: halves,
  `run`'s and the driver's (`readyCut`), which comes back at `Advance` with the fragments *enter*
  minted (`advanceP`), for the batch's self-addressed messages -/
  bw : GName := 0
  /-- (2026-11-05, the lease-expiry plan's E2 revision 5) how the node was started, written
  once at the start, discarded (`nodeStartTag`): `true` by `StartNode`, `false` by `RestartNode` -/
  start : GName := 0
  /-- (2026-11-12, trace-check implementation step 1) the token escrow's names (`InvRtk.lean`): at a
  traced node, the `Ready`s' keys with their handed-out messages' tokens, which the driver claims at
  `Ready` and takes at `Advance` (the design's §3.2 items 2-4); unused untraced (every piece gated) -/
  esc : RtkNames := {}
  -- (raft-final phase 1, 2026-10-29, U9) `snapIn` (the application may deliver a `MsgSnap`, D22 S-d4)
  -- deleted: in every cluster.

def tickN : Namespace := nroot.@"raft_tick"

-- (2026-10-16, stage R5, D6) `propDataN`, the proposed slices' invariant's namespace, is gone.

section
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]
/-- I-R. If a snapshot was stepped, the destination has already entered in a boot cluster. -/
def snapStepped (γ : RaftNames) (id : w64) (stepped : Bool) : IProp GF :=
  iprop(□ (⌜γ.reBoot ≠ [] ∧ stepped = true⌝ -∗ enteredPositive γ id))

instance snapStepped_persistent (γ : RaftNames) (id : w64) (b : Bool) :
    Persistent (snapStepped (GF := GF) γ id b) := by
  unfold snapStepped
  infer_instance

theorem snapStepped_none (γ : RaftNames) (id : w64) : ⊢ snapStepped (GF := GF) γ id false := by
  unfold snapStepped
  iintro !> %h
  exact absurd h.2 (by decide)

theorem snapStepped_or (γ : RaftNames) (id : w64) (a b : Bool) :
    ⊢ snapStepped (GF := GF) γ id a -∗ snapStepped γ id b -∗ snapStepped γ id (a || b) := by
  unfold snapStepped
  iintro #Ha #Hb !> %h
  rcases Bool.or_eq_true_iff.mp h.2 with h1 | h2
  · iapply Ha $$ %(And.intro h.1 h1)
  iapply Hb $$ %(And.intro h.1 h2)

end

section node
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

-- (2026-10-16, stage R5) `propMsg esl` (the Goose value) is `propMsgM` (`InvRawnode.lean`),
-- the message's scalars; `propDataInv` (the proposed slices, D6) is gone.

/-- (2026-11-12, trace-check implementation step 1; the design's §3.2 item 6) `fwdP`'s gate: at a
traced node, a forwarded proposal's entries are normal (`True` untraced). -/
def fwdGate (ρ : RaftNames) (st : MsgSt) : IProp GF :=
  gateTr ρ.reTrace iprop(⌜∀ e ∈ st.ents, e.Type' = EntryNormal⌝)

instance fwdGate_persistent (ρ : RaftNames) (st : MsgSt) : Persistent (fwdGate (GF := GF) ρ st) := by
  unfold fwdGate; infer_instance

/-- (2026-11-12, trace-check implementation step 1; the design's §3.2 item 5) `netP`'s gate: at a
traced node, a network message is of a traced type with its token (`recvTokOf`, which the receive
line consumes), or `ReportUnreachable`'s `MsgUnreachable` (`True` untraced). (2026-11-12, step 4) A
traced type's message with its sender's `isRaftMsg` (the transport's facts, which `stepIn_intro` has:
the receiver's traced step reads its certified abstraction, its numbers and its shape off it,
`isRaftMsg_trRecv`; `netP`'s `isMessage` is not certified), and an append response's sender a voter
(`trFromOk`, the sender's token's). -/
def netGate (ρ : RaftNames) (st : MsgSt) : IProp GF :=
  match ρ.reTrace with
  | none => iprop(True)
  | some γd => iprop((⌜TrNetTy st.msg.Type'⌝ ∗ recvTokOf γd st.msg st.ents st.ctx ∗
        (∃ src, isRaftMsg ρ src st) ∗ trFromOk γd st) ∨
      ⌜st.msg.Type' = MsgUnreachable⌝)

theorem fwdGate_none (ρ : RaftNames) (st : MsgSt) (h : ρ.reTrace = none) : ⊢ fwdGate (GF := GF) ρ st :=
  gateTr_none _ _ h

theorem netGate_none (ρ : RaftNames) (st : MsgSt) (h : ρ.reTrace = none) : ⊢ netGate (GF := GF) ρ st := by
  unfold netGate; rw [h]; iintro; ipureintro; trivial

/-- `MsgUnreachable` passes `netP`'s gate (`ReportUnreachable`, never refused). -/
theorem netGate_unreach (ρ : RaftNames) (st : MsgSt) (h : st.msg.Type' = MsgUnreachable) :
    ⊢ netGate (GF := GF) ρ st := by
  unfold netGate
  cases ρ.reTrace with
  | none => iintro; ipureintro; trivial
  | some γd => iintro; iright; ipureintro; exact h

/-- A handed-out proposal's token passes `fwdP`'s gate. -/
theorem trTokR_fwd (ρ : RaftNames) (st : MsgSt) (h : st.msg.Type' = MsgProp) :
    trTokR (GF := GF) ρ st ⊢ fwdGate ρ st := by
  unfold trTokR fwdGate gateTr
  cases ρ.reTrace with
  | none => iintro _; itrivial
  | some γd =>
    iintro ⟨%Hs, -⟩
    ipureintro
    rcases Hs with Hn | ⟨_, He⟩
    · exfalso
      rcases Hn with h' | h' | h' | h' | h' | h' <;> rw [h'] at h <;>
        simp [MsgProp, MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp] at h
    · exact He

/-- Any other handed-out message's token passes `netP`'s gate, with its sender's `isRaftMsg`. -/
theorem trTokR_net (ρ : RaftNames) (src : w64) (st : MsgSt) (h : st.msg.Type' ≠ MsgProp) :
    isRaftMsg (GF := GF) ρ src st ⊢ trTokR ρ st -∗ netGate ρ st := by
  unfold trTokR netGate
  cases ρ.reTrace with
  | none => iintro _ _; itrivial
  | some γd =>
    iintro #Hr ⟨%Hs, Ht, #Hf⟩
    rcases Hs with Hn | ⟨Hp, _⟩
    · ileft; iframe Ht Hf; isplitr
      · ipureintro; exact Hn
      iexists src; iexact Hr
    · exact absurd Hp h

/-- A proposal forwarded by a peer (2026-10-10), as `Node.Step` takes it: its batch owned
(`appendEntry` stamps it; a transport delivers a copy), its context (until 2026-10-13 not
the leader-transfer marker), and what it carries as a protocol message (each entry's data,
`entData`, so its update was deposited). (2026-10-16, stage R5: the message at `ml`, owned as
`raft.Step` takes a proposal, `msgIn ml 1`, its entries' slots owned.) (2026-10-22, D38a) With no
responses (`raft.Step`'s `Hnors`: the leader may forward it on). (out_size C3) At a content of
bounded size when the cluster bounds proposed data (`msgInC`). -/
def fwdP (γ : NodeNames) (ml : Loc) : IProp GF :=
  iprop(∃ st : MsgSt, msgInC γ.raft.maxData.isSome ml (DFrac.own 1) st ∗ ⌜st.msg.Type' = MsgProp ∧ st.resps = []⌝ ∗
    isMessage γ.raft (absMsg .propose st.msg st.ents) ∗
    -- (2026-10-19, D21 M6) its entries' tickets (`entTk`), which the leader consumes
    ([∗list] e ∈ st.ents, entTk γ.raft e) ∗
    -- (2026-11-12, trace-check implementation step 1: the design's §3.2 item 6) at a traced node,
    -- normal entries only
    fwdGate γ.raft st)

-- (2026-10-26, raft's signature, stage 1) `errProposalDropped` moved to `Proof.go_etcd_io.raft.v3.ApiCtx`.

-- (2026-10-26, raft's signature, stage 1) `errProposalDropped_persistent` moved to `Proof.go_etcd_io.raft.v3.ApiCtx`.

-- (2026-10-26, raft's signature, stage 1) `stepErr` moved to `Proof.go_etcd_io.raft.v3.ApiCtx`.

-- (2026-10-26, raft's signature, stage 1) `stepErr_persistent` moved to `Proof.go_etcd_io.raft.v3.ApiCtx`.

/-- A proposal on `propc`: the message `Propose` builds, with its one-entry batch owned,
the data read-only and its record (`entData`, 2026-10-10), and its result channel, of
which `run` is the producer (a `Handoff`: `run` sends the error, `stepErr`, and closes); or
(2026-10-10) a proposal forwarded by a peer (`Node.Step`), with no result channel.
(2026-10-16, stage R5: the message at `pm.m'`, owned (`msgIn`), holding `propMsgM` and the one
entry `propEntryM d`, D6: the data's bytes `d`. Stage R7c: the result channel's value is
`stepErr`; until then nothing was promised of it. out_size C3: at a content, `msgInC`.) -/
@[no_expose] def propP (γ : NodeNames) (pm : msgWithResult) : IProp GF :=
  iprop((∃ (d : List w8) (γr : HandoffNames),
    msgInC γ.raft.maxData.isSome pm.m' (DFrac.own 1) ⟨propMsgM, [propEntryM d], none, [], []⟩ ∗
    propData γ.raft (propEntryM d) ∗ entTk γ.raft (propEntryM d) ∗
    isHandoff γr pm.result' stepErr iprop(True) iprop(True) ∗
    handoffProducer γr false) ∨
    (⌜pm.result' = zero_val GoChan⌝ ∗ fwdP γ pm.m'))

/-- (2026-10-29, stage U7) `node.Campaign`'s message, `pb.Message{Type: MsgHup}`: no term, no
entries, no context. -/
def hupSt : MsgSt := ⟨{ (zero_val MessageM) with Type' := W32 0 }, [], none, [], []⟩

/-- (2026-10-29, stage U7) `node.Campaign`'s message on `recvc` (`netP`'s second disjunct): the
message, read-only, with one tick credit (a time receipt of `Campaign`'s own), which raises the
term ceiling past the campaign's term (`budget_spend`), as a tick's. Raft-internal: `MsgHup` is
no network message (`NetMsgOk`, `stepIn`). -/
def hupP (γ : NodeNames) (ml : Loc) : IProp GF :=
  iprop(msgIn ml DFrac.discard hupSt ∗ tickCred γ.bud 1)

/-- (2026-10-29, stage U7) A request on `status`: `Status()`'s fresh reply channel, on which
`run` answers with a `Status` whose memory is the caller's (`statusOwnRaw`). Until then `False`
(`run`'s receive refuted). -/
def statusChP (c : GoChan) : IProp GF :=
  iprop(∃ γc : ChanNames, isHandshake γc c (fun st : Status => statusOwnRaw (GF := GF) st)
    iprop(True))

/-- A message from the network on `recvc`, for node `id`: what `RawNode.Step` takes
(`NetMsgOk`, its entries read-only with their capacity, its context, its abstraction sent;
since 2026-10-13 a read-index request with its read credit; until 2026-10-14, stage R, only
with more than one voter) and a term within the budget. Also (2026-10-13) the local messages that go through
`recvc` too: a read-index request (`node.ReadIndex`), a transfer request
(`TransferLeadership`), `ForgetLeader` and the reports (`ReportUnreachable`,
`ReportSnapshot`). Since 2026-10-13 a `MsgTimeoutNow` too, with one tick credit
(`tickCred`): it makes the node campaign at once, one term past its own or the message's,
which the budget must cover as it covers a tick's campaign (`budget_spend`), so whoever
delivers it pays like a tick; and the context may be the leader-transfer marker (a
transfer campaign's vote request). (2026-10-16, stage R5: the message at `ml`, owned as
`raft.Step` takes it, `msgIn ml □ st`; the facts over its state `st`.) (2026-10-29, stage U7)
Or `Campaign`'s local `MsgHup` (`hupP`), outside `NetMsgOk`. (out_size C3) At a content, of bounded
size when the cluster bounds proposed data and the step moves the message's objects (`msgInC`,
`movesB`). -/
def netP (γ : NodeNames) (id : w64) (ml : Loc) : IProp GF :=
  iprop((∃ st : MsgSt, msgInC (γ.raft.maxData.isSome && movesB st.msg.Type') ml DFrac.discard st ∗
      ⌜NetMsgOk id st⌝ ∗
      -- (2026-10-17 to 2026-10-29, stage U4: also a pre-vote request only in a cluster started from
      -- a bootstrap log; a node at term `0` has an empty log and grants it, `ownStepGhost_term0`.)
      -- (raft-final, 2026-10-29, U7, U9: the design's §2.7) a stamped transfer request with its
      -- witness that the node leads its term (`isRaftMsg`'s, `RawNode.Step`'s `"#Hxfer"`); a
      -- transfer request and a snapshot in every cluster (until then `⌜(MsgTransferLeader →
      -- γ.raft.reNoXfer = false) ∧ (MsgSnap → γ.snapIn = true)⌝`)
      □ (⌜st.msg.Type' = MsgTransferLeader ∧ st.msg.Term' ≠ W64 0⌝ -∗
        isLeader γ.raft id st.msg.Term') ∗
      -- (D22 S-d4) but a snapshot's, whose abstraction is `absSnap` (`RawNode.Step`'s `#Hmsg`)
      □ (∀ ty, ⌜mtypeOf st.msg.Type' = some ty⌝ -∗ ⌜ty ≠ .snap⌝ -∗
        isMessage γ.raft (absMsg ty st.msg st.ents st.ctx)) ∗
      -- (2026-12-01, #66 T2 phase 4b) F3 of its abstraction (`isRaftMsg`'s last conjunct, `RawNode.Step`'s
      -- `"#Hf3"`)
      □ (∀ a, ⌜msgAbs st (some a)⌝ -∗ msgF3 γ.raft a) ∗
      replyEntered γ.raft st ∗ snapStepped γ.raft id (decide (st.msg.Type' = MsgSnap)) ∗
      -- (D22 S-d4) a snapshot's facts and certificate (`RawNode.Step`'s `"#Hsnap"`): the snapshot
      -- the message holds, its index below `2^61`, its abstraction certified (`isMessageC`, which a
      -- sender's `isRaftMsg` gives)
      □ (⌜st.msg.Type' = MsgSnap⌝ -∗
         ∃ (sv : SnapshotM) (scfg : CSLists),
           ⌜st.snap = some sv ∧ scfg = sv.Metadata'.ConfState'.lists ∧
             uint.Z sv.Metadata'.Index' < 2^61 ∧
             -- (auth-lease S4, 2026-11-16) outside the no-snapshot mode (`isRaftMsg`'s clause)
             γ.raft.reNoSnap = false⌝ ∗
           isMessageC γ.raft (absSnap st.msg sv scfg) ∗
           -- (D22 S-r, 2026-10-21) and its data certificate (the sender's `msgDat`)
           snapDataOk γ.raft sv.Metadata'.Index' sv.Data' ∗
           -- (2026-10-26, D22 J2, R-loc) and its receiver-local fact (`snapLocal`: for a server,
           -- its index saved in the member's snapshot directory, `snapSaved`)
           snapLocal γ.raft id sv.Metadata'.Index') ∗
      termLB γ.bud st.msg.Term' ∗
      rdCred γ.raft (if st.msg.Type' = MsgReadIndex then 1 else 0) ∗
      tickCred γ.bud (if st.msg.Type' = MsgTimeoutNow then 1 else 0) ∗
      -- (2026-11-12, trace-check implementation step 1: the design's §3.2 item 5) at a traced node,
      -- a traced type with its token, or `MsgUnreachable`
      netGate γ.raft st) ∨
    hupP γ ml)

/-- (2026-10-13) A local message on `recvc` with no entries, no context and no term (a
transfer request, `ForgetLeader`'s, a report): no credit (but empty ones), no protocol
fact. (2026-10-16, stage R5: over the message's state.) -/
theorem netP_local (γ : NodeNames) (id : w64) (ml : Loc) (st : MsgSt)
    (Hty : st.msg.Type' = MsgTransferLeader ∨ st.msg.Type' = MsgForgetLeader ∨
      st.msg.Type' = MsgUnreachable ∨ st.msg.Type' = MsgSnapStatus)
    (Ht : st.msg.Term' = W64 0) (He : st.ents = []) (Hc : st.ctx = []) (Hr : st.resps = [])
    (Hz : st.msg.Type' = MsgTransferLeader → st.msg.Index' = W64 0 ∧ st.msg.LogTerm' = W64 0 ∧
      st.msg.Commit' = W64 0 ∧ st.msg.Reject' = false)
    -- (2026-11-12, trace-check implementation step 1: the design's §3.5) at a traced node only
    -- `ReportUnreachable`'s (the others are refused there)
    (Hg : γ.raft.reTrace = none ∨ st.msg.Type' = MsgUnreachable) :
    -- (raft-final, 2026-10-29, U9: until then a transfer request only outside the cluster's
    -- no-transfer mode, `Hxt`)
    ⊢ msgInC (GF := GF) γ.raft.maxData.isSome ml DFrac.discard st -∗
      termLB γ.bud (W64 0) -∗ rdCred γ.raft 0 -∗ tickCred γ.bud 0 -∗
      netP γ id ml := by
  have Hun : UnstampedType st.msg.Type' := by
    rcases Hty with h | h | h | h <;> simp [UnstampedType, h]
  have Hnr : st.msg.Type' ≠ MsgReadIndex := by
    rcases Hty with h | h | h | h <;> rw [h] <;>
      simp [MsgReadIndex, MsgTransferLeader, MsgForgetLeader, MsgUnreachable, MsgSnapStatus]
  have Hnt : st.msg.Type' ≠ MsgTimeoutNow := by
    rcases Hty with h | h | h | h <;> rw [h] <;>
      simp [MsgTimeoutNow, MsgTransferLeader, MsgForgetLeader, MsgUnreachable, MsgSnapStatus]
  have Hmt : mtypeOf st.msg.Type' = none := by
    rcases Hty with h | h | h | h <;> rw [h] <;> rfl
  have Hok : NetMsgOk id st := by
    refine ⟨?_, fun h => absurd Hun h, fun _ _ => Ht, fun _ => .inl Ht, fun h => ?_, fun h => ?_,
      fun h => ⟨He, Hc, Hz h⟩, fun h => ?_, Hr⟩
    · rcases Hty with h | h | h | h <;> rw [h] <;> simp [netStepTypes]
    · exfalso
      rcases Hty with h' | h' | h' | h' <;> rw [h'] at h <;>
        simp [MsgApp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndexResp, MsgTransferLeader,
          MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgSnap] at h
    · exfalso
      rcases Hty with h' | h' | h' | h' <;> rw [h'] at h <;>
        simp [MsgAppResp, MsgTransferLeader, MsgForgetLeader, MsgUnreachable, MsgSnapStatus] at h
    · exfalso
      rcases Hty with h' | h' | h' | h' <;> rw [h'] at h <;>
        simp [MsgPreVote, MsgTransferLeader, MsgForgetLeader, MsgUnreachable, MsgSnapStatus] at h
  have Hns : st.msg.Type' ≠ MsgSnap := by
    rcases Hty with h' | h' | h' | h' <;> rw [h'] <;>
      simp [MsgSnap, MsgTransferLeader, MsgForgetLeader, MsgUnreachable, MsgSnapStatus]
  iintro Hm #Hlb Hcr Htc
  ihave Hm := msgInC_flag γ.raft.maxData.isSome (γ.raft.maxData.isSome && movesB st.msg.Type')
    (fun h => by simp only [Bool.and_eq_true] at h; exact h.1) ml DFrac.discard st $$ Hm
  unfold netP
  ileft
  iexists st
  iframe Hm
  isplitr
  · ipureintro; exact Hok
  rw [Ht, ite_eq_right Hnr, ite_eq_right Hnt]
  isplitr
  · imodintro
    iintro %h
    exact absurd rfl h.2
  isplitr
  · imodintro
    iintro %ty %Hty'
    rw [Hmt] at Hty'
    cases Hty'
  isplitr
  · iapply msgF3s_of_ne γ.raft st (fun h => by rw [h] at Hmt; cases Hmt) Hns
  isplitr
  · unfold replyEntered
    iintro !> %h
    rcases h.2 with h | h <;> rw [h] at Hmt <;> cases Hmt
  isplitr
  · rw [decide_eq_false Hns]; iapply snapStepped_none
  isplitr
  · imodintro
    iintro %h
    exact absurd h Hns
  iframe Hlb Hcr Htc
  rcases Hg with Hg | Hg
  · iapply netGate_none γ.raft st Hg
  · iapply netGate_unreach γ.raft st Hg

/-- (2026-10-29, stage U7) `Campaign`'s `MsgHup` on `recvc`, with its tick credit. -/
theorem netP_hup (γ : NodeNames) (id : w64) (ml : Loc) :
    ⊢ msgIn (GF := GF) ml DFrac.discard hupSt -∗ tickCred γ.bud 1 -∗ netP γ id ml := by
  iintro Hm Htc
  unfold netP
  iright
  unfold hupP
  iframe Hm Htc

/-- (2026-10-29, stage U7) `recvc`'s message opened for reading: a network message's type is in
`netStepTypes`, or it is `Campaign`'s `MsgHup`. -/
theorem netP_split (γ : NodeNames) (id : w64) (ml : Loc) :
    netP (GF := GF) γ id ml ⊢ ∃ st : MsgSt, msgPtsC ml dqh DFrac.discard false st ∗
      ⌜st.msg.Type' ∈ netStepTypes ∨ st = hupSt⌝ ∗
      (msgPtsC ml dqh DFrac.discard false st -∗ netP γ id ml) := by
  iintro Hnet
  unfold netP
  icases Hnet with (⟨%st, Hm, %Hok, #Hxf, #Hab, #Hf3, #Hreply, #Hstepped, #Hsn, #Hlb, Hcr, Htc⟩ | Hhup)
  · icases msgInC_halfD _ ml st $$ Hm with ⟨Hm, Hmb⟩
    iexists st
    iframe Hm
    isplitr
    · ipureintro; exact .inl Hok.1
    iintro Hm
    ihave Hm := Hmb $$ Hm
    ileft
    iexists st
    iframe Hm Hxf Hab Hf3 Hreply Hstepped Hsn Hlb Hcr Htc
    ipureintro; exact Hok
  · unfold hupP
    icases Hhup with ⟨Hm, Htc⟩
    ihave Hm := msgIn_msgInC ml DFrac.discard hupSt $$ Hm
    icases msgInC_halfD false ml hupSt $$ Hm with ⟨Hm, Hmb⟩
    iexists hupSt
    iframe Hm
    isplitr
    · ipureintro; exact .inr rfl
    iintro Hm
    ihave Hm := Hmb $$ Hm
    ihave Hm := msgInC_msgIn false ml DFrac.discard hupSt $$ Hm
    iright
    iframe Hm Htc

/-- What `Node.Step` takes (2026-10-10): a message from the network for the receive
channel (`netP`), or a proposal forwarded by a peer (`fwdP`). -/
def stepP (γ : NodeNames) (id : w64) (ml : Loc) : IProp GF :=
  iprop(netP γ id ml ∨ fwdP γ ml)

/-- What a `Ready` gives the driver, after the committed log `d` handed out before it: the
committed entries `ce` to apply next (`isCommitted` of `d ++ ce`), the entries `es` to
append with the right to (`appendRight`), the messages to send (each legitimately sent,
of a term within the budget, and (2026-10-13) with its read credit, one for a
`MsgReadIndex`, for the receiver's `Step`), no snapshot, and (2026-10-13) the read states, read-only,
each `readStateRaw`: its context the bytes of a read created knowing a committed log of length
at most its index (`readOk`; until 2026-10-16 a proposed slice, `isPropData`). (2026-10-16, stage R5: D8,
the messages handed out, `ms : List QMsg` -- the pointers `rd.Messages` holds and their
states -- each owned at `readyDq` (a response at half: `acceptReady` reads the other half);
the entries `entsRO`; the read states `readStatesPts`, their contexts bytes (D6); the hard
state `hsOpt` (`nil`, or `hardState()`'s fresh one the application may persist); the snapshot
`nil`.) (2026-10-16, stage R7a, D10: the soft state `softStateRO`, `nil` or its `Lead`/`RaftState`
read-only, which the server reads.) -/
def readyData (γ : NodeNames) (rd : Ready) (d ce es : List EntryM)
    (ms : List QMsg) (p p' : HardStateM) : IProp GF :=
  iprop(entsRO rd.CommittedEntries' ce ∗ isCommitted γ.raft (d ++ ce) ∗
    entsROz γ.raft.maxData.isSome rd.Entries' es ∗ readyOut γ.stor γ.sn es none ∗
    -- (U8 v2) the committed entries below the batch, frozen
    ceFrozen γ.stor d.length ce es ∗
    rd.Messages' ↦* ms.map QMsg.loc ∗
    -- (2026-11-01, durability stage I-3) each message's `isRaftMsg` behind the batch's fragments
    -- (`readyCut`)
    -- (out_size C3, 2026-11-12; until then `msgOwn` with their `snapUf`s) at a content (`msgOwnZ`)
    ([∗list] q ∈ ms, msgOwnZ γ.raft.maxData.isSome q.loc (readyDq q.st) q.st ∗
      termLB γ.bud q.st.msg.Term') ∗
    ([∗list] q ∈ ms, rdCred γ.raft (if q.st.msg.Type' = MsgReadIndex then 1 else 0)) ∗
    -- (2026-10-19, D21 M6) each forwarded proposal's tickets (`stTks`)
    ([∗list] q ∈ ms, stTks γ.raft q.st) ∗
    (∃ sts : List ReadStateM, readStatesPts rd.ReadStates' sts ∗
      [∗list] st ∈ sts, readStateRaw γ.raft st) ∗
    -- (D22 S-b) with its witness: a non-`nil` one is the node's hard state at the `Ready`, its
    -- term and commit index (`commitWit`), the commit index bounding the committed log handed out;
    -- (D22l) the witness of `prevHardSt` after the `Ready`, `p'` (`phsNext p h`, `p` the last
    -- non-empty one handed out, `RNState.phs`): a `nil` or empty one leaves it `p`
    (∃ h : HardStateM, hsOptC rd.HardState' h ∗ ⌜p' = phsNext p h⌝) ∗
    hsWit γ.raft p' (d ++ ce).length ∗
    -- (2026-10-16, stage R7a, D10) the soft state: `nil`, or `Lead`/`RaftState` read-only
    softStateRO rd.SoftState' ∗
    ⌜rd.Snapshot' = null⌝ ∗
    -- (2026-10-18, D19b stage 5) the indices handed out are within the log (`readyIdx`)
    readyIdx γ.raft d ce es ∗
    -- (raft-final phase 2, 2026-10-30) the batch's indices are consecutive, and the committed
    -- entries at or past its first index are its entries there (both the log's: `readyRest`'s
    -- `readyRest_indices`, `readyRest_ceInBatch`)
    ⌜∀ e0, es.head? = some e0 →
      (∀ j e, es[j]? = some e → uint.nat e.Index' = uint.nat e0.Index' + j) ∧
      (∀ j e, ce[j]? = some e → uint.nat e0.Index' ≤ d.length + 1 + j →
        es[d.length + 1 + j - uint.nat e0.Index']? = some e)⌝)

-- (U8 v2) `dlvAfter` (the committed log handed out after a `Ready`) moved to `InvRawnodeReady.lean`.

/-- (D22 S-d4) What `run` has handed the driver of the committed log: `RNState.delivered`, or while
a snapshot `Ready` is lent (`RNState.slent`) the committed log up to its snapshot, which `Advance`
makes `delivered` (`advRS`). -/
def rsDlv (rs : RNState) : List EntryM :=
  match rs.slent with
  | none => rs.delivered
  | some l => l.dlv

theorem rsDlv_none {rs : RNState} (h : rs.slent = none) : rsDlv rs = rs.delivered := by
  unfold rsDlv; rw [h]

/-- (D22 S-d4, 2026-10-21) **What a `Ready` with a snapshot gives the driver** (the loan `l`):
`readyData`'s messages, read states, hard and soft state, committed log `d ++ ce` (with `ce = []`)
and the entries `es` to append, and in place of the right to append them (and of `rd.Snapshot`
`nil`) the snapshot -- at a node that takes snapshots (`snapIn`, so outside the no-snapshot mode
(2026-10-28, stage U3d: in either mode; until then the static one): what a client that never
delivers a `MsgSnap`, or is in the no-snapshot mode, refutes, `readyDataL_none`) -- half of it (`ownSnapS l.ptr ½`, every pointer field set, `rdSnapOut`;
the node's queued acknowledgement shares the pointer), the committed log up to it (`isCommitted
l.dlv`, `LoanOut`: `|l.dlv|` its index, extending `d`), the storage itself (`readyOut`: nothing
pending, at the loan's floor) and the snapshot's certificate in the storage's registry. The
application runs `ApplySnapshot` then `Append(es)` on the storage and gives it back with its half
of the snapshot at `Advance` (`advReceipt`, `snapReceipt`). -/
def readySnapData (γ : NodeNames) (rd : Ready) (d ce es : List EntryM)
    (ms : List QMsg) (p p' : HardStateM) (l : SnapLoan) : IProp GF :=
  iprop(entsRO rd.CommittedEntries' ce ∗ isCommitted γ.raft (d ++ ce) ∗
    entsROz γ.raft.maxData.isSome rd.Entries' es ∗
    rd.Messages' ↦* ms.map QMsg.loc ∗
    -- (out_size C3, 2026-11-12; until then `msgOwn` with their `snapUf`s) at a content (`msgOwnZ`)
    ([∗list] q ∈ ms, msgOwnZ γ.raft.maxData.isSome q.loc (readyDq q.st) q.st ∗
      termLB γ.bud q.st.msg.Term') ∗
    ([∗list] q ∈ ms, rdCred γ.raft (if q.st.msg.Type' = MsgReadIndex then 1 else 0)) ∗
    ([∗list] q ∈ ms, stTks γ.raft q.st) ∗
    (∃ sts : List ReadStateM, readStatesPts rd.ReadStates' sts ∗
      [∗list] st ∈ sts, readStateRaw γ.raft st) ∗
    (∃ h : HardStateM, hsOptC rd.HardState' h ∗ ⌜p' = phsNext p h⌝) ∗
    -- (2026-10-31) bounding the committed log up to the snapshot (until then `d ++ ce`)
    hsWit γ.raft p' l.dlv.length ∗
    softStateRO rd.SoftState' ∗
    readyIdx γ.raft d ce es ∗
    -- (raft-final, 2026-10-29, U9: until then at a node that takes snapshots, `⌜γ.snapIn = true ∧
    -- γ.raft.reNoSnap = false⌝`)
    -- (D22 S-d4 item 4) every pointer field set: what `MemoryStorage.ApplySnapshot` takes
    ownSnapS l.ptr (DFrac.own (1 : Qp).half) l.snap ∗ isCommitted γ.raft l.dlv ∗
    -- (2026-10-26, D22 J2, R-loc) the snapshot local to the node (`snapLocal`: for a server, its
    -- index saved in the member's snapshot directory, which `snapDirInvH` turns into its file)
    (snapLocal γ.raft γ.id l.snap.Metadata'.Index' ∗ restoredSnapSource γ.raft γ.id (snapId l.snap) ∗ snapStepped γ.raft γ.id true) ∗
    -- (2026-11-01, J8b) past the bootstrap log (`snapLocOk`: `restore` is above the commit index)
    ⌜(γ.raft.reBoot.length : Int) < uint.Z l.snap.Metadata'.Index'⌝ ∗
    -- (auth-lease S4, 2026-11-16; U9 had dropped the guard) outside the no-snapshot mode
    ⌜γ.raft.reNoSnap = false⌝ ∗
    -- (raft-final phase 2, 2026-10-30) the snapshot's certificate (raft's, from the `MsgSnap` it
    -- restored, `ksnCert` through `certLink`): what the API's `readyRecv_open` makes the client's
    -- `snapshotCert` of (until U8 v2 the storage's registry, `storageCertLink`)
    raftSnapCertD γ.raft (snapTrip l.snap l.snap.Metadata'.ConfState'.lists) ∗
    -- (2026-10-26, D22 J6a; J7b's raft part) the snapshot's id is the last of the committed log up
    -- to it (`ownRawNodeReady_loanLast`): its term is the term of the entry at its index
    ⌜plogLast base0 l.dlv = snapId l.snap⌝ ∗
    ⌜l.ptr = rd.Snapshot' ∧ ce = [] ∧ d <+: l.dlv ∧
      -- (D22 S-r, 2026-10-21) past the committed log handed out before
      d.length < l.dlv.length ∧
      l.dlv.length = (uint.Z l.snap.Metadata'.Index').toNat ∧
      0 < uint.Z l.snap.Metadata'.Index' ∧ uint.Z l.snap.Metadata'.Index' < 2^61 ∧
      uint.Z l.fl ≤ uint.Z l.snap.Metadata'.Index' ∧ LogIndicesOk (snapId l.snap) es⌝ ∗
    readyOut γ.stor γ.sn es (some l))

/-- (D22 S-d4) A `Ready`'s data, with or without a snapshot (`L`). -/
def readyDataL (γ : NodeNames) (rd : Ready) (d ce es : List EntryM)
    (ms : List QMsg) (p p' : HardStateM) : Option SnapLoan → IProp GF
  | none => readyData γ rd d ce es ms p p'
  | some l => readySnapData γ rd d ce es ms p p' l

-- (raft-final phase 1, 2026-10-29, U9) `readyDataL_none`, `readyP_none`, `reqWit_none` (a client
-- that cannot be handed a snapshot: in the no-snapshot mode, or at a node that takes no `MsgSnap`)
-- deleted: every client may be handed one.

/-- (2026-11-01, durability stage I-3; `notes/raft-durability-proof-plan.md` I-1/I-3, R7, R9) **A
`Ready`'s batch, cut** (`ownRaftGhost_cut` at `run`'s send): `run`'s half of the durable state and
role the driver recorded (`dur`, at `x`), `run`'s half of the batch's virtual maps (`bw`, at `W`),
the batch queued in the node's generation (`pendBatch`), entering the recorded durable state with
the batch applied (`readyDurable`), the `Ready`'s soft state `ss`, each message's `isRaftMsg`
behind the batch's fragments (released by *enter*, `raft_enter`), and at role leader (the role
after `ss`) unconditionally (R9: a leader's outbox needs no pending promise). -/
def readyCut (γ : NodeNames) (rd : Ready) (d ce es : List EntryM) (ms : List QMsg)
    (p p' : HardStateM) (L : Option SnapLoan) : IProp GF :=
  iprop(∃ (x : RaftState × StateType) (S' : RaftState) (W : DurMaps)
      (ss : Option (w64 × StateType)),
    dghostVar γ.dur (DFrac.own (1 : Qp).half) x ∗
    -- (2026-11-01, stage II(g), approved fix D) `bw` also records the durable state and role the
    -- batch enters, by which `run` recognizes the driver's half of `dur` back at `Advance`
    dghostVar γ.bw (DFrac.own (1 : Qp).half) (W, (S', roleAfter x.2 ss)) ∗
    pendBatch γ.raft γ.id γ.gen S' W ∗ ⌜S' = readyDurable x.1 p' L es⌝ ∗
    -- (2026-11-01, stage II(g), approved fix B) the budget covers the entered term (`raftState`'s)
    termLB γ.bud S'.term ∗
    softStateIs rd.SoftState' ss ∗ readySelf γ.raft γ.id rd.SoftState' ∗
    ([∗list] q ∈ ms, □ (durFrags γ.raft γ.id W -∗ releasedRaftMsg γ.raft γ.id q.st)) ∗
    □ (⌜roleAfter x.2 ss = StateLeader⌝ -∗ [∗list] q ∈ ms, releasedRaftMsg γ.raft γ.id q.st) ∗
    -- (restart S7.3, 2026-11-14) the messages' `MsgSnap` facts, outright (`snapToOk`)
    ([∗list] q ∈ ms, snapToOk γ.raft γ.id q.st) ∗
    readyMsgOrigins γ.raft γ.id γ.sn ms ∗ handoutOrigins γ.raft γ.id γ.sn p'.Term' ms (dlvAfter d ce L).length (L.map (fun l => l.snap.Metadata'.Index')) ∗
    -- (2026-11-01, durability stage II (m)) what the `Ready` is past, and within, of the recorded
    -- durable state, the hard state `p` last handed out and the committed log `d` handed out
    -- (`ReadyFacts`, `ownRawNodeReady_handout`'s)
    ⌜ReadyFacts x.1 p p' d ce es L⌝ ∗
    -- (2026-11-30, #66/#67 S0) the `Ready`'s term and vote past the recorded durable state (`PhsOk`'s
    -- `DurTVLe`): what a write point with the batch's term and vote written needs
    -- I-R. The resulting commit covers the boot batch even before the first Save.
    ⌜DurTVLe x.1 p'.Term' p'.Vote' ∧ γ.raft.reBoot.length ≤ uint.nat p'.Commit'⌝ ∗
    -- (2026-12-01, #66 tier 2, T2 stage 3) the lag cut's witness against the recorded durable state
    -- (`lagWit`, the hand-out's), for the node API's lag cut laws; (2026-12-01, #66 T3b) with the
    -- batch's bounds and the drop witness at the `Ready`'s term (`lagWitD`)
    lagWitD γ.raft γ.id x.1 p'.Term' (L.map (·.snap)) es)

/-- A `Ready` on `readyc` (see the file header): `run`'s half of `dlv` at `d`, the other half
of its record, and the data. (D22 S-d4, 2026-10-21) The record has the `Ready`'s snapshot, if any
(the loan `L`, `RNState.slent`), so that `run` recognizes its own loan at `Advance`; the lower bound
is of the committed log handed out after the `Ready` (`dlvAfter`). -/
@[no_expose] def readyP (γ : NodeNames) (rd : Ready) : IProp GF :=
  iprop(∃ (d ce es : List EntryM) (ms : List QMsg) (p p' : HardStateM) (L : Option SnapLoan),
    dghostVar γ.dlv (DFrac.own (1 : Qp).half) (d, p) ∗
    dghostVar γ.rof (DFrac.own (1 : Qp).half) (d, ce, es, p', L) ∗
    readyDataL γ rd d ce es ms p p' L ∗
    -- (2026-10-15, stage N) the committed log handed out, a lower bound
    monoListLbOwn γ.dlm (dlvAfter d ce L) ∗
    -- (U8 v2) with raft's certified terms (`dlvLb`)
    dlvKeys γ.sn (dlvAfter d ce L) ∗
    -- (2026-10-28, the decision switch) the loan's decisions, for `Advance`
    loanDecO γ.raft L ∗
    -- (2026-11-01, durability stage I-3) the batch, cut
    readyCut γ rd d ce es ms p p' L ∗
    -- (2026-11-12, trace-check implementation step 1: the design's §3.2 item 3) at a traced node,
    -- the driver's element of the escrow's key recording the handed-out messages (its claim)
    gateTr γ.raft.reTrace (rtkElem γ.esc ms))

-- (2026-10-28) `advReceipt` moved to `ApiVocab.lean` (the storage contract's vocabulary, which
-- `node.Advance`'s spec states)

/-- (2026-10-28, stage U3d) The driver's view of the configuration in its `Advance` payload: after a
snapshot `Ready`, `cap`'s half at `x` (the rendezvous moves it, `capAns`); (2026-11-24, option D) also
after one without in the dynamic mode (the view moves to the committed log handed out); nothing
otherwise. -/
def capPay (γ : NodeNames) (L : Option SnapLoan) (x : Nat × CCState) : IProp GF :=
  match L with
  | none => if γ.mode.isDyn then dghostVar γ.cap (DFrac.own (1 : Qp).half) x else iprop(True)
  | some _ => dghostVar γ.cap (DFrac.own (1 : Qp).half) x

/-- (2026-10-28, stage U3d) What the driver gets back of its view at the rendezvous: after a
snapshot `Ready` (`some y`, the view it expects, `loanReq`), `cap`'s half at `y` with the index's
lower bound (raft-final, 2026-10-29: until then also that the cluster takes snapshots); nothing
otherwise. -/
def capAns (γ : NodeNames) : Option (Nat × CCState) → IProp GF
  | none => iprop(True)
  | some y => iprop(dghostVar γ.cap (DFrac.own (1 : Qp).half) y ∗ monoNatLbOwn γ.cam y.1)

/-- (2026-10-28, stage U3d) The driver's request on `advancec` (`NodeNames.req`): the floor's
(`reqOf`) and the view it expects back (`loanReq`). -/
abbrev AdvReq := Option (List EntryM) × Option (Nat × CCState)

/-- (2026-12-04, raft boot-pending, session bp7) **A boot-pending view** at raft's names (pure): the
configuration index `k` short of the bootstrap log, the configuration the log's first `k` voters, and
(session bp8) the log's entries conf entries, no voter `0` (the cluster's `bootPend` of the membership,
`bootPend_V`/`bootPend_of_V`, `InvNodeRule.lean`). -/
def bootPendV (ρ : RaftNames) (k : Nat) (c : CCState) : Prop :=
  k < ρ.reBoot.length ∧
    c = cfgState (GMap.listToSet ((ρ.reBoot.map fun e =>
      ((ccDecodeV1 e.Data').map (·.nodeId)).getD (W64 0)).take k)) ∅ ∧
    (∀ e ∈ ρ.reBoot, IsConfEnt e) ∧
    W64 0 ∉ ρ.reBoot.map fun e => ((ccDecodeV1 e.Data').map (·.nodeId)).getD (W64 0)

/-- (2026-12-04, raft boot-pending, session bp7) **A conf change at a boot-pending view** (pure): the
view's index `ca` is the entry's `k`, and the decided fold of the committed log through the entry is
some `G'`; with a flag `b'` (whether the node stays boot-pending) that, set, leaves the view after
boot-pending, and unset makes `G'` the change's result (`runCfg_confc`'s boot arm). -/
def DynCCBoot (ρ : RaftNames) (d : CCDec) (c0 : CCState) (ds : List EntryM) (ca : Nat) (cfg : CCState)
    (k : Nat) (cs' : CCState) : Prop :=
  bootPendV ρ ca cfg → ca = k ∧ ∃ (G' : CCState) (b' : Bool),
    cfgFold d c0 (ds.take (k + 1)) = some G' ∧
    (b' = true → k + 1 < ρ.reBoot.length ∧ bootPendV ρ (k + 1) cs') ∧ (b' = false → G' = cs')

/-- An `Advance` on `advancec`: a `dlv` half after the last `Ready`, `run`'s record back,
and the receipt of the append of the `Ready`'s entries. (D22 S-d4, 2026-10-21) For the `Ready`'s
loan `L`: the committed log handed out after it (`dlvAfter`), and the receipt for it
(`advReceipt`). -/
@[no_expose] def advanceP (γ : NodeNames) (L : Option SnapLoan) (x : Nat × CCState) (n : Nat) :
    IProp GF :=
  iprop(∃ (d ce es : List EntryM) (p' : HardStateM),
    -- (2026-11-24, option D) `n` the length of the committed log handed out, where the view moves;
    -- (session bp7) at a boot-pending view not past the view (`node.Advance`'s boot premise)
    ⌜(dlvAfter d ce L).length = n ∧ (L = none → bootPendV γ.raft x.1 x.2 → n ≤ x.1)⌝ ∗
    dghostVar γ.dlv (DFrac.own (1 : Qp).half) (dlvAfter d ce L, p') ∗
    dghostVar γ.rof (DFrac.own (1 : Qp).half) (d, ce, es, p', L) ∗ advReceipt γ.stor (dlvAfter d ce L).length es L ∗
    -- (2026-10-28, stage U3d) after a snapshot `Ready`, the driver's view of the configuration
    -- (`cap`'s half at `x`), which the rendezvous moves to the snapshot's (`loanCfg`) (until
    -- 2026-10-29, stage U5, also dynamically the snapshot's `ConfState` no auto-leave one)
    capPay γ L x ∗
    -- (2026-11-01, durability stage I-3/I-8, R7) `run`'s halves back: the durable state and role
    -- recorded after the `Ready`, and the batch's maps with the fragments *enter* minted
    -- ((2026-11-01, stage II(g), approved fix D) with the generation's free queue, which *enter*
    -- freed, for `run`'s next cut; `bw` recording `y`)
    (∃ (y : RaftState × StateType) (W : DurMaps), dghostVar γ.dur (DFrac.own (1 : Qp).half) y ∗
      dghostVar γ.bw (DFrac.own (1 : Qp).half) (W, y) ∗ durFrags γ.raft γ.id W ∗
      slotFree γ.raft γ.id γ.gen) ∗
    -- (2026-10-15, stage N) **A1**, in the dynamic mode: no conf entry of the committed log
    -- handed out past the driver's configuration index `ca` (a lower bound of `run`'s)
    -- (2026-10-28, the decision switch) or skipped (`undecFree`); (raft-final, 2026-10-29, the
    -- design's A1) only after a `Ready` without a snapshot; (2026-11-24, option D) the view's
    -- configuration `x` kept up to the committed log handed out (`cfgKeepIn`), and the view moves there
    -- (`capPay`, `loanReq`)
    □ (⌜L = none⌝ -∗ cfgKeepIn γ.raft γ.mode (dlvAfter d ce L) x.1 n x.2))

/-- (D22 S-d4) The driver's request at `advancec` (`NodeNames.req`): the floor at least the
committed log it was handed (`some`), or after a snapshot `Ready` nothing (`none`): the storage was
the application's, and `run` raises no floor. -/
def reqOf (L : Option SnapLoan) (ds : List EntryM) : Option (List EntryM) :=
  match L with
  | none => some ds
  | some _ => none

/-- (D22 S-d4) What `run` answers the request with (`advInv`'s `RcvCommit`, `node.Advance`'s
post): for `some k` the floor's witness at `k` (D22 S-d4 item 3: also when a snapshot was restored
since the `Ready`, `StorExtOk`), for `none` nothing. -/
def reqWit (γ : NodeNames) : Option (List EntryM) → IProp GF
  | none => iprop(True)
  | some ds => iprop(∃ x : w64, storFloor γ.sn x ∗ ⌜(ds.length : Int) ≤ uint.Z x⌝)

instance reqWit_persistent (γ : NodeNames) (q : Option (List EntryM)) :
    Persistent (reqWit (GF := GF) γ q) := by
  cases q <;> unfold reqWit <;> infer_instance

/-- The tick channel: one credit per buffered tick. -/
@[no_expose] def tickInv (γ : NodeNames) : IProp GF :=
  iprop(∃ l : List Unit, ownChan γ.tick Unit (.Buffered l) ∗ tickCred γ.bud l.length)

/-- The committed log handed out so far is at least `ds` (2026-10-15, stage N; persistent): what
the driver knows of `run`'s, for a conf change's entry. -/
@[no_expose] def dlvLb (γ : NodeNames) (ds : List EntryM) : IProp GF :=
  iprop(monoListLbOwn γ.dlm ds ∗
    -- (U8 v2, 2026-10-29) with raft's certified terms of it (the storage contract's `DL`)
    dlvKeys γ.sn ds)

instance dlvLb_persistent (γ : NodeNames) (ds : List EntryM) :
    Persistent (dlvLb (GF := GF) γ ds) := by
  unfold dlvLb; infer_instance

/-- The driver's view of the configuration (2026-10-15, stage N): the configuration index `ca`
and the configuration `cfg` as of the last conf change it applied (`node.ApplyConfChange`;
`cap`'s half, a lower bound of `cam`), and the answer slot `ccq`, whole. `RestartNode` hands it
out at `0` and the initial configuration; in the static mode it never moves. -/
@[no_expose] def nodeCfg (γ : NodeNames) (ca : Nat) (cfg : CCState) : IProp GF :=
  iprop(dghostVar γ.cap (DFrac.own (1 : Qp).half) (ca, cfg) ∗
    (∃ x : Nat × CCState, dghostVar γ.ccq (DFrac.own (1 : Qp).half) x ∗
      dghostVar γ.ccq (DFrac.own (1 : Qp).half) x) ∗ monoNatLbOwn γ.cam ca)

/-- `run`'s side of what it shares with the driver about the configuration (2026-10-15, stage
N): the node's mode is `γ.mode`; the authority of the committed log handed out (`dlm`); the
configuration as of the last applied conf change, `(ca, rs.cfg)` (`cap`'s half, `cam`'s
authority at `ca`); `Advance` may have moved the configuration index past `ca`, over no conf
entry. (D22 S-d4, 2026-10-21) A node that takes snapshots (`snapIn`) is outside the no-snapshot
mode (2026-10-28, stage U3d: in either mode; until then the static one); one that does not has no
snapshot pending or lent (from D22 S-c to S-d4 none at all); while a snapshot `Ready` is lent the
committed log handed out is the loan's (`rsDlv`), which extends `delivered`, and (U3d) the driver may
apply a conf entry of it (the configuration index bounded by it, `rsDlv`). (2026-11-02, stage II
(u)) The configuration index past the committed log handed out only with the driver's view at it
(`ca = capplied`): a node `RestartNode` starts at its storage's `ConfState`'s point, above the
applied index it hands the committed log out from, whose conf entries up to that point the view
already reflects (until then `capplied ≤ (rsDlv rs).length` always). (2026-11-24, option D of
`notes/raft-restart-confpoint.md`) The driver's view at or ahead of `run`'s configuration index
(`capplied ≤ ca`; until then at or behind it, over skipped entries): `Advance` moves the view to the
committed log handed out at the rendezvous, before `RawNode.Advance` moves `capplied` there; ahead
only within the committed log handed out, over entries that keep the configuration (`cfgKeepIn`). -/
@[no_expose] def runCfg (γ : NodeNames) (rs : RNState) : IProp GF :=
  iprop(⌜rs.mode = γ.mode ∧
      -- (D19i part 1) the floor not raised past `applied` (`RNState.flw`): `run` raises it only
      -- in its `advancec` arm, right before `Advance`
      rs.flw = false ∧
      -- (raft-final, 2026-10-29, U9: until then, D22 S-d4, no snapshot pending or lent at a node
      -- that takes none, `γ.snapIn = false`, and one that takes them outside the no-snapshot mode)
      (∀ l, rs.slent = some l → rs.delivered <+: l.dlv) ∧
      -- (U8 v2, 2026-10-29) the storage's names, the node's
      rs.sn = γ.sn⌝ ∗
    monoListAuthOwn γ.dlm 1 (rsDlv rs) ∗
    -- (U8 v2, 2026-10-29) raft's certified terms of it, for the driver's lower bounds (`dlvLb`)
    dlvKeys γ.sn (rsDlv rs) ∗
    ∃ ca : Nat, dghostVar γ.cap (DFrac.own (1 : Qp).half) (ca, rs.cfg) ∗
      monoNatAuthOwn γ.cam 1 ca ∗ ⌜rs.capplied ≤ ca ∧ (rs.capplied < ca → ca ≤ (rsDlv rs).length)⌝ ∗
      -- (2026-11-24, option D) over entries that keep the configuration (until then `undecFree`
      -- from `ca` to `capplied`: skipped ones; until 2026-10-28 none, `NoConfIn`)
      cfgKeepIn γ.raft γ.mode (rsDlv rs) rs.capplied ca rs.cfg ∗
      -- (2026-12-04, raft boot-pending, session bp7) a boot-pending node (`RNState.bpend`) at the
      -- driver's view, which is boot-pending too
      ⌜rs.bpend = true → rs.mode.isDyn = true ∧ rs.capplied = ca ∧ bootPendV γ.raft ca rs.cfg⌝)

/-- (2026-10-28, stage U3d) `run`'s side of the configuration after the `advancec` rendezvous of a
snapshot `Ready` in the dynamic mode (the loan `l`): the shared configuration already at the
snapshot's (its index and the fold of its committed log, `loanCfg`), which `RawNode.Advance`
installs (`advRS`), the committed log handed out the loan's. -/
@[no_expose] def runCfgLoan (γ : NodeNames) (rs : RNState) (l : SnapLoan) : IProp GF :=
  iprop(⌜rs.mode = γ.mode ∧ rs.delivered <+: l.dlv ∧ rs.sn = γ.sn⌝ ∗
    -- (raft-final, 2026-10-29, the design's A1: until then also A1 at the `RawNode`, `undecFree γ.raft
    -- rs.mode rs.delivered rs.capplied rs.delivered.length`, which `RawNode.Advance` no longer takes
    -- after a snapshot `Ready`; and, U9, `γ.snapIn = true ∧ γ.raft.reNoSnap = false`)
    monoListAuthOwn γ.dlm 1 l.dlv ∗ dlvKeys γ.sn l.dlv ∗
    dghostVar γ.cap (DFrac.own (1 : Qp).half) (l.dlv.length, rs.mode.foldCfg l.decs l.dlv rs.cfg) ∗
    monoNatAuthOwn γ.cam 1 l.dlv.length)

/-- (2026-10-28, stage U3d) `run`'s side of the configuration after the `advancec` rendezvous
(`advRet`): `runCfg` with the floor no longer raised, but after a snapshot `Ready` in the dynamic
mode `runCfgLoan`. -/
@[no_expose] def runCfgR (γ : NodeNames) (rs : RNState) : IProp GF :=
  match rs.slent with
  | none => runCfg γ { rs with flw := false }
  | some l => if rs.mode.isDyn then runCfgLoan γ rs l else runCfg γ { rs with flw := false }

theorem runCfgR_of_runCfg (γ : NodeNames) (rs : RNState)
    (h : rs.slent = none ∨ rs.mode.isDyn = false) :
    runCfgR (GF := GF) γ rs ⊣⊢ runCfg γ { rs with flw := false } := by
  unfold runCfgR
  rcases h with h | h
  · rw [h]; exact .rfl
  · cases rs.slent with
    | none => exact .rfl
    | some l => simp only [h, Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem runCfgR_loan (γ : NodeNames) (rs : RNState) (l : SnapLoan) (hl : rs.slent = some l)
    (hd : rs.mode.isDyn = true) : runCfgR (GF := GF) γ rs ⊣⊢ runCfgLoan γ rs l := by
  unfold runCfgR; rw [hl]; simp only [hd, ↓reduceIte]; exact .rfl

/-- (D22 S-d4) `runCfg` reads only these fields of the node's state. -/
theorem runCfg_congr (γ : NodeNames) {rs rs' : RNState} (hm : rs'.mode = rs.mode)
    (hc : rs'.capplied = rs.capplied) (hd : rs'.delivered = rs.delivered) (hf : rs'.flw = rs.flw)
    (hp : rs'.psnap = rs.psnap) (hs : rs'.slent = rs.slent) (hcfg : rs'.cfg = rs.cfg)
    (hsn : rs'.sn = rs.sn := by rfl) (hb : rs'.bpend = rs.bpend := by rfl) :
    runCfg (GF := GF) γ rs ⊢ runCfg γ rs' := by
  unfold runCfg rsDlv
  rw [hm, hc, hd, hf, hs, hcfg, hsn, hb]

/-! ### `advancec` (D19i part 1): the floor raised at the rendezvous

`node.Advance` returns as soon as `run` takes its send, before `run`'s `rn.Advance` moves
`applied`, and the application may then compact its storage up to what it applied. So the floor
is raised (`ownRawNode_raise_floor`, to `applying`: the committed log handed out) at the
rendezvous itself, and the floor's witness goes to the sender. `advancec` has its own protocol
over the channel's states (`advInv`), in place of a handshake's fixed reply:

- `run` first (`RcvPending`): `run` deposits its node (`advDep`), the means to raise the floor;
  the sender, meeting it (`RcvPending → SndCommit`), absorbs its append receipt, raises the
  floor, checks the committed log `run` handed out against its own lower bound (`dlvLb`), keeps
  the witness, and leaves the raised node (`advRet`) for `run`, which takes it back when its
  receive completes (`SndCommit → Idle`);
- the sender first (`SndPending`): its payload and its request (`req`, the length of its log)
  wait; `run`, meeting it (`SndPending → RcvCommit`), raises the floor itself and leaves the
  witness against the request, which the sender takes when its send completes.

(D22 S-d4, 2026-10-21) After a snapshot `Ready` (the loan `L`, in `rof`) the receipt is the storage
at the snapshot (`snapReceipt`), which `RawNode.Advance` takes: it passes to `run` in `advRet`
(`loanRet`), nothing is absorbed, no floor raised, and the request is `none` (`reqOf`). After one
without, the receipt is absorbed and the floor raised, also when a snapshot was restored since
(`RNState.psnap`; D22 S-d4 item 3, `StorExtOk`).

In Perennial's channel model a receiver's `RcvPending` is entered only by the sender that meets
it, in the same step as `SndCommit` (`wp_TrySend_blocking`'s `RcvWait` case; a waiting offer a
`select` rescinds never reaches the logical state), so a node deposited at `RcvPending` is not
taken back by a `select` that fires another case. -/

/-- `run`'s node at the `advancec` rendezvous, before the floor is raised: `runMid_busy`'s.
(D22 S-d4) Its record names the loan (`rs.slent`). -/
@[no_expose] def advDep0 (γ : NodeNames) (rn : Loc) (id : w64) : IProp GF :=
  iprop(∃ (rs : RNState) (d ce : List EntryM), ownRawNode γ.raft rn id rs ∗
    (termLB γ.bud rs.tc ∗ snapStepped γ.raft γ.id rs.psnap) ∗ runCfg γ rs ∗
    dghostVar γ.rof (DFrac.own (1 : Qp).half) (d, ce, rs.unpersisted, rs.phs, rs.slent) ∗
    -- (2026-11-01, durability stage II (n)) `run`'s half of the batch's maps, recording the durable
    -- state and role it enters (`readyCut`'s other half)
    dghostVar γ.bw (DFrac.own (1 : Qp).half) (rs.bw, (rs.dur, rs.role)) ∗
    ⌜(rs.storage = γ.stor ∧ rs.sn = γ.sn ∧ (γ.raft.reBoot.length : Int) ≤ uint.Z rs.clb) ∧
      rs.unst = false ∧ rs.delivered = d ++ ce⌝)

/-- `run`'s deposit at the `advancec` rendezvous (`advDep0`), with (2026-11-12, trace-check
implementation step 1: the design's §3.2 item 4, Probe B's `pk`) at a traced node its half of the
escrow's pending deposit, lent at `none`. -/
@[no_expose] def advDep (γ : NodeNames) (rn : Loc) (id : w64) : IProp GF :=
  iprop(advDep0 γ rn id ∗ gateTr γ.raft.reTrace (rtkRun γ.esc none))

/-- `run`'s node after the rendezvous: the `Ready`'s entries appended, the floor raised
(`flw`), the driver's payload in (its `dlv` half, `rof` back whole, A1's lower bound).
(D22 S-d4, 2026-10-21) Or, after a snapshot `Ready`, the receipt for its loan (`loanRet`), the
entries not appended here, and the floor not raised; `dlv` at the committed log handed out
(`rsDlv`, the loan's). -/
@[no_expose] def advRet0 (γ : NodeNames) (rn : Loc) (id : w64) : IProp GF :=
  iprop(∃ (rs : RNState) (ca_d : Nat), ownRawNode γ.raft rn id rs ∗
    (termLB γ.bud rs.tc ∗ snapStepped γ.raft γ.id rs.psnap) ∗ runCfgR γ rs ∗
    dghostVar γ.dlv (DFrac.own (1 : Qp).half) (rsDlv rs, rs.phs) ∗
    (∃ x : List EntryM × List EntryM × List EntryM × HardStateM × Option SnapLoan,
      dghostVar γ.rof (DFrac.own (1 : Qp).half) x ∗ dghostVar γ.rof (DFrac.own (1 : Qp).half) x) ∗
    monoNatLbOwn γ.cam ca_d ∗ loanRet rs ∗
    -- (2026-11-01, stage II(g), approved fix D) the driver's halves back (`advanceP`'s);
    -- (2026-11-01, stage II (n)) agreeing with `run`'s (`advDep`'s `bw` half): the durable state and
    -- role the node records, `bw` whole, the fragments of the node's batch maps
    dghostVar γ.dur (DFrac.own (1 : Qp).half) (rs.dur, rs.role) ∗
    (∃ W : DurMaps × (RaftState × StateType), dghostVar γ.bw (DFrac.own 1) W) ∗
    durFrags γ.raft γ.id rs.bw ∗ slotFree γ.raft γ.id γ.gen ∗
    ⌜(rs.storage = γ.stor ∧ (γ.raft.reBoot.length : Int) ≤ uint.Z rs.clb) ∧
      rs.unst = false ∧ (rs.slent = none → rs.unpersisted = [])⌝ ∗
    -- (raft-final phase 2: the design's A1, only after a `Ready` without a snapshot, as `advanceP`'s;
    -- until then unguarded; 2026-11-24, option D: the driver's view moved to the committed log handed
    -- out, `runCfg` keeping the configuration up to it)
    ⌜rs.slent = none → rs.mode.isDyn = true → rs.delivered.length ≤ ca_d⌝)

/-- `run`'s node back from the rendezvous (`advRet0`), with (2026-11-12, trace-check implementation
step 1) at a traced node its half of the escrow's pending deposit back. -/
@[no_expose] def advRet (γ : NodeNames) (rn : Loc) (id : w64) : IProp GF :=
  iprop(advRet0 γ rn id ∗ gateTr γ.raft.reTrace (rtkRun γ.esc none))

/-- The `advancec` protocol (see above). (D22 S-d4) The driver's payload for its `Ready`'s loan
`L`, its request `reqOf L ds`, `run`'s answer `reqWit`. -/
@[no_expose] def advInv (γ : NodeNames) (rn : Loc) (id : w64) : IProp GF :=
  iprop(∃ s, "Hch" ∷ ownChan γ.advancec Unit s ∗
    (match s with
     | .Idle => iprop(True)
     | .SndPending _ => iprop((∃ (L : Option SnapLoan) (x : Nat × CCState) (n : Nat),
         advanceP γ L x n ∗ ∃ ds : List EntryM,
         dghostVar γ.req (DFrac.own (1 : Qp).half) ((reqOf L ds, loanReq γ.mode L x n) : AdvReq) ∗
         dlvLb γ ds) ∗
         -- (2026-11-12, trace-check implementation step 1) at a traced node, the escrow's request
         -- with the claimed key's allocation bound
         gateTr γ.raft.reTrace (escPay γ.esc (monoNatLbOwn γ.esc.al)))
     | .RcvPending => advDep γ rn id
     | .SndCommit _ => advRet γ rn id
     | .RcvCommit => iprop((∃ q : AdvReq, dghostVar γ.req (DFrac.own (1 : Qp).half) q ∗
         reqWit γ q.1 ∗ capAns γ q.2) ∗
         -- (2026-11-12) at a traced node, `run`'s answer: the requested key's deposit bound
         gateTr γ.raft.reTrace (escPay γ.esc (monoNatLbOwn γ.esc.dep)))
     | _ => iprop(False)))

def advN : Namespace := nroot.@"raft_advancec"

/-- `advancec` (D19i part 1): the channel and its protocol. -/
@[no_expose] def isAdvChan (γ : NodeNames) (rn : Loc) (id : w64) (ch : Loc) : IProp GF :=
  iprop(isChan ch γ.advancec Unit ∗ inv advN (advInv γ rn id) ∗
    -- (2026-11-12, trace-check implementation step 1: the design's §3.2 item 2) at a traced node,
    -- the token escrow (in `isNodeChan` through this)
    gateTr γ.raft.reTrace (rtkInv γ.raft γ.esc))

theorem rtkN_sub_advN : (↑rtkN : CoPset) ⊆ ⊤ \ ↑advN := fun p hp => by
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩⟩

instance isAdvChan_persistent (γ : NodeNames) (rn : Loc) (id : w64) (ch : Loc) :
    Persistent (isAdvChan (GF := GF) γ rn id ch) := by
  unfold isAdvChan; infer_instance

/-- A conf change on `confc` (2026-10-13, `node.ApplyConfChange`), its changes read-only: in the
static mode, one that keeps the voters and only drops learners (`CCShrink`,
`RawNode.ApplyConfChange`'s static scope); (2026-10-15, stage N) in the dynamic mode, the driver's
view of the configuration (`cap`'s half at `(ca, cfg)`), the answer it expects (`ccq`'s half at
`(k + 1, cs')`), a lower bound `ds` of the committed log handed out, and that the change is that
of the next conf entry of `ds`, at position `k` (`DynCCPreOp`). (2026-10-16, stage R5: a
`*pb.ConfChangeV2` at `v`, read-only (`ownConfChangeV2 v □ ccm`, R1), its content `ccm`.) -/
@[no_expose] def confcP (γ : NodeNames) (v : Loc) : IProp GF :=
  iprop(∃ ccm : ConfChangeV2M, ownConfChangeV2 v DFrac.discard ccm ∗
    ((⌜γ.mode = .static ∧ CCShrink γ.raft.reCfg ccm.transition ccm.changes⌝) ∨
     (∃ (ds : List EntryM) (ca : Nat) (cfg : CCState) (k : Nat) (e : EntryM)
        (cs' : CCState) (M : DecMap),
        -- (2026-10-28, the decision switch) over decisions recorded (`decLb`)
        ⌜γ.mode.isDyn = true ∧ ∀ dec c0 h0 h1, γ.mode = .dyn dec c0 h0 h1 →
          DynCCPreOp (effDec dec M) ds ca cfg (ccm.transition, ccm.changes) k e cs' ∧
          -- (session bp7) at a boot-pending view, the boot facts
          DynCCBoot γ.raft (effDec dec M) c0 ds ca cfg k cs'⌝ ∗
        decLb γ.raft M ∗ monoListLbOwn γ.dlm ds ∗ dghostVar γ.cap (DFrac.own (1 : Qp).half) (ca, cfg) ∗
        dghostVar γ.ccq (DFrac.own (1 : Qp).half) (k + 1, cs') ∗
        -- (2026-11-12, trace-check step 4) at a traced node the change keeps the configuration
        -- (`node.ApplyConfChange.spec`'s gated premise)
        ⌜γ.raft.reTrace ≠ none → cs'.cfg = cfg.cfg⌝)))

/-- A `ConfState`'s four lists are a configuration's (2026-10-15, stage N). (2026-10-16, stage
R5: pure, over the conf state's record; until then the read-only slices of a Goose value.) -/
def confstateOk (c : ConfStateM) (cfg : CfgM) : Prop :=
  c.Voters' ≡ₚ elements cfg.incoming ∧ c.VotersOutgoing' ≡ₚ elements cfg.outgoing ∧
    c.Learners' ≡ₚ elements cfg.learners ∧ c.LearnersNext' ≡ₚ elements cfg.learnersNext ∧
    c.AutoLeave' = cfg.autoLeave

/-- The static mode's answer (2026-10-13): the voters and the learners (none of them a voter),
and no joint configuration. (2026-10-16, stage R5: pure, over the record.) -/
def confstateS (γ : NodeNames) (c : ConfStateM) : Prop :=
  c.Voters' ≡ₚ elements γ.raft.reCfg ∧ (∀ k ∈ c.Learners', k ∉ γ.raft.reCfg) ∧
    c.VotersOutgoing' = [] ∧ c.LearnersNext' = [] ∧ c.AutoLeave' = false

/-- The `ConfState` on `confstatec`: in the static mode, `confstateS`; (2026-10-15, stage N) in
the dynamic mode, the driver's view of the configuration back (`cap`'s half), the answer slot's
half at the same value (the driver's other half names the answer it expects) with the index's
lower bound, and the `ConfState` of the configuration. (2026-10-16, stage R5: the fresh
`*pb.ConfState` at `cs` `applyConfChange` returns, owned, `csPts cs 1 c true`.) -/
@[no_expose] def confstateP (γ : NodeNames) (cs : Loc) : IProp GF :=
  iprop(∃ c : ConfStateM, csPts cs (DFrac.own 1) c true ∗
    ((⌜γ.mode = .static ∧ confstateS γ c⌝) ∨
     (⌜γ.mode.isDyn = true⌝ ∗ ∃ v : Nat × CCState,
      dghostVar γ.cap (DFrac.own (1 : Qp).half) v ∗ dghostVar γ.ccq (DFrac.own (1 : Qp).half) v ∗
      monoNatLbOwn γ.cam v.1 ∗ ⌜confstateOk c v.2.cfg⌝)))

/-- (2026-10-29, stage U9a) **The node runs** (a share `q` of a half of `live`; `q = 1` the half:
the client's, which `Stop` sends on `stop` (the API's `nodeRunning`), or `run`'s); (2026-11-01,
durability stage I-3, R8) with the same share of the node's generation of its id's slot
(`slotLive`, at `gen`), which *enter* and the cut need and the stop consumes whole. -/
def nodeLiveRaw (γ : NodeNames) (q : Qp) : IProp GF :=
  iprop(dghostVar γ.live (DFrac.own q.half) false ∗ genView γ.raft γ.id γ.cx q.half γ.gen)

/-- (stage II helper) A share of the generation splits and combines. -/
instance slotLive_fractional (γ : RaftNames) (id : w64) (g : Nat) :
    Fractional (fun q => slotLive (GF := GF) γ id q g) where
  fractional p q := by
    unfold slotLive
    constructor
    · iintro ⟨%γs, %H, Hv⟩
      icases ((ghostVar_half_fractional (GF := GF) γs.2.2 g).fractional p q).1 $$ Hv with ⟨H1, H2⟩
      isplitl [H1]
      · iexists γs; iframe H1; ipureintro; exact H
      · iexists γs; iframe H2; ipureintro; exact H
    · iintro ⟨⟨%γs, %H, H1⟩, ⟨%γs', %H', H2⟩⟩
      rw [H] at H'; cases H'
      iexists γs
      isplitr
      · ipureintro; exact H
      iapply ((ghostVar_half_fractional (GF := GF) γs.2.2 g).fractional p q).2
      iframe H1 H2

instance nodeLiveRaw_fractional (γ : NodeNames) :
    Fractional (nodeLiveRaw (GF := GF) γ) where
  fractional p q := by
    unfold nodeLiveRaw
    rw [Qp_half_add]
    constructor
    · iintro ⟨Hl, Hs⟩
      icases ((dghostVar_fractional (GF := GF) γ.live false).fractional p.half q.half).1 $$ Hl
        with ⟨Hl1, Hl2⟩
      icases ((genView_fractional (GF := GF) γ.raft γ.id γ.cx γ.gen).fractional p.half q.half).1 $$ Hs
        with ⟨Hs1, Hs2⟩
      isplitl [Hl1 Hs1]
      · iframe Hl1 Hs1
      · iframe Hl2 Hs2
    · iintro ⟨⟨Hl1, Hs1⟩, ⟨Hl2, Hs2⟩⟩
      isplitl [Hl1 Hl2]
      · iapply ((dghostVar_fractional (GF := GF) γ.live false).fractional p.half q.half).2
        iframe Hl1 Hl2
      · iapply ((genView_fractional (GF := GF) γ.raft γ.id γ.cx γ.gen).fractional p.half q.half).2
        iframe Hs1 Hs2

/-- (2026-11-01, durability stage II (n), the stop's option (c)) **`run`'s answer on `stop`**: its
share of the generation (`nodeLiveRaw`'s, `slotLive` at `½`) and its node's volatile protocol
state (`ownRaftGhost`), which `run` gives up when it stops. `Stop` takes them, adds its own share of
the generation, and gives the id's slot back itself (`raft_stop`, `nodeVacant`). (2026-11-30, #66
tier 2, T2 step 2b) With the `RawNode`'s view of the last cut state, which `raft_stop` joins. -/
def stopAns (γ : NodeNames) (id : w64) : IProp GF :=
  iprop(genView γ.raft id γ.cx (1 : Qp).half γ.gen ∗ ∃ (s : PState) (md : Bool), ownRaftGhost γ.raft id s md ∗
    ∃ D : RaftState, cview γ.raft id CrashNames.d (1 : Qp).half D)

/-- (2026-10-29, stage U9a) **The node stopped** (persistent): `run` closed `done`, the
broadcast's proposition. -/
def nodeStoppedRaw (γ : NodeNames) : IProp GF :=
  dghostVar γ.live DFrac.discard true

instance nodeStoppedRaw_persistent (γ : NodeNames) : Persistent (nodeStoppedRaw (GF := GF) γ) := by
  unfold nodeStoppedRaw; infer_instance

instance nodeStoppedRaw_timeless (γ : NodeNames) : Timeless (nodeStoppedRaw (GF := GF) γ) := by
  unfold nodeStoppedRaw; infer_instance

/-- (raft-final, 2026-10-29, K5) **A `node` call's error at raft's names, the stopped answer
carrying `nodeStoppedRaw`** (the `done` receive gives it, `node_done_recv_au`): the raw form of the
API's `nodeErrS`. -/
def nodeErrRaw (γ : NodeNames) (cd : context.ContextDesc (IProp GF)) (err : GoInterface) : IProp GF :=
  iprop(⌜err = interface.nil⌝ ∨ (errStopped err ∗ nodeStoppedRaw γ) ∨ ctxErr cd err)

instance nodeErrRaw_persistent (γ : NodeNames) (cd : context.ContextDesc (IProp GF))
    (err : GoInterface) : Persistent (nodeErrRaw (GF := GF) γ cd err) := by
  unfold nodeErrRaw; infer_instance

/-- (raft-final, 2026-10-29, K5) A proposal's error at raft's names (`propErrS`'s raw form). -/
def propErrRaw (γ : NodeNames) (cd : context.ContextDesc (IProp GF)) (err : GoInterface) : IProp GF :=
  iprop(nodeErrRaw γ cd err ∨ stepErr err)

instance propErrRaw_persistent (γ : NodeNames) (cd : context.ContextDesc (IProp GF))
    (err : GoInterface) : Persistent (propErrRaw (GF := GF) γ cd err) := by
  unfold propErrRaw; infer_instance

theorem nodeLiveRaw_stopped (γ : NodeNames) (q : Qp) :
    nodeLiveRaw (GF := GF) γ q ∗ nodeStoppedRaw γ ⊢ False := by
  unfold nodeLiveRaw nodeStoppedRaw
  iintro ⟨⟨H1, -⟩, H2⟩
  ihave %H := dghostVar_agree _ _ _ _ _ $$ H1 H2
  cases H

/-- (2026-10-29, stage U9a) The closing side of a broadcast also gives its persistent side. -/
theorem ownBroadcastChan_pending_unknown (ch : Loc) (γc : ChanNames) (Q : IProp GF) :
    ownBroadcastChan ch γc Q .Pending ⊢
      ownBroadcastChan ch γc Q .Pending ∗ ownBroadcastChan ch γc Q .Unknown := by
  iintro H
  icases ownBroadcastChan_open _ _ _ _ $$ H with ⟨%γch, #Hint, H⟩
  isplitl [H]
  · iapply ownBroadcastChan_close _ _ _ _ γch; iframe Hint H
  · iapply ownBroadcastChan_close _ _ _ _ γch; iframe Hint

/-- (2026-10-29, stage U9a) A receive on `done`: it completes only once the node stopped. -/
theorem node_done_recv_au (γ : NodeNames) (ch : Loc) (Φ : Unit → Bool → IProp GF) :
    ⊢ ownBroadcastChan ch γ.done (nodeStoppedRaw γ) .Unknown -∗
      (nodeStoppedRaw γ -∗ Φ () false) -∗ recvAu γ.done Unit Φ := by
  iintro #Hd HΦ
  iapply broadcast_chan_receive ch γ.done (nodeStoppedRaw γ) Φ .Unknown $$ Hd
  iintro ⟨#HQ, -⟩
  iapply HΦ $$ HQ

/-- (2026-10-29, stage U9a) A receive on `done` by a holder of a share of `live` (`run`) never
completes. -/
theorem node_done_recv_live_au (γ : NodeNames) (ch : Loc) (q : Qp) (Φ : Unit → Bool → IProp GF) :
    ⊢ nodeLiveRaw γ q -∗ ownBroadcastChan ch γ.done (nodeStoppedRaw γ) .Unknown -∗
      recvAu γ.done Unit Φ := by
  iintro Hl #Hd
  iapply node_done_recv_au γ ch Φ $$ Hd
  iintro #Hs
  iexfalso
  iapply nodeLiveRaw_stopped γ q $$ [$Hl $Hs]

/-- See the file header. -/
@[no_expose] def isNodeChan (γ : NodeNames) (id : w64) (n : Loc) : IProp GF :=
  iprop(∃ (nv : node) (r : Loc) (lok : GoInterfaceOk),
    "#Hn" ∷ n ↦□ nv ∗
    "#Hrnraft" ∷ nv.rn'.[RawNode, go!"raft"] ↦□ r ∗
    "#Hrid" ∷ r.[raft, go!"id"] ↦□ id ∗
    "#Hrlogger" ∷ r.[raft, go!"logger"] ↦□ (interface.ok lok : GoInterface) ∗
    "#Hlogger" ∷ isLogger lok ∗
    "#Hpropc" ∷ isHandshake γ.propc nv.propc' (propP γ) iprop(True) ∗
    "#Hrecvc" ∷ isHandshake γ.recvc nv.recvc' (netP γ id) iprop(True) ∗
    "#Hconfc" ∷ isHandshake γ.confc nv.confc' (confcP γ) iprop(True) ∗
    "#Hconfstatec" ∷ isHandshake γ.confstatec nv.confstatec' (confstateP γ) iprop(True) ∗
    "#Hreadyc" ∷ isHandshake γ.readyc nv.readyc' (readyP γ) iprop(True) ∗
    "#Hadvancec" ∷ isAdvChan γ nv.rn' id nv.advancec' ∗
    -- (2026-10-29, stage U9a) `done` is closed by `run` when it stops (Perennial's broadcast
    -- idiom: `run` holds the `.Pending` side, `runPre`), with the node stopped; `stop` carries the
    -- client's half of `live` (`Stop`)
    "#Hdone" ∷ ownBroadcastChan nv.done' γ.done (nodeStoppedRaw γ) .Unknown ∗
    -- (2026-11-01, durability stage II (n), the stop's option (c); from stage I-2/I-7 the client's
    -- whole `nodeLiveRaw` for the id's slot) the client's half of `live`, for `run`'s share of the
    -- generation and its protocol state (`stopAns`): `Stop` gives the id's slot back itself
    "#Hstop" ∷ isHandshake γ.stop nv.stop'
      (fun (_ : Unit) => dghostVar γ.live (DFrac.own (1 : Qp).half) false) (stopAns γ id) ∗
    "#Hstatus" ∷ isHandshake γ.status nv.status' statusChP iprop(True) ∗
    "#Htickc" ∷ isChan nv.tickc' γ.tick Unit ∗
    "#Htickinv" ∷ inv tickN (tickInv γ) ∗
    "#Hbud" ∷ inv budgetN (budgetInv γ.bud) ∗
    -- the cluster's commit invariant (2026-10-10; (2026-10-16, stage R5, D6) the proposed
    -- slices' invariant `propDataInv` is gone)
    "#Hcinv" ∷ raftCommitInv γ.raft ∗
    -- (2026-10-22, D38a) the names' id is the node's
    "%Hgid" ∷ ⌜γ.id = id⌝)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
instance isNodeChan_persistent (γ : NodeNames) (id : w64) (n : Loc) :
    Persistent (isNodeChan (GF := GF) γ id n) := by
  unfold isNodeChan; infer_instance

/-- The driver's token: the committed log it was handed so far is `ds`; (D22l) the hard state of
the last `Ready` it was handed with a non-empty one is `p` (`RNState.phs`; zero at the start). -/
@[no_expose] def nodeDriverChan (γ : NodeNames) (id : w64) (n : Loc) (ds : List EntryM) (p : HardStateM) :
    IProp GF :=
  iprop(isNodeChan γ id n ∗ dghostVar γ.dlv (DFrac.own (1 : Qp).half) (ds, p) ∗ dlvLb γ ds ∗
    -- (2026-11-12, trace-check implementation step 1) at a traced node, the escrow's request
    gateTr γ.raft.reTrace (escReq γ.esc) ∗
    -- (D19i part 1) the request on `advancec` (`advInv`)
    ∃ q : AdvReq, dghostVar γ.req (DFrac.own (1 : Qp).half) q ∗
      dghostVar γ.req (DFrac.own (1 : Qp).half) q)

/-- The driver with a `Ready` in hand: it was handed the committed log `ds` (the last
`Ready`'s included) and must append `es` (the last `Ready`'s entries) before `Advance`; (D22l)
`p'` is `prevHardSt` after the `Ready` (`readyData`'s). (D22 S-d4, 2026-10-21) `L` the `Ready`'s
snapshot, if any (its loan, `run`'s record names it): `ds` is then the committed log up to the
snapshot (`dlvAfter`), and the storage is the application's until `Advance` (`advReceipt`). -/
@[no_expose] def nodeDriverBusy (γ : NodeNames) (id : w64) (n : Loc) (ds es : List EntryM)
    (p' : HardStateM) (L : Option SnapLoan := none) : IProp GF :=
  iprop(isNodeChan γ id n ∗ dlvLb γ ds ∗ loanDecO γ.raft L ∗
    -- (2026-11-12, trace-check implementation step 1) at a traced node, the escrow's request
    gateTr γ.raft.reTrace (escReq γ.esc) ∗
    ∃ (d ce : List EntryM) (p : HardStateM), dghostVar γ.dlv (DFrac.own (1 : Qp).half) (d, p) ∗
      dghostVar γ.dlv (DFrac.own (1 : Qp).half) (d, p) ∗
      dghostVar γ.rof (DFrac.own (1 : Qp).half) (d, ce, es, p', L) ∗ ⌜ds = dlvAfter d ce L⌝ ∗
    ∃ q : AdvReq, dghostVar γ.req (DFrac.own (1 : Qp).half) q ∗
      dghostVar γ.req (DFrac.own (1 : Qp).half) q)

/-- `readyc`, as the driver sees it (`Node.Ready()`'s result). -/
def isReadyChanRaw (γ : NodeNames) (ch : Loc) : IProp GF :=
  isHandshake γ.readyc ch (readyP γ) iprop(True)

instance isReadyChanRaw_persistent (γ : NodeNames) (ch : Loc) :
    Persistent (isReadyChanRaw (GF := GF) γ ch) := by
  unfold isReadyChanRaw; infer_instance

/-- **Receiving a `Ready`** (the driver's loop, `for rd := range node.Ready()`): with the
driver's token, the `Ready`'s data for the committed log handed out so far, and the token
busy with it. The channel is never closed. (D22 S-d4, 2026-10-21) With the `Ready`'s snapshot, if
any (`L`, `readyDataL`): the committed log handed out is then the snapshot's (`dlvAfter`). -/
theorem node_ready_receive (γ : NodeNames) (id : w64) (n ch : Loc) (ds : List EntryM)
    (p : HardStateM) :
    {{ isReadyChanRaw γ ch ∗ nodeDriverChan (GF := GF) γ id n ds p }}
      (App (Val (chan.receive Ready.ty)) (Val #ch))
    {{ (rd : Ready), RET (PairV #rd #true);
        ∃ (ce es : List EntryM) (ms : List QMsg) (p' : HardStateM) (L : Option SnapLoan),
          readyDataL γ rd ds ce es ms p p' L ∗
          nodeDriverBusy γ id n (dlvAfter ds ce L) es p' L ∗ readyCut γ rd ds ce es ms p p' L ∗
          -- (2026-11-12, trace-check implementation step 1) the claim's element, at a traced node
          gateTr γ.raft.reTrace (rtkElem γ.esc ms) }} := by
  iintro %Φ ⟨#Hrc, Hdrv⟩ HΦ
  unfold nodeDriverChan
  icases Hdrv with ⟨#Hnode, Hds, -, Hesc, Hreq⟩
  unfold isReadyChanRaw
  iapply wp_handshake_receive (t := Ready.ty) γ.readyc ch (readyP γ) iprop(True) $$ [] [HΦ Hds Hreq Hesc]
  · iframe Hrc
  iintro %rd
  iintro !> HP
  unfold readyP
  icases HP with ⟨%d, %ce, %es, %ms, %p0, %p', %L, Hd, Hrof, Hdata, #Hlb, #Hk, #Hld, Hcut, Hel⟩
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hd Hds
  cases Heq
  iapply HΦ
  iexists ce, es, ms, p', L
  iframe Hdata Hcut Hel
  unfold nodeDriverBusy
  iframe Hnode Hld Hesc
  isplitr
  · unfold dlvLb; iframe Hlb Hk
  iexists ds, ce, p
  iframe Hd Hds Hrof Hreq
  ipureintro; rfl

theorem nodeDriverBusy_lb (γ : NodeNames) (id : w64) (n : Loc) (ds es : List EntryM)
    (p' : HardStateM) (L : Option SnapLoan := none) :
    ⊢ nodeDriverBusy (GF := GF) γ id n ds es p' L -∗ dlvLb γ ds := by
  iintro H
  unfold nodeDriverBusy
  icases H with ⟨-, $, -⟩

/-- (2026-10-28, the conf-change decision switch) A busy token holds its loan's decisions. -/
theorem nodeDriverBusy_loanDec (γ : NodeNames) (id : w64) (n : Loc) (ds es : List EntryM)
    (p' : HardStateM) (l : SnapLoan) :
    nodeDriverBusy (GF := GF) γ id n ds es p' (some l) ⊢
      nodeDriverBusy γ id n ds es p' (some l) ∗ decLb γ.raft l.decs ∗
        ⌜∀ D, γ.raft.dyn = some D →
          D.fold l.decs l.dlv = some (snapTrip l.snap l.snap.Metadata'.ConfState'.lists).cfgM⌝ := by
  unfold nodeDriverBusy
  iintro ⟨#Hn, #Hlb, #Hld, H⟩
  iframe Hn Hlb Hld H
  iunfold loanDecO at Hld
  iunfold loanDec at Hld
  iexact Hld

/-! ### Laws of the sealed node predicates (2026-10-26, raft's signature, stage 1)

`isNodeChan`, `nodeDriverChan`, `nodeDriverBusy`, `readyP` and the channel protocols are `@[no_expose]`:
a client of raft does not see their bodies (`Spec/go_etcd_io/raft/v3/Api.lean`). What clients
need of them is stated here, in the API's vocabulary. -/

/-- The node's names are of its id (`isNodeChan`'s `Hgid`). -/
theorem isNode_id (γ : NodeNames) (id : w64) (n : Loc) :
    isNodeChan (GF := GF) γ id n ⊢ ⌜γ.id = id⌝ := by
  iintro #Hnode
  unfold isNodeChan
  icases Hnode with ⟨%nv, %r, %lok, #Hnode⟩
  iNamed Hnode
  ipureintro; exact Hgid

/-- The cluster's commit invariant, from a node (what the client's ghost lemmas over the
committed log, `committed_data`, `prop_register`, `read_deposit`, open). -/
theorem isNode_commitInv (γ : NodeNames) (id : w64) (n : Loc) :
    isNodeChan (GF := GF) γ id n ⊢ raftCommitInv γ.raft := by
  iintro #Hnode
  unfold isNodeChan
  icases Hnode with ⟨%nv, %r, %lok, #Hnode⟩
  iNamed Hnode
  iexact Hcinv

/-- The driver's token holds the node. -/
theorem nodeDriver_isNode (γ : NodeNames) (id : w64) (n : Loc) (ds : List EntryM)
    (p : HardStateM) :
    nodeDriverChan (GF := GF) γ id n ds p ⊢ nodeDriverChan γ id n ds p ∗ isNodeChan γ id n := by
  iintro Hdrv
  unfold nodeDriverChan
  icases Hdrv with ⟨#Hnode, Hds, #Hlb, Hesc, Hreq⟩
  iframe Hnode Hds Hlb Hesc Hreq

/-- **Taking a `Ready`'s payload** (`readyP`, what a receive on the `Ready` channel gives,
`isReadyChanRaw`): with the driver's token at the committed log handed out `ds`, the `Ready`'s data
for `ds`, the token busy with it, and the committed log handed out after it. What
`node_ready_receive` does after the receive, for a client that receives in a `select`. -/
theorem readyP_take (γ : NodeNames) (id : w64) (n : Loc) (rd : Ready) (ds : List EntryM)
    (p : HardStateM) :
    ⊢ readyP (GF := GF) γ rd -∗ nodeDriverChan γ id n ds p -∗
      ∃ (ce es : List EntryM) (ms : List QMsg) (p' : HardStateM) (L : Option SnapLoan),
        readyDataL γ rd ds ce es ms p p' L ∗ nodeDriverBusy γ id n (dlvAfter ds ce L) es p' L ∗
        dlvLb γ (dlvAfter ds ce L) ∗ readyCut γ rd ds ce es ms p p' L ∗
        -- (2026-11-12, trace-check implementation step 1) the claim's element, at a traced node
        gateTr γ.raft.reTrace (rtkElem γ.esc ms) := by
  iintro HP Hdrv
  unfold nodeDriverChan
  icases Hdrv with ⟨#Hnode, Hds, -, Hesc, Hreq⟩
  unfold readyP
  icases HP with ⟨%d, %ce, %es, %ms, %p0, %p', %L, Hd, Hrof, Hdata, #Hlb, #Hk, #Hld, Hcut, Hel⟩
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hd Hds
  cases Heq
  iexists ce, es, ms, p', L
  iframe Hdata Hcut Hel
  unfold nodeDriverBusy dlvLb
  iframe Hnode Hlb Hk Hld Hesc
  iexists ds, ce, p
  iframe Hd Hds Hrof Hreq
  ipureintro; rfl

/-- The handshake's send, where the payload is made only when the send happens (a ghost
update inside the atomic update): `run` hands out the storage's append right with a
`Ready` (`ownRawNodeReady_handout`) only if the `Ready` is taken. -/
theorem handshake_send_au_upd {V : Type} [Pos.Countable V] [ZeroVal V]
    [TypedPointsto (GF := GF) V] {t : go.GoType} [IntoValTyped (GF := GF) V t]
    (γc : ChanNames) (ch : Loc) (v : V) (P : V → IProp GF) (Q : IProp GF) (Φ : IProp GF) :
    ⊢ £ 1 ∗ £ 1 ∗ £ 1 -∗ isHandshake γc ch P Q -∗ (|==> (P v ∗ ▷ (Q -∗ Φ))) -∗
      sendAu γc v Φ := by
  iintro Hlc #His Hupd
  unfold sendAu
  imod Hupd with ⟨HP, Hau⟩
  ihave H := handshake_send_au γc ch v P Q Φ $$ Hlc His HP Hau
  iunfold sendAu at H
  iexact H

/-- (2026-11-12, trace-check implementation step 1; the design's §3.2 item 3, revision 3's S1) **The
handshake's send with a `|={⊤}=>` prefix**: the update runs only when the send commits (a waiting
sender's `sendAu` is run by the receiver's thread at the rendezvous), before the handshake's
invariant is opened, so `run` can allocate the escrow's key there (`rtk_key`, opening `rtkN`).
Sound since `sendAu` begins with `|={⊤,∅}=>` (Probe B, P2: `sendAu_fupd` composed with
`handshake_send_au_upd`). -/
theorem handshake_send_au_fupd {V : Type} [Pos.Countable V] [ZeroVal V]
    [TypedPointsto (GF := GF) V] {t : go.GoType} [IntoValTyped (GF := GF) V t]
    (γc : ChanNames) (ch : Loc) (v : V) (P : V → IProp GF) (Q : IProp GF) (Φ : IProp GF) :
    ⊢ £ 1 ∗ £ 1 ∗ £ 1 -∗ isHandshake γc ch P Q -∗ (|={⊤}=> (P v ∗ ▷ (Q -∗ Φ))) -∗
      sendAu γc v Φ := by
  iintro Hlc #His Hupd
  unfold sendAu
  imod Hupd with ⟨HP, Hau⟩
  ihave H := handshake_send_au γc ch v P Q Φ $$ Hlc His HP Hau
  iunfold sendAu at H
  iexact H

end node

section helpers
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem isHandshake_isChan {V : Type} [Pos.Countable V] [ZeroVal V]
    [TypedPointsto (GF := GF) V] (γc : ChanNames) (ch : Loc) (P : V → IProp GF) (Q : IProp GF) :
    ⊢ isHandshake γc ch P Q -∗ isChan ch γc V := by
  iintro H
  unfold isHandshake
  icases H with ⟨$, -⟩

/-- A receive on a channel nobody sends on (`P := False`) never completes: any
continuation. -/
theorem handshake_false_recv_au {V : Type} [Pos.Countable V] [ZeroVal V]
    [TypedPointsto (GF := GF) V] (γc : ChanNames) (ch : Loc) (Φ : V → Bool → IProp GF) :
    ⊢ £ 1 ∗ £ 1 -∗ isHandshake γc ch (fun (_ : V) => iprop(False)) iprop(True) -∗
      recvAu γc V Φ := by
  iintro Hlc #Hh
  iapply handshake_receive_au γc ch (fun (_ : V) => iprop(False)) iprop(True) Φ $$ Hlc Hh []
  · itrivial
  inext
  iintro %v Hf
  iexfalso; iexact Hf

end helpers

set_option hygiene false in
/-- Open `isNodeChan` in the hypothesis `H` (persistent): the node struct's value `nv`, the
raft struct `r`, its logger `lok`, the named conjuncts, and the node struct's fields as
persistent points-tos (named by field: `propc`, `recvc`, ..., `rn`). -/
macro "open_node " H:ident : tactic =>
  `(tactic| (iunfold isNodeChan at $H:ident
             icases $H:ident with ⟨%nv, %r, %lok, #$H:ident⟩
             iNamed $H:ident
             ihave #Hn' := Hn
             iStructNamed Hn'))

/-! ## Proposals and the client log, at the node (2026-10-10)

A data's registration with its result predicate (`node_prop_register`, the client's step before
proposing it), a proposal's ghost work before it leaves the node (`node_propose_ghost`: the
update deposited); and what the committed log's entries hold, for the application applying them
(`node_committed_data`, `node_entData_heap`). (2026-10-16, stage R5, D6: no proposed slices to
record, `propDataInv` gone.) -/

section props
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- What `Node.Propose` takes for the key `d` of its entry (2026-10-21; since 2026-10-27 the key
`entKey (W32 0) data` of the data `data`, `entKey`): `d` registered with the result predicate `Q`
(`propIs`, from `node_prop_register`) and the client's atomic update for `d` and `Q` (2026-10-14,
stage R), which raft fires at most once (D21 M6: each proposal is appended once, its ticket going
with it). `d` may be proposed any number of times, each with its own update. (Until 2026-10-21 the
fresh token went with the first proposal, and a retry of the same bytes needed `propMulti`.)
(2026-10-29, S1) In a `dup` cluster (`RaftNames.dup`) the update is persistent (`□?γ.dup`), fired at
every committed copy. -/
def propArg (γ : RaftNames) (d : List w8) (Q : List EntryM → IProp GF) : IProp GF :=
  iprop(propIs γ d Q ∗ □?γ.dup propAu1 γ d Q)

-- (2026-10-16, stage R5, D6) `propDataInv_alloc`, `propData_register` and `propData_heap` are
-- gone with the proposed slices: an entry's data, a read context, is its bytes.

end props

section nodeprops
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A proposal's ghost work before it leaves the node (`Node.Propose`): its update deposited
under its key, so that its entry carries its data (`entData`) and its ticket. (2026-10-16, stage
R5, D6: the entry `propEntryM data` holds the bytes; no slice to record. 2026-10-27: an empty
`data` makes the entry a filler, which takes no update and carries no ticket; until then `data`
had to be non-empty.) -/
theorem node_propose_ghost (γ : NodeNames) (id : w64) (n : Loc)
    (data : List w8) (Q : List EntryM → IProp GF) (E : CoPset)
    (HE1 : ↑(raftN γ.raft) ⊆ E) :
    ⊢ isNodeChan γ id n -∗ (⌜data = []⌝ ∨ propArg γ.raft (entKey (W32 0) data) Q) ={E}=∗
      propData γ.raft (propEntryM data) ∗ entTk γ.raft (propEntryM data) := by
  iintro #Hnode Harg
  open_node Hnode
  by_cases Hne : data = []
  · iclear Harg
    subst Hne
    have Hf : Filler (propEntryM ([] : List w8)).Type' (propEntryM ([] : List w8)).Data' :=
      ⟨rfl, Or.inl rfl⟩
    imodintro
    isplitr
    · unfold propData
      iexists none
      unfold propDataIs
      ipureintro; exact ⟨Hf, CCDecodes_normal _⟩
    · unfold entTk
      rw [if_pos Hf]
      iempintro
  icases Harg with (%H | Harg)
  · exact absurd H Hne
  have Hnf : ¬ Filler (propEntryM data).Type' (propEntryM data).Data' := fun h => Hne h.1
  have Htk : entTk (GF := GF) γ.raft (propEntryM data) = propTk γ.raft (entKey (W32 0) data) := by
    unfold entTk; rw [if_neg Hnf]; rfl
  rw [Htk]
  unfold propArg
  icases Harg with ⟨#Hpi, Hau⟩
  ihave #Hdep := propIs_deposited $$ Hpi
  imod prop_deposit γ.raft E (entKey (W32 0) data) Q HE1 $$ Hcinv Hpi Hau with Htk
  imodintro
  iframe Htk
  unfold propData
  iexists some (entKey (W32 0) data)
  unfold propDataIs
  isplitr
  · ipureintro; exact ⟨rfl, Hnf, CCDecodes_normal _⟩
  iexact Hdep

/-- **Registering `d` with `Q`, at the node** (2026-10-21; `prop_register`): what a client does,
once per data, before proposing it. -/
theorem node_prop_register (γ : NodeNames) (id : w64) (n : Loc) (d : List w8)
    (Q : List EntryM → IProp GF) (E : CoPset) (HE1 : ↑(raftN γ.raft) ⊆ E) :
    ⊢ isNodeChan γ id n -∗ propFresh γ.raft d ={E}=∗ propIs γ.raft d Q := by
  iintro #Hnode Hfr
  open_node Hnode
  iapply prop_register γ.raft E d Q HE1 $$ Hcinv Hfr

/-- A `ReadState`'s context and `readOk` of it (2026-10-13). A client that compares the bytes
with its own context's (its `readReq γ c Lc`) learns `readOk` of its read (`readOk_prefix`).
(2026-10-16, stage R5, D6: the context is the record's bytes; until then a slice, read through
the proposed slices' invariant.) -/
theorem node_readState_data (γ : NodeNames) (id : w64) (n : Loc) (st : ReadStateM) (E : CoPset) :
    ⊢ isNodeChan (GF := GF) γ id n -∗ readStateRaw γ.raft st ={E}=∗
      readOk γ.raft st.RequestCtx' st.Index' := by
  iintro #Hnode #Hst
  iunfold readStateRaw at Hst
  icases Hst with ⟨%c, %Hc, #Hok⟩
  imodintro
  rw [Hc]
  iexact Hok

/-- The data of a committed log's entries. -/
theorem node_committed_data (γ : NodeNames) (id : w64) (n : Loc) (l : List EntryM)
    (E : CoPset) (HE : ↑(raftN γ.raft) ⊆ E) :
    ⊢ isNodeChan γ id n -∗ isCommitted γ.raft l ={E}=∗
      ∃ ods, [∗list] e;o ∈ l;ods, entDataIs (GF := GF) γ.raft e o := by
  iintro #Hnode #Hc
  open_node Hnode
  iapply committed_data γ.raft E l HE $$ Hcinv Hc

/-- Depositing a read (`read_deposit`), at the node (2026-10-14, stage R). -/
theorem node_read_deposit (γ : NodeNames) (id : w64) (n : Loc) (c : List w8)
    (Qr : List EntryM → IProp GF) (L0 : List EntryM) :
    ⊢ isNodeChan γ id n -∗ rdFresh γ.raft c -∗ readAu γ.raft Qr -∗ isCommitted γ.raft L0 ={⊤}=∗
      ∃ Lc, ⌜L0 <+: Lc⌝ ∗ readReq γ.raft c Lc ∗ isRead γ.raft c Qr := by
  iintro #Hnode Hfr #Hau #HL0
  open_node Hnode
  iapply read_deposit γ.raft c Qr L0 $$ Hcinv Hfr Hau HL0

end nodeprops

end EtcdGrove
end Perennial
