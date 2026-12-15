/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/core/Defs.lean (241f27e).
-/
/-
Raft-internal interface (notes/raft-iface.md, notes/raft-iface-lean.md): the predicates shared by
raft's subsystems (core, api, main, repl, fsm).

* `RNames`: the ghost names of one server's raft-local ghost state; `RCtx`: those and the client
  predicates fixed at `NewRaft` (the log/stable store handles, the FSM state and responses).
* `cfgOk`, `cfgVal`, `cfgAtIs`, `cfgOpt` (stage 4; stage 3: `cfgIs`, the bootstrap configuration):
  the `Config` and the `Configuration` values (a valid configuration; the configuration entry at an
  index of a log; the latest configuration cell's);
* the cells (`termCell`, `cidxCell`, `stateCell`, `appliedCell`, ...), the crash invariant
  (hraft_robust L0: `srvDurInv`, which replaces `logCell` and `snapCell`), the locks
  (`lastLockInv`, `rwLock`), the routines group (`rgOk`);
* futures: `deferResp`/`deferDone` (the responder side of a `deferError`), `futQ` (what a
  client's future answers), `applyP` (a future on `applyCh`), `futResp` (a dispatched future),
  `futureOwn`/`futDone`/`futResponse` (the client's side);
* the FSM batch channel: `fsmBatchP`, `fsmP`, `batchEnd`, `fsmProd` (the producer's state);
* observers: `obsArg`, `filterOk`, `obsOk`;
* `isRaft` (sealed, persistent), `mainOwn`, `leaderStateAny`, `leaderOwn`, `commitInv`,
  `isCommitment`, `replMain`, `replOwn`.

Elimination laws are in `core/Laws.lean`.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.iface.Net
public import Hraft.Proof.github_com.hashicorp.raft.iface.FSM
public import Hraft.Proof.github_com.hashicorp.raft.iface.Img
public import Hraft.Proof.github_com.hashicorp.raft.iface.StoresH
public import Hraft.Proof.github_com.hashicorp.raft.gprot.Ops
public import Hraft.Proof.github_com.hashicorp.raft.gprot.Cfg
public import Hraft.Proof.github_com.hashicorp.raft.gprot.AeBounds
public import Perennial.Golang.Theory.Chan.Idioms.Spsc
public import Perennial.Proof.sync.RWMutexThreads
public import Perennial.Proof.sync.WaitGroupDefs
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Proof.TokSet
public import Perennial.Proof.ThreadPool
public import Hraft.Proof.github_com.hashicorp.raft.Threads.QPool
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.DGhostVar

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft

open proto gprot

/-! ## Ghost names and the per-server context -/

/-- The ghost names of one server's raft-local ghost state. -/
structure RNames where
  /-- `ghostVar (Nat × Nat)`: `lastLogIndex/Term` (`lastLock` ½, main goroutine ½). -/
  lastLog : GName
  /-- (hraft_robust, R5 Q8) `dghostVar (Option (w64 × w64 × w64 × w64))`: `lastLock`'s fields pinned
  during `NewRaft` (`some`, ½ the lock's invariant, ½ `NewRaft`); then `none`, discarded (in `raftCells`). -/
  llb : GName
  /-- (hraft_robust, R5b) The FSM's position at the start of the generation (the restored snapshot's
  index, `0` for a fresh server): batch `0` of `fsmMutateCh` starts there. -/
  fsm0 : Nat
  /-- the FSM batch channel `fsmMutateCh` (SPSC: main goroutine → FSM goroutine). -/
  fsmCh : SpscNames
  /-- `ghostMap Nat Nat` (persistent elements): batch `n` of `fsmMutateCh` ends at index `k`. -/
  batch : GName
  /-- (stage 2) `ghostMap (Loc × SID) Unit`: the vote tokens of registered verify futures (one per
  future and voter, exclusive; authority held by the main goroutine). -/
  vtok : GName
  /-- (stage 2) `ghostMap Loc (Nat × Snap)` with persistent elements: each registered verify
  future's registration (its leader's term and the registration snapshot, `vregIs`). -/
  vreg : GName
  /-- (stage 2) `ghostMap Loc Unit`: the registered verify futures not yet received back from
  `vote` (`backTok`, exclusive: it travels with the voted future; authority: main goroutine). -/
  vlive : GName
  /-- (stage 2) `ghostMap Loc Unit`: the registered futures in the leader's notify set (`nmTok`,
  held by its entries; authority: main goroutine). -/
  vnm : GName
  /-- (#68 H2b, helper lc) `ghostVar Bool`: **a role change's observation is in progress** (`true`: ½ in the
  `state` cell's `cellObs`, ½ held by that `setState` until its end; `false`: whole in the cell, with the client's
  `ready`). -/
  ob : GName
  /-- (#68 H2b, helper hk: X1, design G) `ghostVar Bool`: **the mirror of `candidateFromLeadershipTransfer`** (½ in
  `cftCell`, ½ the main goroutine's, `cftH`), so that the main goroutine knows the flag's value at `runCandidate`'s
  read from its own bookkeeping (`mainOwnP`: a set flag comes with the TimeoutNow token at `true`). -/
  cft : GName

/-- (hraft_robust L0, R1 §1.3) **The ghost names of one generation's crash state**, allocated
before the generation runs (`raft_arm`, at boot: the crash wand is built before `NewRaft`), so that
`srvDurInv` (and hence `isRaft`) can name them. (The names `applied`, `comp` and `pend` moved here
from `RNames`, since `durBody` mentions them.)
* `sv`, `st`: `ghostVar (SState × Option TermPend × Option DiscPend)`, `ghostVar StableAbs`: the main
  goroutine's views of its protocol state (with the pending term step and discard, `srvVP`; none
  outside those phases, `srvV`) and of the stable store's contents with the log store's staged commit
  index (`stV`, `stVS`: `ghostVar (StableAbs × w64)`; ½ each, the other ½ in `durBody`);
* `tv`, `cv`: `ghostVar Nat`: the `currentTerm` and `commitIndex` atomics' views (`termV`,
  `cidxV`; ½ in `termCell`/`cidxCell`, ½ in `durBody`);
* `applied`: `mono_nat`, the `lastApplied` cell's value (authority: cell ½, main goroutine ½; lower
  bounds `applLb`);
* `comp`: `mono_nat`, the compaction frontier (authority: ½ the main goroutine's, ½ `durBody`'s, at
  `X.c`, so a compaction's `compLb x` bounds `x ≤ X.c`, below a pending discard's index: R4b Q4);
* `pend`: `ghostVar (Option (Nat × Nat × GoString))`, the install pending between the install's
  `sink.Close()` and the restore's answer (½ `durBody`, ½ the main goroutine, lent to the restore);
* `tok`: the crash token of `srvDurInv` (`srvCrashTok`, `ghostVar tok 1 ()`, held by the crash
  wand). -/
structure DurNames where
  sv : GName
  st : GName
  tv : GName
  cv : GName
  applied : GName
  comp : GName
  pend : GName
  tok : GName
  /-- (hraft_robust, R2 req. 2) `ghostVar (Option Pend)`: the main goroutine's pending write (`none`
  between writes; `some p` from a write's start to its commit, ½ lent in its window `winRes`). -/
  pw : GName
  /-- (hraft_robust, R5 Q0) `dghostVar (Option (LogAbs × SnapLatest))`: the boot pin. From the arm to the
  end of `NewRaft`, `some (A, lat)` (½ `durBody`, ½ `NewRaft`): the stores' state the restore reads is the
  arm-time one; then `none`, discarded (`bootOver`, in `srvDurInv`). -/
  boot : GName
  /-- (hraft_robust, R4b) `mono_nat`: the latest snapshot's index (`latIdxD`; authority in `durBody`,
  lower bounds `latLb`: a closed own snapshot's index, which its compaction then lends). -/
  lat : GName
  /-- (hraft_robust lo) `mono_nat`: the log store's lower bound `lo` (`durBody`'s `X.lo`; authority in
  `durBody`, lower bounds `loLb`: a compaction's exact `FirstIndex`, read before its `DeleteRange`). -/
  lo : GName
  /-- (#68 H2 R6) `ghostVar w32`: **the role**, the `state` cell's value (cell ½, main goroutine ½; the main
  goroutine lends a quarter, `roleW`, to its write windows and to the observers of a role change). A crash-state
  name (not `RNames`): the stores' window families (`logWin`, `stWin`) carry it and name only `rc.dur`. -/
  role : GName
  /-- (#68 H2b, helper ci) `mono_nat`: **the commit index**, the `commitIndex` cell's value (authority in
  `cidxCell`; lower bounds `cidxLb`, which `setCommitIndex` gives and `CommitIndex()` reads under). A crash-state
  name: the client names it before `NewRaft` (`isFSM`'s `Apply` row hands an apply's index as one). -/
  ci : GName
  /-- (#68 H2b, helper lc) `mono_nat`: **an observer is registered** (`1`; `0` before). Its authority is the
  observers map's (`observersP`, at `regN mv`), so a lower bound `obsRegW` (what `RegisterObserver` gives) means the
  map is not empty, and `Raft.observe` calls a filter. A crash-state name: the client's role law names it. -/
  reg : GName

/-- One server's context: its ghost names and the client predicates fixed at `NewRaft`. -/
structure RCtx [GooseExts] (GF : BundledGFunctors) where
  /-- the log store's handle (`isLogStore _ ownL`; stage 3: over a partial map, `LogAbs`) -/
  ownL : LogAbs → IProp GF
  /-- (stage 3) the snapshot store's handle (`isSnapStore _ ownSS`) -/
  ownSS : SnapLatest → IProp GF
  /-- (stage 3) the meaning of a snapshot's bytes (`isFSM`; the same at every server) -/
  snapP : Nat → List w8 → IProp GF
  /-- the stable store's handle (`isStableStore _ ownS`) -/
  ownS : StableAbs → IProp GF
  /-- the FSM's state, by the index of the last applied command (`isFSM`) -/
  fsmOwn : Nat → IProp GF
  /-- the meaning of a command's response (`isFSM`) -/
  respP : Nat → GoInterface → IProp GF
  names : RNames
  /-- (hraft_robust L0) this generation's crash-state names (`srvDurInv`) -/
  dur : DurNames
  /-- (hraft_robust lo) the log store's `FirstIndex` is exact (`isLogStoreFirst`, `isRaft` keeps it):
  then every stored key is at least `lo` (`logOk`). `false` (the default) for a store without it
  (`InmemStore`, the nocrash kit). -/
  fx : Bool := false
  /-- (#68 H2 R3) the configuration's `PreVoteDisabled` (`NewRaft`'s premise; `raftImm` holds the field): the client
  knows from it when raft starts an election without a pre-election (`electWhy`). -/
  pvd : Bool := false
  /-- (#68 H2b) the client's hooks (`iface/Hooks.lean`: the annotations its transport adds to
  messages, the fields of the election and commit hooks); `RaftHooks.trivial` for a client that
  watches nothing (the kits). The same at every server of a deployment. -/
  hk : RaftHooks GF

/-! ## Namespaces -/

def raftN : Namespace := nroot.@"raft"
def termN : Namespace := raftN.@"term"
def cidxN : Namespace := raftN.@"cidx"
def logN : Namespace := raftN.@"log"
def snapN : Namespace := raftN.@"snap"
/-- (hraft_robust L0) `srvDurInv`'s namespace (replaces `logN`'s and `snapN`'s cells). -/
def durN : Namespace := raftN.@"dur"
def stateN : Namespace := raftN.@"state"
def appliedN : Namespace := raftN.@"applied"
def cftN : Namespace := raftN.@"cft"
def ltipN : Namespace := raftN.@"ltip"
def nextIdxN : Namespace := raftN.@"nextIndex"
def stopN : Namespace := raftN.@"stop"
def rgN : Namespace := raftN.@"rg"
def leaderLockN : Namespace := raftN.@"leaderLock"
def lastContactLockN : Namespace := raftN.@"lastContactLock"
def observersLockN : Namespace := raftN.@"observersLock"
def peerLockN : Namespace := raftN.@"peerLock"
def replContactLockN : Namespace := raftN.@"replContactLock"

/-! ## Pure data: configurations -/

section pure
variable [GooseExts]

-- (stage 3) `le64`, `encodeServers`, `srvsOk` moved to `iface/Net.lean` (the install request
-- carries the encoded bootstrap configuration).

/-- The genesis entry of the bootstrap servers `ss`. -/
def genesisOf (ss : List Server) : Entry := ⟨1, kConfig, encodeServers ss⟩

/-- (stage 4) The IDs of the servers of the latest configuration entry of `L` (a configuration over the
servers `S`; `[]` without one): the
replication goroutines a leader with log `L` runs (`startStopReplication`, with its own ID left
out). -/
def cfgIdsOf (S : List SID) (L : RLog) : List SID :=
  match ent L (lastCfgIdx L) with
  | some e => srvIds (cfgServers S e.data)
  | none => []

/-- The Raft state values. -/
def stFollower : w32 := W32 0
def stCandidate : w32 := W32 1
def stLeader : w32 := W32 2

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- The `Config` the server runs with (what `ValidateConfig` accepts, and the choices of the
verified scope): protocol version 3, local id `i`, no notify channel, no batched apply channel,
(#68 H2 R7) pre-vote on or off, startup not skipped, (hraft_robust) any `RestoreCommittedLogs`, no snapshot restore at start,
`1 ≤ MaxAppendEntries ≤ 64`, timeouts as `ValidateConfig` wants. (Stage 3: any
`SnapshotThreshold` and `TrailingLogs`: servers snapshot and compact.) (Stage 4) A removed server keeps
running (`ShutdownOnRemove` off: a leader removed from the configuration steps down to `Follower`). -/
def cfgOk (c : Config) (i : SID) : Prop :=
  c.ProtocolVersion' = W64 3 ∧ c.LocalID' = i ∧ i ≠ [] ∧ c.NotifyCh' = chan.nil ∧
  c.BatchApplyCh' = false ∧ c.skipStartup' = false ∧
  c.NoSnapshotRestoreOnStart' = false ∧
  1 ≤ uint.nat c.MaxAppendEntries' ∧ uint.nat c.MaxAppendEntries' ≤ 64 ∧
  5000000 ≤ sint.Z c.HeartbeatTimeout' ∧ sint.Z c.HeartbeatTimeout' ≤ sint.Z c.ElectionTimeout' ∧
  1000000 ≤ sint.Z c.CommitTimeout' ∧ 5000000 ≤ sint.Z c.SnapshotInterval' ∧
  5000000 ≤ sint.Z c.LeaderLeaseTimeout' ∧
  sint.Z c.LeaderLeaseTimeout' ≤ sint.Z c.HeartbeatTimeout' ∧
  sint.Z c.ElectionTimeout' < 2 ^ 61 ∧ sint.Z c.HeartbeatTimeout' < 2 ^ 61 ∧
  sint.Z c.CommitTimeout' < 2 ^ 61 ∧ sint.Z c.SnapshotInterval' < 2 ^ 61 ∧
  c.ShutdownOnRemove' = false

/-- (stage 4; stage 3: `cfgIs γ c`, the bootstrap configuration) **The `Configuration` value `c` is the
valid configuration `ss`** of protocol `γ` (`srvsOk`; its servers' slice read-only). -/
def cfgVal (γ : GNames) (c : Configuration) (ss : List Server) : IProp GF :=
  iprop(c.Servers' ↦*□ ss ∗ ⌜srvsOk γ ss⌝)

instance cfgVal_persistent γ c ss : Persistent (cfgVal (GF := GF) γ c ss) := by
  unfold cfgVal; infer_instance

/-- (stage 4) **`c` is the configuration at index `p` of the log `L`** (persistent): `p = 0` and `c` has
no servers (a log without a configuration entry: a non-member's), or the configuration entry at
`p ≥ 1` of `L` encodes the valid configuration of `c` (`DecodeConfiguration` of its data). What the
main goroutine's `configurations` hold (`mainOwnAt`). -/
def cfgAtIs (γ : GNames) (L : RLog) (p : Nat) (c : Configuration) : IProp GF :=
  iprop((⌜p = 0⌝ ∗ c.Servers' ↦*□ ([] : List Server)) ∨
    ∃ (ss : List Server) (e : Entry), cfgVal γ c ss ∗
      ⌜1 ≤ p ∧ ent L p = some e ∧ e.kind = kConfig ∧ e.data = encodeServers ss⌝)

instance cfgAtIs_persistent γ L p c : Persistent (cfgAtIs (GF := GF) γ L p c) := by
  unfold cfgAtIs; infer_instance

/-- (stage 4) The configuration `c` has no servers or is a valid one (persistent): the latest
configuration cell's value (a non-member's is empty until it learns one), `GetConfiguration`'s. -/
def cfgOpt (γ : GNames) (c : Configuration) : IProp GF :=
  iprop(∃ ss : List Server, c.Servers' ↦*□ ss ∗ ⌜ss = [] ∨ srvsOk γ ss⌝)

instance cfgOpt_persistent γ c : Persistent (cfgOpt (GF := GF) γ c) := by
  unfold cfgOpt; infer_instance

/-- `DefaultConfig()`'s value. -/
def defaultConfig : Config :=
  Config.mk (W64 3) (W64 1000000000) (W64 1000000000) (W64 50000000) (W64 64) false true
    (W64 10240) (W64 120000000000) (W64 8192) (W64 500000000) [] chan.nil false false false false
    false

/-- The `RaftState` value `Leader` as an observation's `Data`. -/
def leaderObs : GoInterface := interface.mkOk RaftState.ty #stLeader

/-- An `atomic.Value` read-only forever is persistent. -/
instance ownValue_discard_persistent (u : Loc) (x : GoInterface) :
    Persistent (sync.atomic.ownValue (GF := GF) u DFrac.discard x) := by
  rw [sync.atomic.ownValue_unseal]; unfold sync.atomic.ownValueDef; infer_instance

/-! ## Cells (atomics with invariants) -/

/-- (hraft_robust L0) **The main goroutine's view of its protocol state** `s` (½; `durBody` holds the
other half, at the crash state's `X.s`). Replaces `srvOwn` in `mainOwnAt`: `srvOwn` itself lives in
`srvDurInv`, which survives a crash. -/
def srvV (rc : RCtx GF) (s : SState) : IProp GF :=
  ghostVar rc.dur.sv (1 : Qp).half (s, (none : Option TermPend), (none : Option DiscPend))

/-- (hraft_robust L0) The main goroutine's view inside a pending phase: its state `s`, with the term
step `tp` (`setCurrentTerm`, between `SetUint64` and the atomic store) and the discard `dp` (an install,
between its sink's `Close` and its log discard) pending. `srvV rc s` is `srvVP rc s none none`. -/
def srvVP (rc : RCtx GF) (s : SState) (tp : Option TermPend) (dp : Option DiscPend) : IProp GF :=
  ghostVar rc.dur.sv (1 : Qp).half (s, tp, dp)

/-- (hraft_robust L0) The main goroutine's view of the stable store's contents (½; the other half in
`durBody`). Replaces `rc.ownS` in `mainOwnAt`. -/
def stV (rc : RCtx GF) (D : StableAbs) : IProp GF :=
  iprop(∃ g : w64, ghostVar rc.dur.st (1 : Qp).half (D, g))

/-- (hraft_robust L0, R4b Q1) `stV` with the log store's staged commit index `g` (`LogAbs.staged`):
only the main goroutine stages (`StageCommitIndex`), so its view pins it; a `StoreLogs` writes it
(`ci := staged`), whose atomic update must then show it durable (`durBody`'s `ci ≤ dur`). -/
def stVS (rc : RCtx GF) (D : StableAbs) (g : w64) : IProp GF := ghostVar rc.dur.st (1 : Qp).half (D, g)

/-- (hraft_robust L0) The `currentTerm` atomic's view of the protocol's term (½; the other half in
`durBody`, at `X.s.term`, where `termCouple` lives). -/
def termV (rc : RCtx GF) (t : Nat) : IProp GF := ghostVar rc.dur.tv (1 : Qp).half t

/-- (hraft_robust L0) The `commitIndex` atomic's view of the protocol's `cidx` (½; the other half in
`durBody`, at `X.s.cidx`, where `cidxCouple` lives). -/
def cidxV (rc : RCtx GF) (c : Nat) : IProp GF := ghostVar rc.dur.cv (1 : Qp).half c

/-- The `currentTerm` atomic, coupled with the protocol's term of `i` (hraft_robust L0: through the
view `termV`; `termCouple` is in `srvDurInv`). -/
def termCell (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  inv termN iprop(∃ t : w64,
    r.[Raft, go!"raftState"].[raftState, go!"currentTerm"] ↦ t ∗ termV rc (uint.nat t))

/-- (#68 hook R4) **The justification of a match index** `m ≠ 0` of voter `j` in the commitment of the
leader `i` of `T`: `i`'s own acknowledgement (its log in `T`, `dispatchLogs`); `j`'s acknowledgement of
`llog T [1..m]` in `T` with the client's annotation of `j`'s success response to `i`'s AppendEntries of
`T` ending at `m` (`respAnn`'s `hk.net.resp`, R2); or (stage 3) a valid install of `T` with commit index
`m` (`sendLatestSnapshot`) with the annotation of `j`'s success response to `i`'s InstallSnapshot ((#68 H2b, helper
mx) only with the hook `noSnap` off: a snapshot was sent). -/
def matchJ (γ : GNames) (rc : RCtx GF) (i j : SID) (T m : Nat) : IProp GF :=
  iprop((⌜j = i⌝ ∗ ackIs γ j T m) ∨
    (ackIs γ j T m ∗ ∃ (prev pt : Nat) (ents : RLog) (lci rt : Nat), ⌜m = prev + ents.length⌝ ∗
      rc.hk.net.resp j (.ae i T prev pt ents lci) true rt) ∨
    (⌜rc.hk.noSnap = false⌝ ∗ lciOk γ T m ∗ ∃ st rt : Nat, rc.hk.net.resp j (.is i T m st) true rt))

instance matchJ_persistent γ rc i j T m : Persistent (matchJ (GF := GF) γ rc i j T m) := by
  unfold matchJ; infer_instance

/-- (#68 R4) **A leader commit's quorum** (persistent): `c` is covered, in the commitment of the leader `i`
of `T`, by a quorum `Q` of the voters of a configuration entry at `p` of `llog T`, each with a justified
match index (`matchJ`) of at least `c` (the binding's `LedCommit`: `IsQuorum(Acked(i, T, c))`). -/
def ledCommit (γ : GNames) (rc : RCtx GF) (i : SID) (T c : Nat) : IProp GF :=
  iprop(∃ (p : Nat) (e : Entry) (Q : List SID), llogIdx γ T p e ∗
    ⌜e.kind = kConfig ∧ isQuorumOf (γ.cv e.data) Q⌝ ∗
    [∗list] j ∈ Q, ∃ m : Nat, ⌜c ≤ m⌝ ∗ matchJ γ rc i j T m)

instance ledCommit_persistent γ rc i T c : Persistent (ledCommit (GF := GF) γ rc i T c) := by
  unfold ledCommit; infer_instance

/-- (#68 R4) **A leader commit**, the leader case of `cidxWhy`: `c`, set by `i` as the leader of `T`, is past
the election-time log (`len0`), covered by a recorded commit of `T`, with its quorum (`ledCommit`), and
(#68 H2b, helper rb: sd's finding 2) the snapshot of its setting (`i` in `T`, `c` within its durable prefix),
which makes it an own leader commit for any later term (`gprot.lcW`, `cidxLead_lci`). -/
def cidxLead (γ : GNames) (rc : RCtx GF) (i : SID) (c T : Nat) : IProp GF :=
  iprop(∃ n0 : Nat, leaderIs γ T i ∗ len0Is γ T n0 ∗ ⌜n0 < c⌝ ∗
    (∃ k p, ⌜c ≤ k⌝ ∗ commitIs γ T k p) ∗ ledCommit γ rc i T c ∗
    (∃ s : Snap, histLb γ s ∗ ⌜s.term i = T ∧ c ≤ s.dur i⌝))

instance cidxLead_persistent γ rc i c T : Persistent (cidxLead (GF := GF) γ rc i c T) := by
  unfold cidxLead; infer_instance

/-- (#68 H2b, helper rb) **sd's finding 2, raft's side**: a leader commit `c` of `i` at `T' ≤ T`, when another
server `src` leads `T` and `i` answers its AppendEntries (with the hook `noSnap`, its `aePrev`): if the
request's commit index covers `c`, so does its last index (the binding's `LateCommit` needs `lci < c`
otherwise). -/
theorem cidxLead_lci [ReceiptBoundLe GF (2 ^ 62)] (γ : GNames) (rc : RCtx GF) (i src : SID) (T T' c prev : Nat) (ents : RLog) (lci : Nat)
    (hT : T' ≤ T) (hne : src ≠ i) :
    cidxLead (GF := GF) γ rc i c T' ∗ leaderIs γ T src ∗ aePrev γ true i T prev ents lci ⊢
      |={↑gprotN}=> ⌜c ≤ lci → c ≤ prev + ents.length⌝ := by
  unfold cidxLead
  iintro ⟨⟨%n0, #Hl', -, -, ⟨%k, %p, %hk, #Hc⟩, -, ⟨%s, #Hs, %hs⟩⟩, #Hl, #Hp⟩
  ihave #Hw := gprot.lead_lcW γ i src T T' c k p s hT hne ⟨hs.1, hs.2, hk⟩ $$ [Hl' Hl Hs Hc]
  · iframe #
  iapply aePrev_lcW γ i T prev ents lci c $$ [Hp Hw]
  iframe #

/-- (#68 R4) **Why a commit index** `c > 0` of server `i` is one: a leader commit, by `i` as the leader of
`T`, past the election-time log (`len0`), covered by a recorded commit of `T`, with its quorum (`ledCommit`);
a follower commit, set while handling a valid `AppendEntries` of `T` (`i`'s term at least `T`), at most the
request's commit index and its last index, (#68 H2b, helper rx: sd's finding 1) `i`'s acknowledgement of the
request already made (`ackIs`, fired before the commit index is set), (helper hc: FC1) and its success answer's
`done` already made, on the delivery's response channel `γc` (`respLaw`, called before the commit index is set); or a commit index restored at boot (the
client's `boot`). -/
def cidxWhy (γ : GNames) (rc : RCtx GF) (i : SID) (c : Nat) : IProp GF :=
  iprop((∃ T : Nat, cidxLead γ rc i c T) ∨
    (∃ (T prev pt : Nat) (ents : List Entry) (lci : Nat) (snd : SID) (γc : SpscNames), aeValid γ T prev pt ents lci ∗
      termLb γ i T ∗ rc.hk.net.fseen i (.ae snd T prev pt ents lci) ∗
      rc.hk.net.done i (.ae snd T prev pt ents lci) γc true T ∗ ackIs γ i T (prev + ents.length) ∗
      ⌜c ≤ lci ∧ c ≤ prev + ents.length⌝) ∨
    rc.hk.commit.boot c)

instance cidxWhy_persistent γ rc i c : Persistent (cidxWhy (GF := GF) γ rc i c) := by
  unfold cidxWhy; infer_instance

/-- (#68 R4) **The provenance of a commit index** `c` of server `i` (persistent; the `commitIndex` cell keeps
it for its value): `0`, or (#68 H2b, helper rx: sd's `durLb`) within `i`'s durable prefix (`durLb`) and one
of `cidxWhy`'s. -/
def cidxProv (γ : GNames) (rc : RCtx GF) (i : SID) (c : Nat) : IProp GF :=
  iprop(⌜c = 0⌝ ∨ durLb γ i c ∗ cidxWhy γ rc i c)

instance cidxProv_persistent γ rc i c : Persistent (cidxProv (GF := GF) γ rc i c) := by
  unfold cidxProv; infer_instance

/-- (#68 H2b, helper mx) **A follower commit** (`cidxWhy`'s second case, named). -/
def cidxFol (γ : GNames) (rc : RCtx GF) (i : SID) (c : Nat) : IProp GF :=
  iprop(∃ (T prev pt : Nat) (ents : List Entry) (lci : Nat) (snd : SID) (γc : SpscNames), aeValid γ T prev pt ents lci ∗
    termLb γ i T ∗ rc.hk.net.fseen i (.ae snd T prev pt ents lci) ∗
    rc.hk.net.done i (.ae snd T prev pt ents lci) γc true T ∗ ackIs γ i T (prev + ents.length) ∗
    ⌜c ≤ lci ∧ c ≤ prev + ents.length⌝)

instance cidxFol_persistent γ rc i c : Persistent (cidxFol (GF := GF) γ rc i c) := by
  unfold cidxFol; infer_instance

/-- (#68 H2b, helper fo) **A follower commit learnt from a request of term `Tf`** (`cidxFol` with the request's term
named). -/
def cidxFolAt (γ : GNames) (rc : RCtx GF) (i : SID) (Tf c : Nat) : IProp GF :=
  iprop(∃ (prev pt : Nat) (ents : List Entry) (lci : Nat) (snd : SID) (γc : SpscNames), aeValid γ Tf prev pt ents lci ∗
    termLb γ i Tf ∗ rc.hk.net.fseen i (.ae snd Tf prev pt ents lci) ∗
    rc.hk.net.done i (.ae snd Tf prev pt ents lci) γc true Tf ∗ ackIs γ i Tf (prev + ents.length) ∗
    ⌜c ≤ lci ∧ c ≤ prev + ents.length⌝)

instance cidxFolAt_persistent γ rc i Tf c : Persistent (cidxFolAt (GF := GF) γ rc i Tf c) := by
  unfold cidxFolAt; infer_instance

/-- (#68 H2b, helper mx) **A commit index's provenance at a send of term `T`** (persistent): `cidxProv`, with a
leader commit's term at most `T` (`replicateTo` reads the commit index before its term check, which finds `T`; a
leader commit's `leaderIs` is a lower bound of the term, `leaderIs_termLb`), and (helper fo) a follower commit's
request's term at most `T` (its `termLb`, the same read). What raft's transport contract gives
an AppendEntries of `T` (`isTransport`'s `lciP T lci`). -/
def cidxProvLe (γ : GNames) (rc : RCtx GF) (i : SID) (T c : Nat) : IProp GF :=
  iprop(⌜c = 0⌝ ∨ durLb γ i c ∗ ((∃ T' : Nat, ⌜T' ≤ T⌝ ∗ cidxLead γ rc i c T') ∨
    (∃ Tf : Nat, ⌜Tf ≤ T⌝ ∗ cidxFolAt γ rc i Tf c) ∨ rc.hk.commit.boot c))

instance cidxProvLe_persistent γ rc i T c : Persistent (cidxProvLe (GF := GF) γ rc i T c) := by
  unfold cidxProvLe; infer_instance

/-- (#68 H2b, helper mx) `cidxProvLe` forgets the bound. -/
theorem cidxProvLe_prov (γ : GNames) (rc : RCtx GF) (i : SID) (T c : Nat) :
    cidxProvLe (GF := GF) γ rc i T c ⊢ cidxProv γ rc i c := by
  unfold cidxProvLe cidxProv cidxWhy cidxFolAt
  iintro #H
  icases H with (%h | ⟨#Hd, (⟨%T', -, #Hl⟩ | ⟨%Tf, -, #Hf⟩ | #Hb)⟩)
  · ileft; ipureintro; exact h
  · iright; iframe Hd; ileft; iexists T'; iexact Hl
  · iright; iframe Hd; iright; ileft; iexists Tf; iexact Hf
  · iright; iframe Hd; iright; iright; iexact Hb

/-- (#68 H2b, helper mx) **The bound of a provenance, from a term read**: from `cidxProv` and a term lower bound `T`,
a lower bound `t0 ≥ T` of `i`'s term such that a term read of `T` (at least `t0`) bounds the provenance by `T`. -/
theorem cidxProv_bound (E : CoPset) (hE : ↑gprotN ⊆ E) (γ : GNames) (rc : RCtx GF) (i : SID) (T c : Nat) :
    gprot.Inv γ ∗ termLb γ i T ∗ cidxProv (GF := GF) γ rc i c ⊢
      |={E}=> ∃ t0 : Nat, termLb γ i t0 ∗ ⌜T ≤ t0⌝ ∗ □ (⌜t0 ≤ T⌝ -∗ cidxProvLe γ rc i T c) := by
  iintro ⟨#Hg, #Ht, #H⟩
  unfold cidxProv cidxWhy
  icases H with (%h | ⟨#Hd, (⟨%T', #Hl⟩ | #Hf | #Hb)⟩)
  · iexists T; imodintro; iframe Ht
    isplitr; · ipureintro; omega
    imodintro; iintro -; unfold cidxProvLe; ileft; ipureintro; exact h
  · ihave #Hl' := Hl
    iunfold cidxLead at Hl'
    icases Hl' with ⟨%n0, #HlT, -⟩
    imod gprot.leaderIs_termLb γ E hE T' i $$ [Hg HlT] with #Ht'
    · iframe Hg HlT
    by_cases hT : T' ≤ T
    · iexists T; imodintro; iframe Ht
      isplitr; · ipureintro; omega
      imodintro; iintro -; unfold cidxProvLe; iright; iframe Hd; ileft; iexists T'; iframe Hl; ipureintro; exact hT
    · iexists T'; imodintro; iframe Ht'
      isplitr; · ipureintro; omega
      imodintro; iintro %h; exact absurd h hT
  · icases Hf with ⟨%Tf, %prev, %pt, %ents, %lci, %snd, %γc, #Hv, #HtF, #Hs, #Hdn, #Ha, %hc⟩
    by_cases hT : Tf ≤ T
    · iexists T; imodintro; iframe Ht
      isplitr; · ipureintro; omega
      imodintro; iintro -; unfold cidxProvLe cidxFolAt; iright; iframe Hd; iright; ileft
      iexists Tf; isplitr; · ipureintro; exact hT
      iexists prev, pt, ents, lci, snd, γc; iframe Hv HtF Hs Hdn Ha; ipureintro; exact hc
    · iexists Tf; imodintro; iframe HtF
      isplitr; · ipureintro; omega
      imodintro; iintro %h; exact absurd h hT
  · iexists T; imodintro; iframe Ht
    isplitr; · ipureintro; omega
    imodintro; iintro -; unfold cidxProvLe; iright; iframe Hd; iright; iright; iexact Hb

/-- (#68 H2b, helper rx) A commit index's provenance from its reason and its durability. -/
theorem cidxProv_intro (γ : GNames) (rc : RCtx GF) (i : SID) (c : Nat) :
    (⌜c = 0⌝ ∨ cidxWhy γ rc i c) ∗ durLb γ i c ⊢ cidxProv γ rc i c := by
  unfold cidxProv
  iintro ⟨#H, #Hd⟩
  icases H with (%h | #H)
  · ileft; ipureintro; exact h
  · iright; isplitr
    · iexact Hd
    · iexact H

/-- (#68 H2b, helper ci) **`c` is within a publication of `T`** (persistent): what `mainOwnAt`'s leader arm keeps of a
commit index past the election part, so the commit step (whose commitment's index is at least every publication of
`T`, `leaderCm`) does not decrease it. -/
def pubLe (γ : GNames) (T c : Nat) : IProp GF := iprop(∃ k : Nat, pubIs γ T k ∗ ⌜c ≤ k⌝)

instance pubLe_persistent γ T c : Persistent (pubLe (GF := GF) γ T c) := by
  unfold pubLe; infer_instance

/-- (#68 H2b, helper ci) **The commit index is at least `k`** (persistent): a lower bound of the `commitIndex`
cell's value, which only grows (`rc.dur.ci`'s `mono_nat`, authority in `cidxCell`). -/
abbrev cidxLb (rc : RCtx GF) : Nat → IProp GF := monoNatLbOwn rc.dur.ci

instance cidxLb_persistent rc k : Persistent (cidxLb (GF := GF) rc k) := by
  unfold cidxLb; infer_instance

theorem cidxLb_le (rc : RCtx GF) (k k' : Nat) (h : k' ≤ k) : cidxLb (GF := GF) rc k ⊢ cidxLb rc k' := by
  unfold cidxLb; iintro H; iapply monoNatLbOwn_le k' h $$ H

/-- The `commitIndex` atomic, coupled with the protocol's `cidx` of `i` (hraft_robust L0: through the
view `cidxV`; `cidxCouple` is in `srvDurInv`); (#68 R4) with its value's provenance (`cidxProv`); (#68 H2b,
helper ci) with the authority of its monotone ghost (`cidxLb`). -/
def cidxCell (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  inv cidxN iprop(∃ c : w64,
    r.[Raft, go!"raftState"].[raftState, go!"commitIndex"] ↦ c ∗ cidxV rc (uint.nat c) ∗
    cidxProv γ rc i (uint.nat c) ∗ monoNatAuthOwn rc.dur.ci 1 (uint.nat c))

/-- (stage 3) The compaction frontier is at least `c` (persistent). -/
def compLb (rc : RCtx GF) (c : Nat) : IProp GF := monoNatLbOwn rc.dur.comp c

instance compLb_persistent rc c : Persistent (compLb (GF := GF) rc c) := by
  unfold compLb; infer_instance

-- (hraft_robust L0) `logCell` (the log store's coupling invariant) is gone: its body is
-- `durBody`'s (`logOk`), in `srvDurInv`; the leader's pending appends (`ps`, `logPend`) are gone with
-- it (`leaderAppend*` fire at `StoreLogs`' commit point).

/-- (#68 H2b, helper lc) **The `state` cell's observation state**: settled (the client's `ready`: no role change
awaiting its observers; the flag `ob` whole at `false`), or a role change's observation in progress (`ob` ½ at
`true`, its other half that `setState`'s), which holds a quarter of the role (`roleW`) the main goroutine put there
at the change and takes back at the end of `setState`. So at the next change, the main goroutine holding its whole
half, the cell is settled (the quarter would exceed the role), and at a `setState`'s end, holding `ob` ½ at `true`,
it is in progress. -/
def cellObs (rc : RCtx GF) (i : SID) (st : w32) : IProp GF :=
  iprop((rc.hk.elect.ready i ∗ ghostVar rc.names.ob 1 false) ∨
    (ghostVar rc.dur.role (1 : Qp).half.half st ∗ ghostVar rc.names.ob (1 : Qp).half true))

/-- The `state` atomic (the main goroutine holds the other half of the ghost variable; (#68 H2b, helper lc) the cell
a quarter, the crash state's `tvOwn` the last); (#68 H2b, helper rx)
with the client's mirror of the role (`rc.hk.elect.role i`) at the cell's value. -/
def stateCell (r : Loc) (rc : RCtx GF) (i : SID) : IProp GF :=
  inv stateN iprop(∃ st : w32,
    r.[Raft, go!"raftState"].[raftState, go!"state"] ↦ st ∗
    ghostVar rc.dur.role (1 : Qp).half.half st ∗ rc.hk.elect.role i st ∗
    ⌜st = stFollower ∨ st = stCandidate ∨ st = stLeader⌝ ∗ cellObs rc i st)

/-- The `lastApplied` atomic (the main goroutine holds the other half of the authority). -/
def appliedCell (r : Loc) (rc : RCtx GF) : IProp GF :=
  inv appliedN iprop(∃ a : w64,
    r.[Raft, go!"raftState"].[raftState, go!"lastApplied"] ↦ a ∗
    monoNatAuthOwn rc.dur.applied (1 : Qp).half (uint.nat a))

/-- (stage 3) `lastApplied` is at least `x` (persistent). -/
def applLb (rc : RCtx GF) (x : Nat) : IProp GF := monoNatLbOwn rc.dur.applied x

instance applLb_persistent rc x : Persistent (applLb (GF := GF) rc x) := by
  unfold applLb; infer_instance

/-- (stage 3) **A snapshot `(s, st)` installed while `i` followed the term `t`** (persistent): the
install was valid in `t` (`aeValid γ t s st [] s`), sent by `t`'s leader `ℓ ≠ i`, and `i` reached `t`.
A later leader `i` of `T` can send it (`gprot.snapValid_follow`). -/
def snapFollow (γ : GNames) (i : SID) (s st : Nat) : IProp GF :=
  iprop(∃ (t : Nat) (ℓ : SID), aeValid γ t s st [] s ∗ leaderIs γ t ℓ ∗ termLb γ i t ∗
    ⌜ℓ ≠ i ∧ 1 ≤ s⌝)

instance snapFollow_persistent γ i s st : Persistent (snapFollow (GF := GF) γ i s st) := by
  unfold snapFollow; infer_instance

/-- `candidateFromLeadershipTransfer` holds some bool (stage 2: `timeoutNow` stores `true`,
`runCandidate` resets it). It skips the pre-vote, sets the `RequestVote`'s `LeadershipTransfer`,
and makes a candidate *not* step down on a valid AppendEntries of its own term (`appendEntries`):
the candidate then stores entries while staying Candidate, which `appendEntries`' and
`processRPC`'s posts admit (with the term's other leader, so `runCandidate` cannot win after its
log changed). (#68 H2b, helper hk: X1, design G) With half of its mirror `γf` (`RNames.cft`; the main goroutine holds
the other half, `cftH`): the main goroutine knows the value it reads, and stores it updating the mirror. -/
def cftCell (r : Loc) (γf : GName) : IProp GF :=
  inv cftN iprop(∃ b : Bool,
    sync.atomic.ownBool (r.[Raft, go!"candidateFromLeadershipTransfer"]) (DFrac.own 1) b ∗ ghostVar γf (1 : Qp).half b)

/-- (#68 H2b, helper hk: X1) **The main goroutine's half of the transfer flag's mirror** (`cftCell`). -/
def cftH (rc : RCtx GF) (F : Bool) : IProp GF := ghostVar rc.names.cft (1 : Qp).half F

/-- `leaderState.leadershipTransferInProgress` holds some value (stage 2: the leader loop's
leadership transfer stores `1`, its goroutine `0`; readers compare it with `1`, no fact needed). -/
def ltipCell (r : Loc) : IProp GF :=
  inv ltipN iprop(∃ v : w32,
    r.[Raft, go!"leaderState"].[leaderState, go!"leadershipTransferInProgress"] ↦ v)

instance termCell_persistent r γ rc i : Persistent (termCell (GF := GF) r γ rc i) := by
  unfold termCell; infer_instance
instance cidxCell_persistent r γ rc i : Persistent (cidxCell (GF := GF) r γ rc i) := by
  unfold cidxCell; infer_instance
instance stateCell_persistent r rc i : Persistent (stateCell (GF := GF) r rc i) := by
  unfold stateCell; infer_instance
instance appliedCell_persistent r rc : Persistent (appliedCell (GF := GF) r rc) := by
  unfold appliedCell; infer_instance
instance cftCell_persistent r P : Persistent (cftCell (GF := GF) r P) := by
  unfold cftCell; infer_instance
instance ltipCell_persistent r : Persistent (ltipCell (GF := GF) r) := by
  unfold ltipCell; infer_instance

/-! ## Locks -/

/-- The `lastLock` invariant: the last log entry (with the lock's half of `γr.lastLog`); (stage 3)
the last snapshot `(si, st)` (`setLastSnapshot`: by the snapshot goroutine after its sink closed, by
the install after `setLastApplied`): none, or a committed entry (`CIdx`) at most `lastApplied`
(`applLb`), durable at `i` (the snapshot goroutine's: from the configurations answer) or installed while
`i` followed (the install's: `snapFollow`; its durable prefix reaches `si` at the install's log step,
after this store). So `si ≤ lastApplied ≤ dur ≤ |log|` for the main goroutine (`mainOwnAt`), and
`getLastEntry`/`getLastIndex` return the last log entry (review T1-1, check N1). -/
def lastLockInv (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(∃ li lt si st : w64,
    r.[Raft, go!"raftState"].[raftState, go!"lastLogIndex"] ↦ li ∗
    r.[Raft, go!"raftState"].[raftState, go!"lastLogTerm"] ↦ lt ∗
    r.[Raft, go!"raftState"].[raftState, go!"lastSnapshotIndex"] ↦ si ∗
    r.[Raft, go!"raftState"].[raftState, go!"lastSnapshotTerm"] ↦ st ∗
    ghostVar rc.names.lastLog (1 : Qp).half (uint.nat li, uint.nat lt) ∗
    (⌜si = W64 0⌝ ∨ ∃ e : Entry, CIdx γ (uint.nat si) e ∗ ⌜e.term = uint.nat st⌝ ∗
      applLb rc (uint.nat si) ∗
      (durLb γ i (uint.nat si) ∨ snapFollow γ i (uint.nat si) (uint.nat st))) ∗
    (dghostVar rc.names.llb DFrac.discard (none : Option (w64 × w64 × w64 × w64)) ∨
      dghostVar rc.names.llb (DFrac.own (1 : Qp).half) (some (li, lt, si, st))))

/-- A `sync.RWMutex` at `rw` guarding the fractional `P`: writers use the persistent guard,
readers borrow a reader token from a quarter thread pool (namespace `N`) with their quarter
thread token `rtok tid` (`HrVerify/Proof/Threads/QPool.lean`, decision D15). -/
def rwLock (N : Namespace) (rw : Loc) (P : Qp → IProp GF) : IProp GF :=
  iprop(∃ γp : GName, sync.isRWMutexGuard rw P ∗
    qpool.isQPool N γp (sync.ownRWMutex rw P))

instance rwLock_persistent N rw P : Persistent (rwLock (GF := GF) N rw P) := by
  unfold rwLock; infer_instance

/-- `leaderLock`'s resource: `leaderAddr`, `leaderID` (no facts). -/
def leaderLockP (r : Loc) (q : Qp) : IProp GF :=
  iprop(∃ (a : ServerAddress) (id : ServerID),
    r.[Raft, go!"leaderAddr"] ↦{DFrac.own q} a ∗ r.[Raft, go!"leaderID"] ↦{DFrac.own q} id)

/-- `lastContactLock`'s resource: `lastContact` (no facts). -/
def lastContactP (r : Loc) (q : Qp) : IProp GF :=
  iprop(∃ t : time.Time, r.[Raft, go!"lastContact"] ↦{DFrac.own q} t)

/-! ## The routines group -/

/-- The routines group's invariant: the `WaitGroup` counter `n` is the number of goroutines started
by `goFunc` and not done; the quarter bank `γb` (`HrVerify/Proof/Threads/QBank.lean`) holds one
quarter thread token per such goroutine (its caller's, between `Add` and the `go` statement; then
one of the goroutine's fresh slot, until its `Done`; each goroutine holds the slip for it). With
the caller's own quarter, `n + 1 ≤ 4 * (threadBound GF - 1)` (decision D15; hub request CORE-1). -/
def rgInv (γwg : sync.WaitGroupNames) (γb : GName) : IProp GF :=
  iprop(∃ n : Nat,
    sync.ownWaitGroup γwg (W32 n) ∗ sync.ownWaitGroupWaiters γwg 0 ∗ qbank γb n)

/-- The routines group `r.routinesGroup` (and the thread bound `2^28` its counter needs). -/
def rgOk (r : Loc) : IProp GF :=
  iprop(∃ (γwg : sync.WaitGroupNames) (γb : GName),
    sync.isWaitGroup (r.[Raft, go!"raftState"].[raftState, go!"routinesGroup"]) γwg (rgN.@"wg") ∗
    inv (rgN.@"inv") (rgInv γwg γb) ∗ ⌜threadBound GF ≤ 2 ^ 28⌝)

instance rgOk_persistent r : Persistent (rgOk (GF := GF) r) := by
  unfold rgOk; infer_instance

/-! ## Channels -/

/-- A channel that is never sent on and never closed (a bag with predicate `False`). -/
def deadChan (V : Type) [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] (ch : Loc) :
    IProp GF :=
  iprop(∃ γc : ChanNames, isChanBag (V := V) γc ch (fun _ => iprop(False)))

instance deadChan_persistent V [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] ch :
    Persistent (deadChan (GF := GF) V ch) := by
  unfold deadChan; infer_instance

/-- A notification channel (`chan struct{}`, a bag with no content). -/
def notifyChan (ch : Loc) : IProp GF :=
  iprop(∃ γc : ChanNames, isChanBag (V := Unit) γc ch (fun _ => iprop(True)))

instance notifyChan_persistent ch : Persistent (notifyChan (GF := GF) ch) := by
  unfold notifyChan; infer_instance

/-- (#68 H2b, helper ci) **The commit channel** of a commitment whose index's ghost is `γcm` and whose
start index is `n0 + 1`: a notification bag, each notification a lower bound `n0 + 1` of the index
(`recalculate` notifies only once the index passed the start index). -/
def cmChan (γcm : GName) (n0 : Nat) (ch : Loc) : IProp GF :=
  iprop(∃ γc : ChanNames, isChanBag (V := Unit) γc ch (fun _ => monoNatLbOwn γcm (n0 + 1)))

instance cmChan_persistent γcm n0 ch : Persistent (cmChan (GF := GF) γcm n0 ch) := by
  unfold cmChan; infer_instance

/-- (#68 H2b, helper ci) The commit channel of some commitment (`cmChan` at some name and start). -/
def cmChanAny (ch : Loc) : IProp GF := iprop(∃ (γcm : GName) (n0 : Nat), cmChan γcm n0 ch)

instance cmChanAny_persistent ch : Persistent (cmChanAny (GF := GF) ch) := by
  unfold cmChanAny; infer_instance

/-! ## Futures -/

/-- **The responder side** of the `deferError` at `de`, whose answer must satisfy `Q`: its
`errCh` (read-only), and, if it is a channel (`init` was called), the right to send on it once
(an SPSC channel whose first value satisfies `Q`) and the `responded` flag. A `nil` `errCh`
(a future made without `init`, e.g. the leader's no-op) makes `respond` a no-op. -/
def deferResp (de : Loc) (Q : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ ch : Loc, de.[deferError, go!"errCh"] ↦□ ch ∗
    (⌜ch = chan.nil⌝ ∨
     ∃ γe : SpscNames, ⌜ch ≠ chan.nil⌝ ∗
       isSpsc (V := GoInterface) γe ch (fun n v => iprop(⌜n = 0⌝ ∗ Q v)) (fun sent => iprop(⌜sent ≠ []⌝)) ∗
       spscProducer γe ([] : List GoInterface) ∗ de.[deferError, go!"responded"] ↦ false))

/-- The responder side after `respond`. -/
def deferDone (de : Loc) : IProp GF :=
  iprop(∃ ch : Loc, de.[deferError, go!"errCh"] ↦□ ch ∗
    (⌜ch = chan.nil⌝ ∨ de.[deferError, go!"responded"] ↦ true))

/-- **The client side** of the `deferError` at `de` with answer predicate `Q`: the right to
receive the answer once (`Error()`), its `err` field (still nil) and its `ShutdownCh` (nil:
`ApplyLog` does not set it; stage 3: or the never-closed `shutdownCh`, which the install's restore
future and takeSnapshot's configurations future set; either way the shutdown branch of `Error()`'s
select never fires). -/
def deferWait (de : Loc) (Q : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (ch : Loc) (γe : SpscNames), de.[deferError, go!"errCh"] ↦□ ch ∗ ⌜ch ≠ chan.nil⌝ ∗
    isSpsc (V := GoInterface) γe ch (fun n v => iprop(⌜n = 0⌝ ∗ Q v)) (fun sent => iprop(⌜sent ≠ []⌝)) ∗
    spscConsumer γe ([] : List GoInterface) ∗
    de.[deferError, go!"err"] ↦ interface.nil ∗
    (∃ sc : Loc, de.[deferError, go!"ShutdownCh"] ↦□ sc ∗ (⌜sc = chan.nil⌝ ∨ deadChan Unit sc)))

/-- **What a client's future answers** (the future `f` of command data `d`, whose operation token
is `opTok γ d n`):
* `ErrNotLeader` / `ErrLeadershipTransferInProgress`: the command was never dispatched; the token
  comes back;
* `nil`: the FSM applied it at index `k` (a committed command with data `d`) with response `r`,
  and the future's `response` field (holding `r`) goes to the client;
* `ErrLeadershipLost`: it was dispatched (it may still commit); nothing. -/
def futQ (γ : GNames) (rc : RCtx GF) (f : Loc) (d : List w8) (n : Nat) (err : GoInterface) :
    IProp GF :=
  iprop(((isRaftErr .notLeader err ∨ isRaftErr .leadershipTransferInProgress err) ∗ opTok γ d n) ∨
    (⌜err = interface.nil⌝ ∗ ∃ (k : Nat) (e : Entry) (r : GoInterface),
      CIdx γ k e ∗ ⌜e.kind = kCommand ∧ e.data = d⌝ ∗ rc.respP k r ∗
      f.[logFuture, go!"response"] ↦ r) ∨
    isRaftErr .leadershipLost err)

/-- (stage 2) **What a barrier's leader knows at dispatch** (persistent): the leader `i` of `T`
appended the barrier `e` (of term `T`) at `b`, past `T`'s election part (`len0 T = n0 < b`) and
after the client's snapshot `sc` (`llog T` was shorter than `b` at `sc`), while in `T` at a
snapshot `st` after `sc`; (API-1) the client's snapshot `sc` itself (`histLb`, for
`gprot.barrier_bound`). -/
def barrierDisp (γ : GNames) (i : SID) (sc : Snap) (b : Nat) (e : Entry) : IProp GF :=
  iprop(∃ (n0 : Nat) (st : Snap), leaderIs γ e.term i ∗ len0Is γ e.term n0 ∗ histLb γ st ∗
    histLb γ sc ∗ ⌜n0 < b ∧ sc.llen e.term < b ∧ snapLe sc st ∧ st.term i = e.term⌝)

/-- (stage 2) **What a barrier's `Error()` returning `nil` means** (`Raft.Barrier`, the client's
snapshot `sc` taken before the call): `i` led `T` (in `T` at a snapshot after `sc`), its barrier
at `b` (past `T`'s election part, `len0 T = n0 < b`) was appended after `sc` and committed, every
voter's durable prefix at `sc` is below `b` (`gprot.barrier_bound`), and the FSM had processed
`s ≥ b` (`fsmAt`: the FSM goroutine answers a barrier after applying every entry before it). -/
def barrierOk (γ : GNames) (rc : RCtx GF) (i : SID) (sc : Snap) : IProp GF :=
  iprop(∃ (T n0 b s : Nat) (st : Snap), leaderIs γ T i ∗ len0Is γ T n0 ∗ histLb γ st ∗
    ⌜snapLe sc st ∧ st.term i = T ∧ n0 < b ∧ b ≤ s ∧ ∀ i' ∈ γ.srvs, sc.dur i' < b⌝ ∗
    fsmAt γ rc.respP i s)

/-- (stage 2) A barrier future's answer: an error (no facts) or `nil` with `barrierOk`. -/
def barrierQ (γ : GNames) (rc : RCtx GF) (i : SID) (sc : Snap) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ interface.nil⌝ ∨ ⌜err = interface.nil⌝ ∗ barrierOk γ rc i sc)

/-- **A client's future on `applyCh`** (`applyP`), as `ApplyLog` sends it: its fields (the `log`
a `LogCommand` with data `d` and its extensions, read-only, index and term still to be set by the
dispatch), the responder side of its `deferError` answering `futQ`, and the operation token; or
(stage 2) as `Barrier` sends it: a `LogBarrier` with no data, answering `barrierQ` for the
client's snapshot `sc`. -/
def applyP (γ : GNames) (rc : RCtx GF) (i : SID) (f : Loc) : IProp GF :=
  iprop((∃ (d : List w8) (n : Nat) (lv : Log) (t : time.Time),
    (f.[logFuture, go!"log"]) ↦ lv ∗ ⌜lv.Type' = W8 0⌝ ∗ lv.Data' ↦*□ d ∗
    (∃ x : List w8, lv.Extensions' ↦*□ x) ∗
    f.[logFuture, go!"response"] ↦ interface.nil ∗ f.[logFuture, go!"dispatch"] ↦ t ∗
    deferResp (f.[logFuture, go!"deferError"]) (futQ γ rc f d n) ∗ opTok γ d n) ∨
   (∃ (lv : Log) (t : time.Time) (sc : Snap),
    (f.[logFuture, go!"log"]) ↦ lv ∗ ⌜lv.Type' = W8 4⌝ ∗ lv.Data' ↦*□ ([] : List w8) ∗
    (∃ x : List w8, lv.Extensions' ↦*□ x) ∗
    f.[logFuture, go!"response"] ↦ interface.nil ∗ f.[logFuture, go!"dispatch"] ↦ t ∗
    histLb γ sc ∗ deferResp (f.[logFuture, go!"deferError"]) (barrierQ γ rc i sc)))

/-- (stage 4) **What a configuration change future's `Error()` answers** (`AddVoter`, `AddNonvoter`,
`DemoteVoter`, `RemoveServer`; persistent): `nil` (the change committed and the FSM goroutine
processed it), a raft error (`ErrNotLeader`, `ErrLeadershipLost`, `ErrLeadershipTransferInProgress`,
`ErrEnqueueTimeout`, ...) or an error value with a callable `Error()` (`nextConfiguration`'s:
`checkConfiguration` refuses a change leaving no voter), an `errors.New` leaf (`*errors.errorString`:
`fmt.Errorf`'s model; API-S4-1). The configuration client (hr3's `reconfigure`) only compares it with
`ErrNotLeader` (`==` on interfaces steps on a pointer value only). -/
def cfgChangeQ (err : GoInterface) : IProp GF :=
  iprop(⌜err = interface.nil⌝ ∨ (∃ c : RaftErr, isRaftErr c err) ∨
    (errOk err ∗ ⌜∃ x : Loc, err = interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x⌝))

/-- (stage 4) **A configuration change request in scope** (`configurationChangeRequest`): `AddVoter`,
`AddNonvoter`, `DemoteVoter` or `RemoveServer` (no `Promote`: no staging servers) of one of the
servers `γ.srvs`, added with its own ID as its address; any `prevIndex`; (hub LH1) the ID non-empty and
shorter than `2^63`, fewer than `2^32` servers (what `nextConfiguration` needs to keep a valid
configuration when it adds the server); (#68 H2b, helper fx) the run does not fix the configuration
(`GNames.cfgFixed = false`: the caller's permission to change membership, which the deployment that
never does holds not). -/
def cfgReqOk (γ : GNames) (rq : configurationChangeRequest) : Prop :=
  (rq.command' = W8 0 ∨ rq.command' = W8 1 ∨ rq.command' = W8 2 ∨ rq.command' = W8 3) ∧
  (rq.serverID' : List w8) ∈ γ.srvs ∧
  ((rq.command' = W8 0 ∨ rq.command' = W8 1) → rq.serverAddress' = rq.serverID') ∧
  ((rq.serverID' : List w8) ≠ [] ∧ rq.serverID'.length < 2 ^ 63 ∧ γ.srvs.length < 2 ^ 32) ∧
  γ.cfgFixed = false

/-- (stage 4) **A configuration change future** as `requestConfigChange` sends it on
`configurationChangeCh`: its request (in scope, `cfgReqOk`), its `logFuture`'s fields (the leader's
`appendConfigurationEntry` sets the `log`, `dispatchLogs` the `dispatch`, the FSM goroutine the
`response`) and the responder side answering `cfgChangeQ`. -/
def ccfP (γ : GNames) (f : Loc) : IProp GF :=
  iprop(∃ (rq : configurationChangeRequest) (lv : Log) (t : time.Time) (v : GoInterface),
    f.[configurationChangeFuture, go!"req"] ↦ rq ∗ ⌜cfgReqOk γ rq⌝ ∗
    (f.[configurationChangeFuture, go!"logFuture"]).[logFuture, go!"log"] ↦ lv ∗
    (f.[configurationChangeFuture, go!"logFuture"]).[logFuture, go!"response"] ↦ v ∗
    (f.[configurationChangeFuture, go!"logFuture"]).[logFuture, go!"dispatch"] ↦ t ∗
    deferResp ((f.[configurationChangeFuture, go!"logFuture"]).[logFuture, go!"deferError"])
      cfgChangeQ)

/-- **A dispatched future** at index `k` with entry `e` (in the leader `i`'s `inflight`, then in a
batch to the FSM): its `log` field is the entry (read-only from now on), its `response` field is
the responder's to write, and its `deferError` is either a client's (a command with data `d`,
answering `futQ`; the token already went to the protocol at dispatch), the leader's no-op (answer
anything; its `errCh` is nil), or (stage 2) a client's barrier (answering `barrierQ` for the
client's snapshot `sc`, with what the leader knew at dispatch, `barrierDisp`), or (stage 4) a
configuration change future's (a configuration entry, answering `cfgChangeQ`). -/
def futResp (γ : GNames) (rc : RCtx GF) (i : SID) (f : Loc) (k : Nat) (e : Entry) : IProp GF :=
  iprop(logPtr (f.[logFuture, go!"log"]) k e ∗ (∃ v : GoInterface, f.[logFuture, go!"response"] ↦ v) ∗
    ((⌜e.kind = kNoop⌝ ∗ deferResp (f.[logFuture, go!"deferError"]) (fun _ => iprop(True))) ∨
     (∃ (d : List w8) (n : Nat), ⌜e.kind = kCommand ∧ e.data = d⌝ ∗
        deferResp (f.[logFuture, go!"deferError"]) (futQ γ rc f d n)) ∨
     (∃ sc : Snap, ⌜e.kind = kBarrier⌝ ∗ barrierDisp γ i sc k e ∗
        deferResp (f.[logFuture, go!"deferError"]) (barrierQ γ rc i sc)) ∨
     (⌜e.kind = kConfig⌝ ∗ deferResp (f.[logFuture, go!"deferError"]) cfgChangeQ)))

/-- What `Error()` returned on a client's future (an interface value `fi`, the `ApplyFuture`
returned by `Apply`), with the client's token for not-taken errors, or the committed command's
facts and the response for `nil`. -/
def futDone (γ : GNames) (rc : RCtx GF) (fi : GoInterface) (d : List w8) (n : Nat)
    (err : GoInterface) : IProp GF :=
  iprop(((isRaftErr .notLeader err ∨ isRaftErr .leadershipTransferInProgress err ∨
        isRaftErr .enqueueTimeout err) ∗ opTok γ d n) ∨
    (⌜err = interface.nil⌝ ∗ ∃ (f : Loc) (k : Nat) (e : Entry) (r : GoInterface),
      ⌜fi = interface.mkOk (go.GoType.PointerType logFuture.ty) #f⌝ ∗
      CIdx γ k e ∗ ⌜e.kind = kCommand ∧ e.data = d⌝ ∗ rc.respP k r ∗
      f.[logFuture, go!"response"] ↦ r) ∨
    isRaftErr .leadershipLost err)

/-- **The client's future** `fi` returned by `Apply` for command data `d` with token
`opTok γ d n`: an `errorFuture{ErrEnqueueTimeout}` (never sent; the token stays with the client),
or a `*logFuture` whose answer the client may wait for once (`Error()`). -/
def futureOwn (γ : GNames) (rc : RCtx GF) (fi : GoInterface) (d : List w8) (n : Nat) :
    IProp GF :=
  iprop((∃ e : GoInterface,
      ⌜fi = interface.mkOk errorFuture.ty #(errorFuture.mk e)⌝ ∗ isRaftErr .enqueueTimeout e ∗
      opTok γ d n) ∨
    (∃ f : Loc, ⌜fi = interface.mkOk (go.GoType.PointerType logFuture.ty) #f⌝ ∗
      deferWait (f.[logFuture, go!"deferError"]) (futQ γ rc f d n)))

/-- (stage 2) **A client's future** `fi` (a `Future` interface value: `Barrier`'s, `VerifyLeader`'s,
`LeadershipTransfer`'s) whose `Error()` the client may call once and gets an answer satisfying
`Q`: an `errorFuture` whose error satisfies `Q`, or a `*logFuture`, `*verifyFuture`,
`*leadershipTransferFuture`, (stage 3, `Snapshot`'s) `*userSnapshotFuture` or (stage 4, the
configuration changes') `*configurationChangeFuture` whose `deferError` answers `Q`. -/
def futWait (fi : GoInterface) (Q : GoInterface → IProp GF) : IProp GF :=
  iprop((∃ e : GoInterface, ⌜fi = interface.mkOk errorFuture.ty #(errorFuture.mk e)⌝ ∗ Q e) ∨
    (∃ f : Loc, ⌜fi = interface.mkOk (go.GoType.PointerType logFuture.ty) #f⌝ ∗
      deferWait (f.[logFuture, go!"deferError"]) Q) ∨
    (∃ f : Loc, ⌜fi = interface.mkOk (go.GoType.PointerType verifyFuture.ty) #f⌝ ∗
      deferWait (f.[verifyFuture, go!"deferError"]) Q) ∨
    (∃ f : Loc, ⌜fi = interface.mkOk (go.GoType.PointerType leadershipTransferFuture.ty) #f⌝ ∗
      deferWait (f.[leadershipTransferFuture, go!"deferError"]) Q) ∨
    (∃ f : Loc, ⌜fi = interface.mkOk (go.GoType.PointerType userSnapshotFuture.ty) #f⌝ ∗
      deferWait (f.[userSnapshotFuture, go!"deferError"]) Q) ∨
    (∃ f : Loc, ⌜fi = interface.mkOk (go.GoType.PointerType configurationChangeFuture.ty) #f⌝ ∗
      deferWait ((f.[configurationChangeFuture, go!"logFuture"]).[logFuture, go!"deferError"]) Q))

/-! ## Verify futures (stage 2) -/

/-- **What the leader knows when it hands a verify future to the FSM goroutine** (persistent,
leaderLoop's quorum case): `i` led `T` (in `T` at a snapshot `st` after the client's `sc`), and every
voter's durable prefix at `sc` is at most `len0 T` or at most `a`, what the leader had handed to
its FSM (`gprot.read_bound_upd`, with `pubOwn`'s bound `≤ lastApplied`). -/
def verifyItem (γ : GNames) (i : SID) (sc : Snap) (a : Nat) : IProp GF :=
  iprop(∃ (T n0 : Nat) (st : Snap), leaderIs γ T i ∗ len0Is γ T n0 ∗ histLb γ st ∗
    ⌜snapLe sc st ∧ st.term i = T ∧ ∀ i' ∈ γ.srvs, sc.dur i' ≤ n0 ∨ sc.dur i' ≤ a⌝)

/-- (stage 2) **What a verify future's `Error()` returning `nil` means** (`Raft.VerifyLeader`, the
client's snapshot `sc` taken before the call): the leader's facts at the quorum (`verifyItem`) for
some `s`, and the FSM had processed `s` (`fsmAt`: the FSM goroutine answers the future after the
batches sent before it, fix `ea6e596`). -/
def verifyOk (γ : GNames) (rc : RCtx GF) (i : SID) (sc : Snap) : IProp GF :=
  iprop(∃ s : Nat, verifyItem γ i sc s ∗ fsmAt γ rc.respP i s)

/-- (stage 2) A verify future's answer: an error (no facts) or `nil` with `verifyOk`. -/
def verifyQ (γ : GNames) (rc : RCtx GF) (i : SID) (sc : Snap) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ interface.nil⌝ ∨ ⌜err = interface.nil⌝ ∗ verifyOk γ rc i sc)

/-- (stage 2) **A fresh verify future** as `VerifyLeader` sends it on `verifyCh`: its fields
(`quorumSize = 0` marks it fresh), the client's snapshot `sc` and the responder side answering
`verifyQ`. (Stage 4: no voter count; stage 3 had `2 ≤ |voters|`, since with one voter `verifyLeader`
answered at once without the FSM wait; fix `0c7aa12` sends that case through `fsmMutateCh` too.) -/
def verifyNew (γ : GNames) (rc : RCtx GF) (i : SID) (v : Loc) : IProp GF :=
  iprop(∃ sc : Snap, histLb γ sc ∗
    v.[verifyFuture, go!"notifyCh"] ↦ (chan.nil : Loc) ∗ v.[verifyFuture, go!"quorumSize"] ↦ W64 0 ∗
    v.[verifyFuture, go!"votes"] ↦ W64 0 ∗ v.[verifyFuture, go!"voteLock"] ↦ (zero_val sync.Mutex) ∗
    deferResp (v.[verifyFuture, go!"deferError"]) (verifyQ γ rc i sc))

/-- (stage 2) The vote token of voter `j` for the verify future `v` (exclusive: each voter votes
once, its replication goroutine's `heartbeat` having taken `v` out of its notify set). -/
def voteTok (rc : RCtx GF) (v : Loc) (j : SID) : IProp GF := (v, j) ↪[rc.names.vtok] ()

/-- (stage 2) **The registration of a verify future** (persistent, agreeing: `vregIs_agree`): `v`
was registered by the leader loop of term `T` at the snapshot `sv`. -/
def vregIs (rc : RCtx GF) (v : Loc) (T : Nat) (sv : Snap) : IProp GF :=
  v ↪[rc.names.vreg]□ (T, sv)

/-- (stage 2) The token of a registered future not yet received back from `vote` (exclusive). -/
def backTok (rc : RCtx GF) (v : Loc) : IProp GF := v ↪[rc.names.vlive] ()

/-- (stage 2) The token of a registered future in the leader's notify set (exclusive). -/
def nmTok (rc : RCtx GF) (v : Loc) : IProp GF := v ↪[rc.names.vnm] ()

/-- (stage 2) **The vote lock's invariant** of the verify future `v`, registered by the leader `i`
of `T` at the snapshot `sv` with the leader log's prefix `L` (`verifyLeader`), whose notify channel is
`vch` (`verifyCh`): until it is notified, `notifyCh = vch`, it holds the future's back token, and the
votes counted are those of distinct voters `Q` of `L`'s latest configuration (stage 4, fixes `6c3454c`,
`4bb3955`: the leader's own only if it is one, then first; stage 3: the fixed voters, the leader
always), each with its token and its witness of being in `T` after `sv` (`respWit`); once notified
(`notifyCh = nil`), the votes and the back token went with the future on `verifyCh`. -/
def voteInv (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (sv : Snap) (L : RLog) (vch : Loc)
    (v : Loc) : IProp GF :=
  iprop(∃ nc : Loc, v.[verifyFuture, go!"notifyCh"] ↦ nc ∗
    (⌜nc = chan.nil⌝ ∨
     ⌜nc = vch⌝ ∗ backTok rc v ∗ ∃ (n : w64) (Q : List SID), v.[verifyFuture, go!"votes"] ↦ n ∗
       ⌜uint.nat n = Q.length ∧ Q.Nodup ∧ ∀ j ∈ Q, j ∈ cfgOfC γ.cv L⌝ ∗
       ([∗list] j ∈ Q, voteTok rc v j ∗ respWit γ j T sv)))

/-- (stage 2) **A registered verify future** (persistent): registered by the leader `i` of `T` at
the snapshot `sv` (`vregIs`; the leader's own witness of being in `T` there, `respWit`; stage 4: the
leader's log `L` then, a prefix of `llog T` of length `sv.llen T` past `T`'s election part,
`llogPre`), its quorum size `q` (read-only; stage 4: `≥ 1`, a majority of the voters of `L`'s latest
configuration, `quorumSize`; stage 3: `≥ 2`, of the fixed voters), its vote lock. What
`gprot.read_bound_upd` takes at a quorum. -/
def verifyReg (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (sv : Snap) (L : RLog) (vch : Loc)
    (v : Loc) : IProp GF :=
  iprop(∃ q : w64, vregIs rc v T sv ∗ v.[verifyFuture, go!"quorumSize"] ↦□ q ∗
    llogPre γ T L ∗ respWit γ i T sv ∗ (∃ n0 : Nat, len0Is γ T n0 ∗ ⌜n0 < L.length⌝) ∗
    ⌜L.length = sv.llen T ∧ 1 ≤ uint.nat q ∧ (cfgOfC γ.cv L).length < 2 * uint.nat q ∧
      uint.nat q < 2 ^ 63⌝ ∗
    (∃ γm, sync.isMutex γm (v.[verifyFuture, go!"voteLock"]) (voteInv γ rc i T sv L vch v)))

/-- (stage 2) **A voted verify future** as `vote` sends it back on `verifyCh` (once: it carries the
back token): registered (`T`, `sv` through `vregIs`; the leader's witness, so a leader of a later term
`T2` that receives a stale voted future knows `T ≤ T2`), its votes (now the receiver's) either short of
the quorum (a voter answered `false`) or from a quorum of distinct voters of `L`'s latest
configuration in `T` after `sv` (stage 4; stage 3: of the fixed voters, the leader among them). -/
def verifyVoted (γ : GNames) (rc : RCtx GF) (i : SID) (vch : Loc) (v : Loc) : IProp GF :=
  iprop(∃ (T : Nat) (sv : Snap) (L : RLog) (n q : w64), verifyReg γ rc i T sv L vch v ∗ backTok rc v ∗
    v.[verifyFuture, go!"quorumSize"] ↦□ q ∗ v.[verifyFuture, go!"votes"] ↦ n ∗
    (⌜uint.nat n < uint.nat q⌝ ∨
     ∃ Q : List SID, ⌜uint.nat q ≤ Q.length ∧ Q.Nodup ∧ ∀ j ∈ Q, j ∈ cfgOfC γ.cv L⌝ ∗
       [∗list] j ∈ Q, respWit γ j T sv))

/-- (stage 2) **The `verifyCh` element** of server `i` (`vch`): a fresh future from `VerifyLeader`
or a voted one from `vote`. -/
def verifyP (γ : GNames) (rc : RCtx GF) (i : SID) (vch : Loc) (v : Loc) : IProp GF :=
  iprop(verifyNew γ rc i v ∨ verifyVoted γ rc i vch v)

/-- (stage 2) **A registered verify future in a follower's notify set** (`followerReplication.notify`,
`verifyLeader` adds it, `heartbeat` takes it): its registration, the follower `j`'s vote token, and
(stage 4, fix `6c3454c`) that `j` is a voter of the registration's configuration. -/
def notifyEntry (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (vch : Loc) (j : SID) (v : Loc) :
    IProp GF :=
  iprop(∃ (sv : Snap) (L : RLog), histLb γ sv ∗ verifyReg γ rc i T sv L vch v ∗ voteTok rc v j ∗
    ⌜j ∈ cfgOfC γ.cv L⌝)

/-- (stage 2) **A registered verify future in the leader's notify set** (`leaderState.notify`): its
registration (of the leader's term `T`) and its notify-set token. Its responder side is in the
main goroutine's registry (`verifyRegistry`). -/
def leaderNotifyEntry (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (vch : Loc) (v : Loc) :
    IProp GF :=
  iprop(∃ (sv : Snap) (L : RLog), histLb γ sv ∗ verifyReg γ rc i T sv L vch v ∗ nmTok rc v)

/-- (stage 2) **The responder state of a registered verify future** not yet received back: pending
(the client's snapshot `sc ≤ sv` and the responder side, answering `verifyQ`; only while it is in
the leader's notify set, `inNM`) or already answered (`deferDone`: the leader stepped down and
answered it, or a `false` vote did; a later `respond` is a no-op). -/
def vregState (γ : GNames) (rc : RCtx GF) (i : SID) (v : Loc) (sv : Snap) (inNM : Prop) : IProp GF :=
  iprop((∃ sc : Snap, histLb γ sc ∗ ⌜snapLe sc sv ∧ inNM⌝ ∗
      deferResp (v.[verifyFuture, go!"deferError"]) (verifyQ γ rc i sc)) ∨
    deferDone (v.[verifyFuture, go!"deferError"]))

/-- (stage 2) **The main goroutine's registry of verify futures**: the vote tokens' authority; the
registrations `R` (each with a non-zero, read-only quorum size); the futures not yet received back
(`Live ⊆ R`, each with its responder state); the leader's notify set (`NMs ⊆ Live`; half of its
authority: the other half is `leaderOwn`'s, where it is the domain of `leaderState.notify`, or
`leaderStateAny`'s at `∅` outside `runLeader`); a pending future is in it (the leader steps down
answering everything in it, `deferDone`). A voted future brings its back token (so it is live: its
responder state is here), a notify-set entry its token (so it is live). -/
def verifyRegistry (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(∃ (V : GMap (Loc × SID) Unit) (R : GMap Loc (Nat × Snap)) (Live NMs : GMap Loc Unit),
    ghostMapAuth rc.names.vtok 1 V ∗ ghostMapAuth rc.names.vreg 1 R ∗
    ghostMapAuth rc.names.vlive 1 Live ∗ ghostMapAuth rc.names.vnm (1 : Qp).half NMs ∗
    ⌜(∀ p, (V.lookup p).isSome → (R.lookup p.1).isSome) ∧
      (∀ v, (Live.lookup v).isSome → (R.lookup v).isSome) ∧
      (∀ v, (NMs.lookup v).isSome → (Live.lookup v).isSome)⌝ ∗
    ([∗map] v ↦ _x ∈ R, ∃ q : w64, v.[verifyFuture, go!"quorumSize"] ↦□ q ∗ ⌜q ≠ W64 0⌝) ∗
    ([∗map] v ↦ _u ∈ Live, ∃ (T : Nat) (sv : Snap), ⌜R.lookup v = some (T, sv)⌝ ∗
      vregState γ rc i v sv ((NMs.lookup v).isSome)))

/-! ## Leadership transfer futures (stage 2) -/

/-- (stage 2) **A leadership transfer future** as `initiateLeadershipTransfer` sends it on
`leadershipTransferCh`: no target (`LeadershipTransfer`: the leader picks one) or a server `j ≠ i` (stage 4; stage 3: a voter)
as both its `ID` and `Address` (read-only), and the responder side (answer anything, once). -/
def ltfP (γ : GNames) (i : SID) (f : Loc) : IProp GF :=
  iprop(∃ idp ap : Loc, f.[leadershipTransferFuture, go!"ID"] ↦ idp ∗
    f.[leadershipTransferFuture, go!"Address"] ↦ ap ∗
    (⌜idp = null ∧ ap = null⌝ ∨
     ∃ j : SID, idp ↦□ (j : ServerID) ∗ ap ↦□ (j : ServerAddress) ∗ isSrv γ j ∗ ⌜j ≠ i⌝) ∗
    deferResp (f.[leadershipTransferFuture, go!"deferError"]) (fun _ => iprop(True)))

/-! ## The FSM batch channel `fsmMutateCh` -/

/-- One tuple of a batch: index `k`, entry `e`, the tuple `tp`, its log pointer `lp` and future
`fp`. -/
structure BatchItem where
  k : Nat
  e : Entry
  tp : Loc
  lp : Loc
  fp : Loc

/-- **A batch** sent to the FSM, covering the indexes `(k0, k1]` of the server's committed log:
a `[]*commitTuple` (boxed in an `interface{}`) of the commands and configuration entries in the
range, in increasing index order, the last at `k1`; each tuple read-only, its log the committed
entry (`CIdx`, `durLb`), its future `nil` or a dispatched future of that entry (`futResp`, whose
`log` field is the tuple's log); every index of the range that has no tuple holds no command. -/
def fsmBatchP (γ : GNames) (rc : RCtx GF) (i : SID) (k0 k1 : Nat) (v : GoInterface) :
    IProp GF :=
  iprop(∃ (sl : GoSlice) (items : List BatchItem),
    ⌜v = interface.mkOk (go.GoType.SliceType (go.GoType.PointerType commitTuple.ty)) #sl⌝ ∗
    sl ↦*□ items.map BatchItem.tp ∗
    ⌜items ≠ [] ∧ (items.map BatchItem.k).Pairwise (· < ·) ∧
      (∀ it ∈ items, k0 < it.k ∧ it.k ≤ k1) ∧ (items.getLast?.map BatchItem.k = some k1)⌝ ∗
    ([∗list] it ∈ items,
      it.tp ↦□ commitTuple.mk it.lp it.fp ∗ logPtr it.lp it.k it.e ∗ CIdx γ it.k it.e ∗
      durLb γ i it.k ∗ cidxLb rc it.k ∗ ⌜it.e.kind = kCommand ∨ it.e.kind = kConfig ∨ it.e.kind = kBarrier⌝ ∗
      (⌜it.fp = null⌝ ∨ (⌜it.lp = (it.fp.[logFuture, go!"log"])⌝ ∗ futResp γ rc i it.fp it.k it.e))) ∗
    ([∗list] x ∈ List.range' (k0 + 1) (k1 - k0),
      ⌜x ∈ items.map BatchItem.k⌝ ∨ ∃ e' : Entry, CIdx γ x e' ∗ ⌜e'.kind ≠ kCommand⌝))

/-- Batch `n` of `fsmMutateCh` ends at index `k` (persistent; the producer owns the map). -/
def batchEnd (rc : RCtx GF) (n k : Nat) : IProp GF := n ↪[rc.names.batch]□ k

instance batchEnd_persistent rc n k : Persistent (batchEnd (GF := GF) rc n k) := by
  unfold batchEnd; infer_instance

/-- (#68 H2b) Index `x` is at most the end of batch `n` (the FSM goroutine's `lastIndex`: an FSM that
is not a `ConfigurationStore` skips a configuration entry, leaving `lastIndex` below the batch's end). -/
def batchLe (rc : RCtx GF) (n x : Nat) : IProp GF := iprop(∃ k, batchEnd rc n k ∗ ⌜x ≤ k⌝)

instance batchLe_persistent rc n x : Persistent (batchLe (GF := GF) rc n x) := by
  unfold batchLe; infer_instance

theorem batchLe_of_end (rc : RCtx GF) (n k x : Nat) (h : x ≤ k) :
    batchEnd (GF := GF) rc n k ⊢ batchLe rc n x := by
  unfold batchLe
  iintro #H
  iexists k; iframe H; ipureintro; exact h

theorem batchLe_of_end_self (rc : RCtx GF) (n k : Nat) :
    batchEnd (GF := GF) rc n k ⊢ batchLe rc n k :=
  batchLe_of_end rc n k k (Nat.le_refl k)

/-- Batch `n` starts after index `k0`: the previous batch's end (`0` for the first batch). -/
def batchStart (rc : RCtx GF) (n k0 : Nat) : IProp GF :=
  iprop(⌜n = 0 ∧ k0 = rc.names.fsm0⌝ ∨ ∃ m, ⌜n = m + 1⌝ ∗ batchEnd rc m k0)

/-- (stage 2) **A verify future handed to the FSM goroutine** (`v`, boxed in an `interface{}`)
after the batches ending at `k0`: the leader had handed `a ≥ k0` to its FSM (no command in
`(k0, a]`, `a` durable) and knew `verifyItem` for `a`; the FSM goroutine answers it (`nil`, with
`fsmAt _ _ i a` once it processed the batches before). Or a stale voted future (registered in an
earlier term, answered when its leader stepped down) forwarded by a later leader term: already
answered (`deferDone`; the FSM's `respond(nil)` is a no-op). -/
def fsmVerifyP (γ : GNames) (rc : RCtx GF) (i : SID) (k0 : Nat) (v : GoInterface) : IProp GF :=
  iprop(∃ vf : Loc, ⌜v = interface.mkOk (go.GoType.PointerType verifyFuture.ty) #vf⌝ ∗
    ((∃ (sc : Snap) (a : Nat), ⌜k0 ≤ a⌝ ∗
      noCmdBetween γ k0 (a + 1) ∗ durLb γ i a ∗ verifyItem γ i sc a ∗
      deferResp (vf.[verifyFuture, go!"deferError"]) (verifyQ γ rc i sc)) ∨
     deferDone (vf.[verifyFuture, go!"deferError"])))

/-- (stage 3) **The answer of a restore future**: nil (the restore never fails: the snapshot is
still the store's latest, `snapCell`'s pending install, and the FSM's `Restore` returns nil), with
the main goroutine's half of the pending-install record back. -/
def restoreQ (rc : RCtx GF) (s st : Nat) (id : GoString) (err : GoInterface) : IProp GF :=
  iprop(⌜err = interface.nil⌝ ∗ ghostVar rc.dur.pend (1 : Qp).half (some (s, st, id)))

/-- (stage 3) **A restore future handed to the FSM goroutine** (`v`, boxed in an `interface{}`;
installSnapshot, after the batches ending at `k0 ≤ s`): the snapshot `(s, st)` closed in the store
with the sink id `id` (the future's `ID`), the main goroutine's half of the pending-install record
(so the FSM's `Open(id)` finds it the latest), and the responder side answering `restoreQ`. The
batch chain continues after it at `s` (the restore item's `batchEnd` is `s`). -/
def fsmRestoreP (γ : GNames) (rc : RCtx GF) (k0 s : Nat) (v : GoInterface) : IProp GF :=
  iprop(∃ (f : Loc) (id : GoString) (st : Nat),
    ⌜v = interface.mkOk (go.GoType.PointerType restoreFuture.ty) #f ∧ k0 ≤ s⌝ ∗
    f.[restoreFuture, go!"ID"] ↦□ id ∗ (∃ e : Entry, CIdx γ s e ∗ ⌜e.term = st⌝) ∗
    ghostVar rc.dur.pend (1 : Qp).half (some (s, st, id)) ∗
    deferResp (f.[restoreFuture, go!"deferError"]) (restoreQ rc s st id))

/-- The SPSC predicate of `fsmMutateCh`: the `n`-th value sent is a batch covering
`(start, end]` of batch `n`, or (stage 2) a verify future (an empty batch: it ends where the
previous one ended), or (stage 3) a restore future (it ends at the snapshot's index). -/
def fsmP (γ : GNames) (rc : RCtx GF) (i : SID) (n : Int) (v : GoInterface) : IProp GF :=
  iprop(∃ k0 k1 : Nat, ⌜0 ≤ n⌝ ∗ batchStart rc n.toNat k0 ∗ batchEnd rc n.toNat k1 ∗
    (fsmBatchP γ rc i k0 k1 v ∨ ⌜k1 = k0⌝ ∗ fsmVerifyP γ rc i k0 v ∨ fsmRestoreP γ rc k0 k1 v))

/-- **The FSM producer's state** (the main goroutine's; `processLogs` and (stage 3)
`installSnapshot` use it): the items sent so far, the end `e` of the last one, (stage 3) every item's
end at most `e`, and the facts that the indexes `(e, a]` (handed to the FSM but in no batch:
non-commands at the end of a `processLogs` call) hold no command. -/
def fsmProd (γ : GNames) (rc : RCtx GF) (a : Nat) : IProp GF :=
  iprop(∃ (sent : List GoInterface) (M : GMap Nat Nat) (e : Nat),
    spscProducer rc.names.fsmCh sent ∗ ghostMapAuth rc.names.batch 1 M ∗
    ⌜(∀ m, (M.lookup m).isSome ↔ m < sent.length) ∧ e ≤ a ∧
      (∀ m k, M.lookup m = some k → k ≤ e)⌝ ∗
    (⌜sent = [] ∧ e = rc.names.fsm0⌝ ∨ batchEnd rc (sent.length - 1) e) ∗
    noCmdBetween γ e (a + 1))

/-- **The FSM consumer's initial state** (given to `runFSM` by `NewRaft`). -/
def fsmCons (γ : GNames) (rc : RCtx GF) : IProp GF :=
  iprop(spscConsumer rc.names.fsmCh ([] : List GoInterface) ∗
    ∃ (k0 : Nat) (r : GoInterface), rc.fsmOwn k0 ∗ ⌜k0 ≤ rc.names.fsm0⌝ ∗
      noCmdBetween γ k0 (rc.names.fsm0 + 1) ∗ (⌜k0 = 0⌝ ∨ □ rc.respP k0 r))

/-! ## Snapshots (stage 3) -/

/-- (stage 3) **What raft keeps about its snapshot store's latest snapshot** `(m, b)`: the committed
log has an entry of its term at its index `≥ 1` (`CIdx`), its bytes are a snapshot of its index
(`snapP`), its configuration and configuration index are the committed log's at its index (stage 4,
`snapCfg`; stage 3: the bootstrap one at index 1), version 1, `Size = |b|`, no `Peers`. -/
def latestOk (γ : GNames) (rc : RCtx GF) (lat : SnapLatest) : IProp GF :=
  match lat with
  | none => iprop(True)
  | some (m, b) => iprop((∃ e : Entry, CIdx γ (uint.nat m.Index') e ∗
        ⌜e.term = uint.nat m.Term' ∧ 1 ≤ uint.nat m.Index'⌝) ∗
      rc.snapP (uint.nat m.Index') b ∗
      (∃ ss : List Server, cfgVal γ m.Configuration' ss ∗
        snapCfg γ (uint.nat m.Index') (uint.nat m.ConfigurationIndex') ss) ∗
      ⌜m.Version' = W64 1 ∧ uint.nat m.Size' = b.length ∧
        b.length < 2 ^ 63 ∧ m.Peers' = slice.nil⌝)

/-! ## The crash-surviving state (hraft_robust L0, R1 §1.3, §2, §3) -/

/-- (hraft_robust L0) The stable store's last vote is the protocol's: `LastVoteTerm` always;
`LastVoteCand` when voted in the current term (R1 §5: with `persistVote` writing `LastVoteCand`
first, a torn vote leaves a candidate of a term below the current one, `s.vterm < s.term`). (Was:
`LastVoteCand` whenever voted.) -/
def voteMatches (sst : StableAbs) (s : SState) : Prop :=
  uint.nat ((sst.ints.lookup (go!"LastVoteTerm" : List w8)).getD (W64 0)) = s.vterm ∧
  (s.vterm = 0 ∨ s.vterm < s.term ∨ sst.bytes.lookup (go!"LastVoteCand" : List w8) = some s.vcand)

/-- (hraft_robust L0) **The log store holds the protocol log** `L` (was `logCell`'s body): only entries
of `L`, and every entry of `L` from `lo` on. -/
def logOk (fx : Bool) (A : LogAbs) (L : RLog) (lo : Nat) : Prop :=
  (∀ k e, A.m.lookup k = some e → ent L k = some e) ∧
  (∀ k, lo ≤ k → k ≤ L.length → A.m.lookup k = ent L k) ∧
  (fx = true → ∀ k e, A.m.lookup k = some e → lo ≤ k)

/-- (hraft_robust lo) `logOk` without its `fx` clause. -/
theorem logOk_false {fx : Bool} {A : LogAbs} {L : RLog} {lo : Nat} (h : logOk fx A L lo) : logOk false A L lo :=
  ⟨h.1, h.2.1, fun h' => by cases h'⟩

/-- (hraft_robust L0) The stored `CurrentTerm` against the protocol's term and the pending term step. -/
def termDurOk (D : StableAbs) (s : SState) (tp : Option TermPend) : Prop :=
  let dt := uint.nat ((D.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0))
  (tp = none ∧ dt = s.term) ∨ (∃ t, tp = some (.set t) ∧ dt = t ∧ s.term ≤ t) ∨
    (tp = some .elect ∧ dt = s.term + 1)

/-- (hraft_robust L0) What firing the pending term step `tp` at a crash needs (`setTerm_upd`'s
`termOk`, `electTerm_upd`'s receipt). -/
def tpRes (γ : GNames) (tp : Option TermPend) : IProp GF :=
  match tp with
  | none => iprop(True)
  | some (.set t) => termOk γ t
  | some .elect => receipt 1

/-- (hraft_robust L0) What the pending discard `dp` needs (`installDiscard_upd`'s premises, over the
protocol state `s`). -/
def dpRes (γ : GNames) (i : SID) (s : SState) (dp : Option DiscPend) : IProp GF :=
  match dp with
  | none => iprop(True)
  | some d => iprop(aeValid γ s.term d.x d.st [] d.x ∗ leaderIs γ s.term d.ℓ ∗
      ⌜d.ℓ ≠ i ∧ 1 ≤ d.x ∧ ¬ prevMatch s.log d.x d.st⌝)

/-- (hraft_robust L0) **What raft keeps about its snapshot store across a crash** (was `snapCell`'s
body; R1 §1.5): the latest (`latestOk`), and, with no install pending, the latest's index durable at
`i` or installed while `i` followed; an install pending (from the install's `sink.Close()` to its
`setLastApplied(s)`), with the main goroutine's half of the `lastApplied` authority at `a < s`.
(`snapCell`'s `applLb` of the latest, a fact of one generation, is dropped: R1 §1.5.) -/
def latestDur (γ : GNames) (rc : RCtx GF) (i : SID) (lat : SnapLatest)
    (pend : Option (Nat × Nat × GoString)) (dp : Option DiscPend) : IProp GF :=
  iprop(latestOk γ rc lat ∗
    (match pend with
      | none => ⌜lat = none⌝ ∨ ∃ (m : SnapshotMeta) (b : List w8), ⌜lat = some (m, b)⌝ ∗
          (durLb γ i (uint.nat m.Index') ∗ ⌜dp = none⌝ ∨ snapFollow γ i (uint.nat m.Index') (uint.nat m.Term') ∗
            ⌜∃ ℓ, dp = some ⟨uint.nat m.Index', uint.nat m.Term', ℓ⟩⌝ ∗
            ∃ a : Nat, monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜a ≤ uint.nat m.Index'⌝)
      | some (s, st, id) => ∃ (m : SnapshotMeta) (b : List w8) (a : Nat),
          ⌜lat = some (m, b) ∧ m.ID' = id ∧ uint.nat m.Index' = s ∧ uint.nat m.Term' = st ∧ a < s⌝ ∗
          snapFollow γ i s st ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a))

/-- (hraft_robust, R2) The latest snapshot's index (`0`: none). The log store's lower bound `lo` stays at
most one above it (a compaction deletes up to a snapshot closed before; an install's discard up to its own);
the frontier `c` may run ahead (the configurations answer raises it before the snapshot's `Close`). -/
def latIdxD (lat : SnapLatest) : Nat :=
  match lat with
  | none => 0
  | some (m, _) => uint.nat m.Index'

/-- (hraft_robust, R4b) The latest snapshot's index is at least `x` (persistent). -/
def latLb (rc : RCtx GF) (x : Nat) : IProp GF := monoNatLbOwn rc.dur.lat x

instance latLb_persistent rc x : Persistent (latLb (GF := GF) rc x) := by
  unfold latLb; infer_instance

/-- (hraft_robust lo) The log store's lower bound `lo` is at least `x` (persistent). -/
def loLb (rc : RCtx GF) (x : Nat) : IProp GF := monoNatLbOwn rc.dur.lo x

instance loLb_persistent rc x : Persistent (loLb (GF := GF) rc x) := by
  unfold loLb; infer_instance

/-- (hraft_robust lo) The authorities of the latest snapshot's index and of the log store's lower bound. -/
def latLoAuth (rc : RCtx GF) (lat : SnapLatest) (lo : Nat) : IProp GF :=
  iprop(monoNatAuthOwn rc.dur.lat 1 (latIdxD lat) ∗ monoNatAuthOwn rc.dur.lo 1 lo)

/-- (hraft_robust L0) **A server's state that survives a crash** (R1 §1.3): its protocol state `s`,
its log store's state `A` (with `logCell`'s bound `lo` and compaction frontier `c`), its stable store's
`D`, the pending term step `tp`, its snapshot store's latest `lat` and pending install `pend`, and the
pending discard `dp`. -/
structure SrvDur where
  s : SState
  A : LogAbs
  lo : Nat
  c : Nat
  D : StableAbs
  tp : Option TermPend
  lat : SnapLatest
  pend : Option (Nat × Nat × GoString)
  dp : Option DiscPend

/-- (hraft_robust, R4b) After the boot, with no install and no discard pending, the latest snapshot's index
is at most `lastApplied` (`applLb`; a fact of the generation: the boot's restore sets `lastApplied` to it).
An install compares its snapshot with `lastApplied`, so its snapshot is then the newer one. -/
def latApplOk (rc : RCtx GF) (X : SrvDur) : IProp GF :=
  match X.lat with
  | none => iprop(True)
  | some (m, _) => iprop(⌜X.pend ≠ none ∨ X.dp ≠ none⌝ ∨ applLb rc (uint.nat m.Index'))

/-- (hraft_robust, R5 Q0) **The boot pin** in the crash state: during `NewRaft`, the stores' state is the
arm-time one (`NewRaft` holds the other ½); afterwards discarded `none`. -/
def bootPin (rc : RCtx GF) (X : SrvDur) : IProp GF :=
  iprop(dghostVar rc.dur.boot (DFrac.own (1 : Qp).half) (some (X.A, X.lat)) ∨
    dghostVar rc.dur.boot DFrac.discard (none : Option (LogAbs × SnapLatest)) ∗ latApplOk rc X)

/-- (hraft_robust, R5 Q0) The boot is over (persistent): `bootPin` is its second disjunct. -/
def bootOver (rc : RCtx GF) : IProp GF :=
  dghostVar rc.dur.boot DFrac.discard (none : Option (LogAbs × SnapLatest))

instance bootOver_persistent rc : Persistent (bootOver (GF := GF) rc) := by
  unfold bootOver; infer_instance

/-- (#68 H2b, hook R9) The stored `CurrentTerm`. -/
def curTermD (D : StableAbs) : Nat := uint.nat ((D.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0))

/-- (#68 H2b, hook R9) The stored `LastVoteCand` (`[]` if none). -/
def candD (D : StableAbs) : List w8 := (D.bytes.lookup (go!"LastVoteCand" : List w8)).getD []

/-- (#68 H2b, hook R9) The stored term is at least the server's. -/
theorem termDurOk_le (D : StableAbs) (s : SState) (tp : Option TermPend) (h : termDurOk D s tp) :
    s.term ≤ curTermD D := by
  unfold termDurOk at h; unfold curTermD
  rcases h with ⟨_, h⟩ | ⟨t, _, h, h'⟩ | ⟨_, h⟩ <;> omega

/-- (#68 H2b, hook R9) **Raft's quarter of its image** (`gprot.imgQ`), its stored values those of the stable
store `D`: `ub` the stored `CurrentTerm`, `sc` the stored `LastVoteCand`. -/
def imgDur (γ : GNames) (i : SID) (D : StableAbs) : IProp GF :=
  iprop(∃ m : Img, imgQ γ i m ∗ ⌜m.ub = curTermD D ∧ m.sc = candD D⌝)

instance imgDur_timeless γ i D : Timeless (imgDur (GF := GF) γ i D) := by
  unfold imgDur; infer_instance

/-- (#68 H2 R3) **`j`'s vote for candidate `i` in `T`, as reported**: the candidate's own vote, or a granted
vote response carrying its voter's annotation (`respAnn`, hook R2; persistent). -/
def voteAnn (hk : RaftHooks GF) (i : SID) (T : Nat) (j : SID) : IProp GF :=
  iprop(⌜j = i⌝ ∨ ∃ li lt rt : Nat, respAnn hk j (.rv i T li lt) true rt)

instance voteAnn_persistent hk i T j : Persistent (voteAnn (GF := GF) hk i T j) := by
  unfold voteAnn; infer_instance

/-- (#68 H2 R3) **The election `i` won in `T`, as reported** (persistent): the voters `G` of the configuration of
some log `L` (the election log) are a quorum of it, each voted for `i` in `T` (`voteIs`) and reported it
(`voteAnn`). What the observers of `setState(Leader)` get (`obsArg`). (#68 H2b, helper lcd) The election log is a
prefix of a leader log (`llogPre` at its last term): under a fixed configuration its configuration is the bootstrap's,
so the quorum is one of every server. -/
def voteQuorum (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) : IProp GF :=
  iprop(∃ (L : RLog) (G : List SID), ⌜isQuorumOf (cfgOfC γ.cv L) G⌝ ∗ llogPre γ (lastTerm L) L ∗
    [∗list] j ∈ G, voteIs γ j T i ∗ voteAnn hk i T j)

instance voteQuorum_persistent γ hk i T : Persistent (voteQuorum (GF := GF) γ hk i T) := by
  unfold voteQuorum; infer_instance

instance voteAnn_timeless hk i T j : Timeless (voteAnn (GF := GF) hk i T j) := by
  unfold voteAnn respAnn; infer_instance

instance voteQuorum_timeless γ hk i T : Timeless (voteQuorum (GF := GF) γ hk i T) := by
  unfold voteQuorum
  have : ∀ j, Timeless (voteIs (GF := GF) γ j T i) := by intro j; unfold voteIs; infer_instance
  have : ∀ T k e, Timeless (llogIdx (GF := GF) γ T k e) := by intro T k e; unfold llogIdx; infer_instance
  have : ∀ L, Timeless (llogPre (GF := GF) γ (lastTerm L) L) := by intro L; unfold llogPre; infer_instance
  infer_instance

/-- (#68 H2b, helper lc) **What a leader's role says of the crash state**: as `Leader`, no term step is pending
and the server leads its term `t`, having voted for itself in it; (#68 H2b, helper lcc) with the election it won,
as reported (`voteQuorum`), and its election write of `t` made, as the client saw it (`hk.elect.ran`). -/
def ldrFacts (γ : GNames) (hk : RaftHooks GF) (i : SID) (t : Nat) (tp : Option TermPend) (st : w32) : IProp GF := by
  classical
  exact if st = stLeader then iprop(⌜tp = none⌝ ∗ leaderIs γ t i ∗ (voteIs γ i t i ∨ ∃ (L : RLog) (G : List SID), ⌜i ∉ cfgOfC γ.cv L ∧ isQuorumOf (cfgOfC γ.cv L) G⌝ ∗ llogPre γ (lastTerm L) L) ∗
    voteQuorum γ hk i t ∗ hk.elect.ran i t) else iprop(True)

instance ldrFacts_timeless γ hk i t tp st : Timeless (ldrFacts (GF := GF) γ hk i t tp st) := by
  unfold ldrFacts; split
  · have : Timeless (leaderIs (GF := GF) γ t i) := by unfold leaderIs; infer_instance
    have : Timeless (voteIs (GF := GF) γ i t i) := by unfold voteIs; infer_instance
    have : ∀ T k e, Timeless (llogIdx (GF := GF) γ T k e) := by intro T k e; unfold llogIdx; infer_instance
    have : ∀ L, Timeless (llogPre (GF := GF) γ (lastTerm L) L) := by intro L; unfold llogPre; infer_instance
    infer_instance
  · infer_instance

/-- (hraft_robust L0; #68 H2b, helper lc: route B) **The crash state's term view** at the term `t` with the term
step `tp`: the term ghost's half (the term cell has the other), and a quarter of the role (`rc.dur.role`) at some
`st`, with what a leader's role says (`ldrFacts`). Who holds a part of the role at `Leader` (an observer of the
change, the cell's peek) reads, opening the crash state, the leader's term, vote and leadership; a term step
(`tp := some`) needs a role other than `Leader` (its window's quarter). -/
def tvOwn (γ : GNames) (rc : RCtx GF) (i : SID) (t : Nat) (tp : Option TermPend) : IProp GF :=
  iprop(ghostVar rc.dur.tv (1 : Qp).half t ∗
    ∃ st : w32, ghostVar rc.dur.role (1 : Qp).half.half st ∗ ldrFacts γ rc.hk i t tp st)

instance tvOwn_timeless γ rc i t tp : Timeless (tvOwn (GF := GF) γ rc i t tp) := by
  unfold tvOwn; infer_instance

/-- (#68 H2b, helper lc) The crash state's term view agrees with another part of the term ghost. -/
theorem tvOwn_combine (γ : GNames) (rc : RCtx GF) (i : SID) (t : Nat) (tp : Option TermPend) (t' : Nat) (q : Qp) :
    tvOwn γ rc i t tp ∗ ghostVar rc.dur.tv q t' ⊢
      tvOwn γ rc i t tp ∗ ghostVar rc.dur.tv q t' ∗ ⌜(1 : Qp).half + q ≤ 1 ∧ t = t'⌝ := by
  unfold tvOwn
  iintro ⟨⟨Htv, Hr⟩, Hc⟩
  icombine Htv Hc gives %h
  iframe
  ipureintro; exact h

/-- (hraft_robust L0) **The body of `srvDurInv`** at `X`: gprot's exclusive halves of server `i` (its
state, log, term, commit index and durable-prefix view), the views' other halves, the stores'
client authorities, and the couplings between the two: the log store holds the protocol log (`logOk`,
from `lo`, `lo ≤ c + 1` for the compaction frontier `c`), the stable store's vote and term are the
protocol's (`voteMatches`, `termDurOk` with the pending term step), the written commit index is
durable, the snapshot store's latest (`latestDur`), and the pending steps' premises (`tpRes`,
`dpRes`). -/
def durBody (γ : GNames) (rc : RCtx GF) (i : SID) (X : SrvDur) : IProp GF :=
  iprop(srvOwn γ i X.s ∗ durView γ i (1 : Qp).half X.s.dur.1 ∗ logCouple γ i X.s.log ∗
    termCouple γ i X.s.term ∗ cidxCouple γ i X.s.cidx ∗
    ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) ∗ ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged) ∗
    tvOwn γ rc i X.s.term X.tp ∗ ghostVar rc.dur.cv (1 : Qp).half X.s.cidx ∗
    rc.ownL X.A ∗ rc.ownS X.D ∗ rc.ownSS X.lat ∗
    ⌜logOk rc.fx X.A X.s.log X.lo ∧ X.lo ≤ X.c + 1 ∧ voteMatches X.D X.s ∧ termDurOk X.D X.s X.tp ∧
      uint.nat X.A.ci ≤ X.s.dur.1⌝ ∗
    ⌜(∀ d, X.dp = some d → X.lo ≤ d.x) ∧
      (∀ x st id, X.pend = some (x, st, id) →
        (∃ ℓ, X.dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch X.s.log x st ∧ x ≤ X.s.dur.1)) ∧ X.lo ≤ latIdxD X.lat + 1⌝ ∗
    bootPin rc X ∗
    monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗ ⌜∀ d, X.dp = some d → X.c < d.x⌝ ∗
    ⌜(X.tp = none ∨ X.dp = none) ∧
      (∀ d, X.dp = some d → ∃ m b, X.lat = some (m, b) ∧ uint.nat m.Index' = d.x ∧ uint.nat m.Term' = d.st)⌝ ∗
    latLoAuth rc X.lat X.lo ∗
    latestDur γ rc i X.lat X.pend X.dp ∗ ghostVar rc.dur.pend (1 : Qp).half X.pend ∗
    tpRes γ X.tp ∗ dpRes γ i X.s X.dp ∗ imgDur γ i X.D)

/-- (hraft_robust L0) The crash token of `srvDurInv` (held by the generation's crash wand). -/
def srvCrashTok (rc : RCtx GF) : IProp GF := ghostVar rc.dur.tok 1 ()

/-- (hraft_robust L0, R1 §1.3) **Server `i`'s crash invariant for one generation** (Route 1 of
`notes/raft-crash-law-design.md`): the crash state `durBody`, or (after the generation crashed) the
crash token, which the crash law (`raft_crash`) swaps in to take the body out. Allocated before the
generation runs (`raft_arm`); replaces `logCell` and `snapCell`. A goroutine of the generation opens it
with its crash token (`inv_nc_acc`, `|NC=`). -/
def srvDurInvRaw (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  inv durN iprop((∃ X : SrvDur, durBody γ rc i X) ∨ crashed ∗ srvCrashTok rc)

instance srvDurInvRaw_persistent γ rc i : Persistent (srvDurInvRaw (GF := GF) γ rc i) := by
  unfold srvDurInvRaw; infer_instance

/-- (hraft_robust, R5 Q0) **`srvDurInv` after the boot**: the raw invariant (`raft_arm` allocates it, `NewRaft`
and the crash law use it) with the boot over (`bootOver`). -/
def srvDurInv (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(srvDurInvRaw γ rc i ∗ bootOver rc ∗ imgLaw γ rc.hk rc.ownSS i ∗ □ rc.hk.net.tie i rc.dur.pw ∗
    □ rc.hk.net.tieC i rc.dur.ci)

instance srvDurInv_persistent γ rc i : Persistent (srvDurInv (GF := GF) γ rc i) := by
  unfold srvDurInv; infer_instance

/-! ### Window resources (R1 §3) -/

/-! ### The client's response law (#68 H2b, R5) -/

/-- (#68 H2b, helper fm: C2') **The response's freshness over the image** `im` (raft's quarter of its image at
`Respond`, `gprot.imgQ`): `respFreshS` with the image's fields for raft's state: the stored term `ub` for the
term, the image's log, vote term and stored candidate `sc`. What the client compares, at the reply's report,
with the image then (unchanged since `Respond`: the freeze, C3''). -/
def respFreshImg (m : NetMsg) (ok : Bool) (rt : Nat) (im : Img) : Prop :=
  match m with
  | .ae _ T prev pt ents _ => rt = im.ub ∧
      (ok = true → rt = T ∧ prevMatch im.log prev pt ∧ matchedUpTo im.log prev ents ents.length)
  | .rv c T _ _ => rt = im.ub ∧ (ok = true → rt = T ∧ im.vterm = T ∧ (T = 0 ∨ im.sc = c))
  | .pv _ T li lt _ => (rt = im.ub ∨ (rt = T ∧ im.ub < T)) ∧ (ok = true → im.ub ≤ T ∧ upToDate li lt im.log)
  | .tn _ => True
  | .is _ _ _ _ => rt = im.ub

/-- (#68 H2b, helper hk: X1) **The TimeoutNow token, at a TimeoutNow's answer** (`respLaw`): the token at `b` for a
TimeoutNow (`.tn`), nothing for the other requests. (#68 H2b, helper hx: X3, notes §12.8) With it, at a TimeoutNow, the
client's mirror of the role at `Candidate` and the settled cell's `ready` (both from the `state` cell, `▷` as its
invariant holds them: `timeoutNow` answers after its `setState(Candidate)` returned, its observation settled), given
back with the token. -/
def tnArg (hk : RaftHooks GF) (i : SID) (m : NetMsg) (b : Bool) : IProp GF :=
  match m with
  | .tn _ => iprop(hk.elect.tnSt i b ∗ ▷ hk.elect.role i stCandidate ∗ ▷ hk.elect.ready i)
  | _ => iprop(True)

/-- (helper hk) At a TimeoutNow, the token (helper hx: X3, with the mirror at `Candidate` and `ready`). -/
theorem tnArg_tn (hk : RaftHooks GF) (i c : SID) (b : Bool) :
    tnArg (GF := GF) hk i (.tn c) b ⊣⊢
      hk.elect.tnSt i b ∗ ▷ hk.elect.role i stCandidate ∗ ▷ hk.elect.ready i := by
  simp only [tnArg]; exact .rfl

omit sem package_sem in
/-- (helper hk) A client whose TimeoutNow token is `True` (not used yet) lends and gets back nothing; (helper hx: X3) nor
the mirror and `ready`, when `True` (the kits). -/
theorem tnArg_true (hk : RaftHooks GF) (i : SID) (m : NetMsg) (b : Bool)
    (h : ∀ b' : Bool, hk.elect.tnSt i b' = iprop(True)) (hr : ∀ st : w32, hk.elect.role i st = iprop(True))
    (hy : hk.elect.ready i = iprop(True)) : ⊢ tnArg (GF := GF) hk i m b := by
  rcases m with _ | _ | _ | c | _
  all_goals first
    | (unfold tnArg; iintro; itrivial)
    | (simp only [tnArg]; rw [h b, hr, hy]; iintro; isplitr; · itrivial
       isplitr <;> (inext; itrivial))

omit sem package_sem in
/-- (helper hx: X3) The client's side of `tnArg`: at a TimeoutNow, the token, the mirror and `ready` (given back);
nothing otherwise. A law that keeps the mirror and `ready` as lent turns the token from `b` to `true`. -/
theorem tnArg_step (hk : RaftHooks GF) (i : SID) (m : NetMsg) (b : Bool) (E : CoPset)
    (h : hk.elect.tnSt i b ⊢ |={E}=> hk.elect.tnSt i true) :
    tnArg (GF := GF) hk i m b ⊢ |={E}=> tnArg hk i m true := by
  rcases m with _ | _ | _ | c | _
  all_goals first
    | (unfold tnArg; iintro -; imodintro; itrivial)
    | (simp only [tnArg]; iintro ⟨Ht, Hr, Hy⟩; imod h $$ Ht with Ht; imodintro; iframe)

/-- (#68 H2b, helper hz: notes §12.8.f G1) **What the response law gives back at once**: at a TimeoutNow, the mirror at
`Candidate` and `ready` (the `state` cell's, which closes at the law's end); the token itself comes back with the send
(`tnRet`), so the client holds raft's half of it from the answer to the send. -/
def tnArgR (hk : RaftHooks GF) (i : SID) (m : NetMsg) : IProp GF :=
  match m with
  | .tn _ => iprop(▷ hk.elect.role i stCandidate ∗ ▷ hk.elect.ready i)
  | _ => iprop(True)

/-- (helper hz: G1) **What the send gives back** (the response law's wand): at a TimeoutNow, the token at `true`. -/
def tnRet (hk : RaftHooks GF) (i : SID) (m : NetMsg) : IProp GF :=
  match m with
  | .tn _ => hk.elect.tnSt i true
  | _ => iprop(True)

theorem tnArgR_tn (hk : RaftHooks GF) (i c : SID) :
    tnArgR (GF := GF) hk i (.tn c) ⊣⊢ ▷ hk.elect.role i stCandidate ∗ ▷ hk.elect.ready i := by
  simp only [tnArgR]; exact .rfl

theorem tnRet_tn (hk : RaftHooks GF) (i c : SID) : tnRet (GF := GF) hk i (.tn c) ⊣⊢ hk.elect.tnSt i true := by
  simp only [tnRet]; exact .rfl

theorem tnRet_other (hk : RaftHooks GF) (i : SID) (m : NetMsg) (hm : ∀ c, m ≠ .tn c) :
    tnRet (GF := GF) hk i m ⊣⊢ iprop(True) := by
  rcases m with _ | _ | _ | c | _
  all_goals first | exact absurd rfl (hm c) | (simp only [tnRet]; exact .rfl)

omit sem package_sem in
/-- (helper hz: G1) The kits' `tnArgR` and `tnRet` (the hooks `True`). -/
theorem tnArgR_true (hk : RaftHooks GF) (i : SID) (m : NetMsg) (hr : ∀ st : w32, hk.elect.role i st = iprop(True))
    (hy : hk.elect.ready i = iprop(True)) : ⊢ tnArgR (GF := GF) hk i m := by
  rcases m with _ | _ | _ | c | _
  all_goals first
    | (unfold tnArgR; iintro; itrivial)
    | (simp only [tnArgR]; rw [hr, hy]; iintro; isplitr <;> (inext; itrivial))

omit sem package_sem in
theorem tnRet_true (hk : RaftHooks GF) (i : SID) (m : NetMsg) (h : ∀ b' : Bool, hk.elect.tnSt i b' = iprop(True)) :
    ⊢ tnRet (GF := GF) hk i m := by
  rcases m with _ | _ | _ | c | _
  all_goals first
    | (unfold tnRet; iintro; itrivial)
    | (simp only [tnRet]; rw [h true]; iintro; itrivial)

/-- (helper hk) Nothing to lend at a request other than a TimeoutNow. -/
theorem tnArg_other (hk : RaftHooks GF) (i : SID) (m : NetMsg) (b : Bool) (hm : ∀ c, m ≠ .tn c) :
    ⊢ tnArg (GF := GF) hk i m b := by
  rcases m with _ | _ | _ | c | _
  all_goals first | exact absurd rfl (hm c) | (unfold tnArg; iintro; itrivial)

/-- (#68 H2b, R5; helper fm: C2', C3'') **The client's response law** at server `i`, `NewRaft`'s premise (`isRaft`
keeps it): from the flight token of the request `m` raft answers (`Respond`) and the token naming its response
channel (`chan`, spsc names `γc`), with the stores' client halves as they are then (`A`, `B`, which raft holds in
`srvDurInv`) and their freshness (`respFresh`), raft's quarter of its image `im` with the freshness over it
(`respFreshImg`), and half of the main goroutine's pending-write record at `none` (`pw`: no write in progress),
the client makes its `done` token, which the answer carries (`raftAnn`), at the mask of `srvDurInv`'s opening.
It gives back the stores' halves and the image quarter, keeps the `pw` half, and returns the way to get it
back: once the answer is sent (the channel's producer token at the one value sent, `respSent`), raft calls
the returned wand. While the client holds the half, no write window of raft can open (each lends a half at
`some p`), so the client sees raft's durable state frozen from the answer to the send. A client that watches
nothing takes `done := True` and keeps nothing (`respLaw_trivial`). (#68 H2b, helper hk: X2) The client is also lent a
quarter of the role (`roleW`, main's), returned with the record's half once the answer is sent: the role does not change
between the answer and its send. (X1) At a TimeoutNow it takes the token (`tnArg`) and returns it at `true`. (#68 H2b,
helper hx: X3) There it is also lent the mirror of the role at `Candidate` and `ready` (`tnArg`), with the `state` cell
open (the law's mask leaves out `stateN`), so the client knows raft is a settled candidate when it answers. (#68 H2b,
helper hz: notes §12.8.f G1) The mirror and `ready` come back at once (`tnArgR`), the token at `true` only with the send
(`tnRet`, the wand's): the client holds raft's half of it until then. -/
def respLaw (γ : GNames) (rc : RCtx GF) (i : SID) : Prop :=
  ∀ (m : NetMsg) (ok : Bool) (rt : Nat) (A : LogAbs) (B : StableAbs) (im : Img) (γc : SpscNames) (st : w32) (b : Bool),
    respFresh m ok rt A B → respFreshImg m ok rt im →
    (rc.hk.net.tie i rc.dur.pw ∗ rc.hk.net.flight i m ∗ rc.hk.net.chan i m γc ∗ ▷ rc.ownL A ∗ ▷ rc.ownS B ∗ imgQ γ i im ∗
        ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half.half st ∗
        tnArg rc.hk i m b ⊢
      |={(⊤ \ ↑durN) \ ↑stateN}=> rc.hk.net.done i m γc ok rt ∗ ▷ rc.ownL A ∗ ▷ rc.ownS B ∗ imgQ γ i im ∗ tnArgR rc.hk i m ∗
        (∀ r : RPCResponse, spscProducer γc [r] ={⊤}=∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
          ghostVar rc.dur.role (1 : Qp).half.half st ∗ tnRet rc.hk i m))

/-- (#68 H2b, R5) The trivial hooks' response law. -/
theorem respLaw_trivial (γ : GNames) (rc : RCtx GF) (i : SID) (h : rc.hk = RaftHooks.trivial) : respLaw γ rc i := by
  intro m ok rt A B im γc st b _ _
  rw [h]
  simp only [RaftHooks.trivial, NetHooks.trivial]
  iintro ⟨-, -, -, HL, HS, Hq, Hpw, Hro, -⟩
  imodintro
  iframe HL HS Hq
  isplitr
  · iapply tnArgR_true _ i m (fun _ => rfl) rfl
  iintro %r -
  imodintro
  iframe
  iapply tnRet_true _ i m (fun _ => rfl)

/-- (hraft_robust L0) The pure premises of the pending step `p`'s law, over the protocol state `s`. -/
def pendPre (γ : GNames) (i : SID) (s : SState) : Pend → Prop
  | .app es => ∀ e ∈ es, e.term = s.term ∧ (e.kind = kCommand ∨ e.kind = kNoop ∨ e.kind = kBarrier)
  | .cfg e k _ => e.term = s.term ∧ e.kind = kConfig ∧ cfgValid γ.srvs (γ.cv e.data) ∧
      adjV (cfgOfC γ.cv s.log) (γ.cv e.data) ∧ lastCfgIdx s.log ≤ k ∧ γ.cfgFixed = false
  | .trunc prev pt ents _ j _ => prevMatch s.log prev pt ∧ matchedUpTo s.log prev ents j ∧
      j < ents.length ∧ prev + 1 + j ≤ s.log.length ∧ termAt s.log (prev + 1 + j) ≠ termAt ents (j + 1)
  | .fstore prev pt ents lci j lc _ => prevMatch s.log prev pt ∧ matchedUpTo s.log prev ents j ∧
      ((j < ents.length ∧ s.log.length = prev + j) ∨ (j = ents.length ∧ prev + j ≤ s.log.length)) ∧
      (∀ v, lc = some v → v ≤ prev + ents.length ∧ 0 < Min.min lci v)
  | .discard d => d.ℓ ≠ i ∧ 1 ≤ d.x ∧ ¬ prevMatch s.log d.x d.st
  | .vote _ li lt => s.vterm < s.term ∧ upToDate li lt s.log
  | .term (.set t) => s.term ≤ t
  | .term .elect => True

/-- (hraft_robust L0) The resources of the pending step `p`'s law besides gprot's halves (persistent
facts, receipts, operation tokens, the lent commitment configuration), over the protocol state `s`. -/
def pendHyps (γ : GNames) (i : SID) (s : SState) : Pend → IProp GF
  | .app es => iprop(leaderIs γ s.term i ∗ receipt es.length ∗
      ([∗list] e ∈ es.filter (fun e => decide (e.kind = kCommand)), ∃ n, opTok γ e.data n))
  | .cfg _ k p => iprop(leaderIs γ s.term i ∗ ccfgOwn γ i s.term (lastCfgIdx s.log) ∗
      commitIs γ s.term k p ∗ receipt 1)
  | .trunc prev pt ents lci _ _ => aeValid γ s.term prev pt ents lci
  | .fstore prev pt ents lci _ _ _ => aeValid γ s.term prev pt ents lci
  | .discard d => iprop(aeValid γ s.term d.x d.st [] d.x ∗ leaderIs γ s.term d.ℓ)
  | .vote c li lt => candIs γ c s.term li lt
  | .term tp => tpRes γ (some tp)

/-- (#68 H2b, hook R1) **The client's tokens a write's window carries** (`hk.net`, from the message
that justified the step), over the protocol state `s`: the vote for `c` (both vote writes) the
vote token of `c`'s election in `s.term` (helper ev: also for the server's own vote, `c = i`: `electSelf` has
its election's token from its term write's window given back, `winPost`), a term step adopting `t > s.term`
some server's term token of `t`. (A store wrapper that reports the write learns them from the window.) -/
def pendAnn (hk : RaftHooks GF) (i : SID) (s : SState) : Pend → IProp GF
  | .vote c li lt => hk.net.vote c s.term li lt
  | .term (.set t) => iprop(⌜t = s.term⌝ ∨ ∃ j : SID, hk.net.term j t)
  | _ => iprop(True)

instance pendAnn_persistent (hk : RaftHooks GF) i s p : Persistent (pendAnn (GF := GF) hk i s p) := by
  unfold pendAnn; rcases p with _ | _ | _ | _ | _ | _ | (_ | _) <;> infer_instance

/-- (#68 H2b, R5) **The flight token lent to the window of the step `p`** at the state `s`: a follower's
append or truncation (`appendEntries`) is made for the request in flight, an append of term `s.term` from
`snd` (the step records it, so that the window given back holds the same token), whose flight token the window holds until the write's commit point (the client's store
wrapper sees which request the write is for); no token for the other steps. (#68 H2b, helper hr: P5-G3) A follower's
write lends the pre-election epoch token too, at `none`: raft writes a follower's log only with its epoch closed (a
follower's is, and a transfer candidate's: `timeoutNow`'s `setState(Candidate)` closed it before the flag's store). -/
def winFlight (hk : RaftHooks GF) (i : SID) (s : SState) : Pend → IProp GF
  | .fstore prev pt ents lci _ _ snd => iprop(hk.net.flight i (.ae snd s.term prev pt ents lci) ∗ hk.elect.pvSt i none)
  | .trunc prev pt ents lci _ snd => iprop(hk.net.flight i (.ae snd s.term prev pt ents lci) ∗ hk.elect.pvSt i none)
  | _ => iprop(True)

/-- (#68 H2b, R5) A step that is no follower's write lends no flight token. -/
theorem winFlight_true (hk : RaftHooks GF) (i : SID) (s : SState) (p : Pend)
    (h : (∀ prev pt ents lci j lc snd, p ≠ .fstore prev pt ents lci j lc snd) ∧
      ∀ prev pt ents lci j snd, p ≠ .trunc prev pt ents lci j snd) :
    ⊢ winFlight (GF := GF) hk i s p := by
  rcases p with _ | _ | ⟨prev, pt, ents, lci, j, snd⟩ | ⟨prev, pt, ents, lci, j, lc, snd⟩ | _ | _ | _
  all_goals first
    | exact absurd rfl (h.1 _ _ _ _ _ _ _)
    | exact absurd rfl (h.2 _ _ _ _ _ _)
    | (unfold winFlight; iintro; itrivial)

/-- (#68 H2b) A step without client tokens. -/
theorem pendAnn_true (hk : RaftHooks GF) (i : SID) (s : SState) (p : Pend)
    (h : (∀ c li lt, p ≠ .vote c li lt) ∧ ∀ t, p ≠ .term (.set t)) : ⊢ pendAnn (GF := GF) hk i s p := by
  rcases p with _ | _ | _ | _ | _ | ⟨c, li, lt⟩ | (⟨t⟩ | _)
  all_goals first
    | exact absurd rfl (h.1 _ _ _)
    | exact absurd rfl (h.2 _)
    | (unfold pendAnn; iintro; itrivial)

/-- (hraft_robust, R2) A quarter of the main goroutine's view of its state (`srvV` is two of them). -/
def srvVq (rc : RCtx GF) (s : SState) : IProp GF :=
  ghostVar rc.dur.sv (1 : Qp).half.half (s, (none : Option TermPend), (none : Option DiscPend))

/-- (hraft_robust, R5 Q7) A quarter of the main goroutine's view inside a pending phase (`srvVP`). -/
def srvVPq (rc : RCtx GF) (s : SState) (tp : Option TermPend) (dp : Option DiscPend) : IProp GF :=
  ghostVar rc.dur.sv (1 : Qp).half.half (s, tp, dp)

/-- (hraft_robust, R5 Q7) The pending discard while the step `p`'s write is in its window: an install's
discard is written with its discard recorded (`dp = some d`), every other write with none. -/
def pendDp : Pend → Option DiscPend
  | .discard d => some d
  | _ => none

/-- (#68 H2 R3) **`j`'s pre-vote grant to candidate `i` for `T`, as reported** (persistent): the candidate's own, or
a granted pre-vote response carrying its voter's annotation (`respAnn`, hook R2). -/
def pgAnn (hk : RaftHooks GF) (i : SID) (T e : Nat) (j : SID) : IProp GF :=
  iprop(⌜j = i⌝ ∨ ∃ (li lt rt : Nat), respAnn hk j (.pv i T li lt e) true rt)

instance pgAnn_persistent hk i T e j : Persistent (pgAnn (GF := GF) hk i T e j) := by
  unfold pgAnn; infer_instance

/-- (#68 H2 R3) **A pre-election of `i` for `T` won, as reported** (persistent): the voters `G` of the configuration
of some log `L` (the log whose configuration `runCandidate` counted against) are a quorum of it, each granted its
pre-vote and reported it (`pgAnn`). (#68 H2b, helper ev) `L` is known to the leader logs (`llogPre`: it was the
candidate's log), so that a client knows its configuration (under a fixed one, `gprot.llogPre_fixed_quorum`). -/
def pvQuorum (γ : GNames) (hk : RaftHooks GF) (i : SID) (T e : Nat) : IProp GF :=
  iprop(∃ (L : RLog) (G : List SID), ⌜isQuorumOf (cfgOfC γ.cv L) G⌝ ∗ llogPre γ (lastTerm L) L ∗
    [∗list] j ∈ G, pgAnn hk i T e j)

instance pvQuorum_persistent γ hk i T e : Persistent (pvQuorum (GF := GF) γ hk i T e) := by
  unfold pvQuorum; infer_instance

/-- (#68 H2 R3) **Why the main goroutine starts an election of `T`** (the window of its term write, `.term .elect`;
B's `MayStartElection`): pre-vote is disabled in its configuration (`rc.pvd`), or it is the candidate of a
leadership transfer ((#68 H2b, helper hk: X1) the TimeoutNow token it lends, `rc.hk.elect.tnSt i b`, at `b = true`), or
it won a pre-election, as reported (`pvQuorum`: `runCandidate`'s pre-vote tally, `pvTally`). -/
def electWhy (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) :
    IProp GF :=
  iprop(⌜rc.pvd = true⌝ ∨ ⌜b = true⌝ ∨ ∃ e li lt : Nat, ⌜o = some (e, T, li, lt)⌝ ∗ pvQuorum γ rc.hk i T e)

instance electWhy_persistent γ rc i T b o : Persistent (electWhy (GF := GF) γ rc i T b o) := by
  unfold electWhy; infer_instance

/-- (#68 H2 R3) The election's justification in the window of the step `p` (only an election's term write has
one): (#68 H2b, helper hk: X1) the TimeoutNow token at some `b`, lent, with why (`electWhy … b`). -/
def winElect (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) : Pend → IProp GF
  | .term .elect => iprop(∃ (b : Bool) (o : Option (Nat × Nat × Nat × Nat)), rc.hk.elect.tnSt i b ∗
      rc.hk.elect.pvSt i o ∗ electWhy γ rc i (s.term + 1) b o)
  | _ => iprop(True)

theorem winElect_other (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) (h : p ≠ .term .elect) :
    ⊢ winElect (GF := GF) γ rc i s p := by
  rcases p with _ | _ | _ | _ | _ | _ | (_ | _)
  all_goals first | exact absurd rfl h | (unfold winElect; iintro; itrivial)

/-- (#68 H2 R6) **A quarter of the role** (`rc.dur.role`, the `state` cell's value: cell ½, main goroutine ½):
what the main goroutine lends to its write windows (`winRole`) and to the observers of a role change (`obsRole`).
While it is lent, the role is `st` (only the main goroutine changes it, `setState`, with its whole half), and
`Raft.State()` returns `st` exactly (`Raft.State.spec`'s first form). -/
def roleW (rc : RCtx GF) (st : w32) : IProp GF := ghostVar rc.dur.role (1 : Qp).half.half st

/-- (#68 H2b, helper rl) **The role a write of the step `p` is made in** (at the state `s`): the term adopted from a
message (`.term (.set t)` past `s.term`) as a follower (every such write follows raft's `setState(Follower)`; the
binding's `AdoptTerm` makes the checker's role follower); an election's term write as a candidate (`electSelf`,
after `runCandidate`'s `setState(Candidate)`); a leader's appends (`.app`, `.cfg`: `dispatchLogs`,
`appendConfigurationEntry`) as the leader; a follower's append or truncation (`.fstore`, `.trunc`: `appendEntries`,
after its step-down check) not as the leader. -/
def winRoleOk (s : SState) : Pend → w32 → Prop
  | .term (.set t), st => s.term < t → st = stFollower
  | .term .elect, st => st = stCandidate
  | .app _, st => st = stLeader
  | .cfg _ _ _, st => st = stLeader
  | .fstore _ _ _ _ _ _ _, st => st ≠ stLeader
  | .trunc _ _ _ _ _ _, st => st ≠ stLeader
  | _, _ => True

/-- (#68 H2 R6) **The role in the window of the step `p`**: a quarter of it (`roleW`), held by the window until the
write's commit point; for a discard (an install's, or `NewRaft`'s fix 2 at the boot, before the role exists) maybe
none. (#68 H2b, with R5; helper rl) The role is the one the write is made in (`winRoleOk`). -/
def winRole (rc : RCtx GF) (s : SState) (p : Pend) : IProp GF :=
  iprop((∃ st : w32, roleW rc st ∗ ⌜winRoleOk s p st⌝) ∨ ⌜∃ d, p = .discard d⌝)

/-- (hraft_robust, R2) A quarter of the main goroutine's stable-store view (`stVS` is two of them). -/
def stVq (rc : RCtx GF) (D : StableAbs) (g : w64) : IProp GF := ghostVar rc.dur.st (1 : Qp).half.half (D, g)

/-- (hraft_robust, R2) What a crash needs of a write's surviving image, beyond the step's premises: a log
write makes the staged commit index (written with it) durable (for a follower's append that learns a
commit, at most the commit it learns); the vote's second write finds the candidate stored by its first;
(#68 H2b, helper rf) a leader's batch has at most 65 entries (`MaxAppendEntries + 1`, `leaderLoop`'s group
commit: a follower's batch has at most 64, `aeValid`). -/
def winPure (s : SState) (D : StableAbs) (g : w64) : Pend → Prop
  | .app es => uint.nat g ≤ s.dur.1 ∧ es.length ≤ 65
  | .cfg _ _ _ => uint.nat g ≤ s.dur.1
  | .fstore _ _ _ lci _ lc _ => (lc = none → uint.nat g ≤ s.dur.1) ∧
      (∀ v, lc = some v → uint.nat g ≤ Min.min lci v)
  | .vote c _ _ => D.bytes.lookup (go!"LastVoteCand" : List w8) = some c
  | _ => True

/-- (#68 H2b, helper fy) **A window's half of the main goroutine's pending-write record**, at `some p`: for a
write that fires a step at its commit, the window's quarters (`pwW`: the second one the store may deposit with the
client, raft lending both at the step); for a discard (a write under a snapshot, no record lent), a half. -/
def pwWin (rc : RCtx GF) (i : SID) (p : Pend) : IProp GF :=
  match p with
  | .discard _ => iprop(ghostVar rc.dur.pw (1 : Qp).half (some p))
  | .app _ | .cfg _ _ _ | .trunc _ _ _ _ _ _ | .fstore _ _ _ _ _ _ _ | .vote _ _ _ | .term _ =>
    pwW rc.hk i rc.dur.pw (some p)

/-- (helper fy) A window's half of the record refutes the record at `none` (no window open). -/
theorem pwWin_none (rc : RCtx GF) (i : SID) (p : Pend) (q : Qp) :
    pwWin rc i p ∗ ghostVar rc.dur.pw q (none : Option Pend) ⊢ False := by
  cases p <;> simp only [pwWin]
  case discard d =>
    iintro ⟨H1, H⟩
    icombine H1 H gives %h
    exact absurd h.2 (by simp)
  all_goals
    iintro H
    ihave ⟨%e, -⟩ := pwW_agree rc.hk i rc.dur.pw _ (none : Option Pend) q $$ H
    exact absurd e (by simp)

/-- (hraft_robust L0, R1 §3) **The window resource of a write that fires `p`** at the state `s` (a
parameter; the crash law and a store's window take `∃ s p`): a quarter of the main goroutine's views of
`s` and of the stable store (R2: the writer keeps the other quarters, so the window it gets back agrees
with its own `s`, `D`, `g`), the facts a crash needs of the surviving image (`winPure`), and the main
goroutine's view of `s` (lent to the store, so `s` is frozen in the window: only the main goroutine
changes it), and the law's premises over `s`. The write's caller lends it (the contracts' `W`); the
write's atomic update gives it back, and the store's crash lemma, if the new contents survived. -/
def winRes (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) : IProp GF :=
  iprop(pwWin rc i p ∗ srvVPq rc s none (pendDp p) ∗ (∃ (D : StableAbs) (g : w64), stVq rc D g ∗ ⌜winPure s D g p⌝) ∗
    pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p⌝ ∗ winRole rc s p ∗ winElect γ rc i s p ∗
    winFlight rc.hk i s p)

/-- (#68 H2b, helper ht: P5-G7) **A write's window as its store gives it back** (`stWinB`): `winRes` without the
election's justification (`winElect`), whose tokens the client keeps (`winRes_back` drops it; the election's
`winPost` gives raft its tokens back), so a client with exclusive tokens is not asked for them twice. -/
def winResB (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) : IProp GF :=
  iprop(pwWin rc i p ∗ srvVPq rc s none (pendDp p) ∗ (∃ (D : StableAbs) (g : w64), stVq rc D g ∗ ⌜winPure s D g p⌝) ∗
    pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p⌝ ∗ winRole rc s p ∗ winFlight rc.hk i s p)

/-- (helper ht: P5-G7) The window given back, its election's justification dropped. -/
theorem winRes_winResB (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (p : Pend) :
    winRes (GF := GF) γ rc i s p ⊢ winResB γ rc i s p := by
  unfold winRes winResB
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, -, H9⟩
  iframe

/-- (stage 3) **The FSM goroutine's answer to a snapshot request** `f` (`fsmSnapshotCh`): nil with the
request's fields set to the FSM's position `x ≥ 1` (at most the end of an item it processed, `batchLe`), its
term `tx` (the committed entry's, `CIdx`) and an `FSMSnapshot` of the state there (`fsmSnapOk`); or
`ErrNothingNewToSnapshot` (nothing applied yet). -/
def snapReqQ (γ : GNames) (rc : RCtx GF) (f : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = interface.nil⌝ ∗ ∃ (x tx m : Nat) (snap : GoInterfaceOk),
      f.[reqSnapshotFuture, go!"index"] ↦ W64 x ∗ f.[reqSnapshotFuture, go!"term"] ↦ W64 tx ∗
      f.[reqSnapshotFuture, go!"snapshot"] ↦ GoInterface.ok snap ∗
      ⌜1 ≤ x⌝ ∗ batchLe rc m x ∗ (∃ e : Entry, CIdx γ x e ∗ ⌜e.term = tx⌝) ∗
      fsmSnapOk snap rc.snapP x) ∨
    (isRaftErr .nothingNewToSnapshot err ∗
      (∃ (x tx : w64) (sn : GoInterface), f.[reqSnapshotFuture, go!"index"] ↦ x ∗
        f.[reqSnapshotFuture, go!"term"] ↦ tx ∗ f.[reqSnapshotFuture, go!"snapshot"] ↦ sn)))

/-- (stage 3) **A snapshot request** on `fsmSnapshotCh` (`takeSnapshot`): its fields (for the FSM
goroutine to set) and the responder side answering `snapReqQ`. -/
def snapReqP (γ : GNames) (rc : RCtx GF) (f : Loc) : IProp GF :=
  iprop((∃ (x tx : w64) (sn : GoInterface), f.[reqSnapshotFuture, go!"index"] ↦ x ∗
      f.[reqSnapshotFuture, go!"term"] ↦ tx ∗ f.[reqSnapshotFuture, go!"snapshot"] ↦ sn) ∗
    deferResp (f.[reqSnapshotFuture, go!"deferError"]) (snapReqQ γ rc f))

/-- (stage 3) **The main loop's answer to a configurations request** `f` for the FSM position `x`:
nil with the configurations (stage 4: the committed one, a valid configuration `ss` at its index `ci`,
which is the committed log's at `x` unless it is above `x`, `snapCfg`; `takeSnapshot` refuses a
committed index above the snapshot's; stage 3: the bootstrap configuration at index 1), `x` at most `i`'s
durable prefix and `lastApplied` (`durLb`, `applLb`) and the compaction frontier raised to `x`
(`compLb`; one answer for the three: the configurations request is the snapshot goroutine's only
exchange with the main loop, review tier 2); or (the leader loop
during a leadership transfer) `ErrLeadershipTransferInProgress`. -/
def cfgReqQ (γ : GNames) (rc : RCtx GF) (i : SID) (f : Loc) (x : Nat) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = interface.nil⌝ ∗ ∃ cf : configurations,
      f.[configurationsFuture, go!"configurations"] ↦ cf ∗
      (∃ ss : List Server, cfgVal γ cf.committed' ss ∗
        (⌜x < uint.nat cf.committedIndex'⌝ ∨ snapCfg γ x (uint.nat cf.committedIndex') ss)) ∗
      durLb γ i x ∗ applLb rc x ∗ compLb rc x) ∨
    (isRaftErr .leadershipTransferInProgress err ∗
      ∃ cf : configurations, f.[configurationsFuture, go!"configurations"] ↦ cf))

/-- (stage 3) **A configurations request** on `configurationsCh` (`takeSnapshot`, after the FSM
answered its snapshot request at `x ≥ 1`, at most the end of an item sent on `fsmMutateCh`): its field and
the responder side answering `cfgReqQ`. -/
def cfgReqP (γ : GNames) (rc : RCtx GF) (i : SID) (f : Loc) : IProp GF :=
  iprop(∃ (x m : Nat), ⌜1 ≤ x⌝ ∗ batchLe rc m x ∗
    (∃ cf : configurations, f.[configurationsFuture, go!"configurations"] ↦ cf) ∗
    deferResp (f.[configurationsFuture, go!"deferError"]) (cfgReqQ γ rc i f x))

/-- (stage 3) **A user snapshot request** on `userSnapshotCh` (`Raft.Snapshot()`): its `opener` and
the responder side (answer anything, once). -/
def userSnapP (f : Loc) : IProp GF :=
  iprop((∃ op : GoFunc, f.[userSnapshotFuture, go!"opener"] ↦ op) ∗
    deferResp (f.[userSnapshotFuture, go!"deferError"]) (fun _ => iprop(True)))

/-! ## Observers -/

/-- (#68 H2b, helper lc) **An observer is registered** (persistent; `RegisterObserver`'s post): the observers map
is not empty (`observersP`), so `Raft.observe` calls a filter. -/
def obsRegW (rc : RCtx GF) : IProp GF := monoNatLbOwn rc.dur.reg 1

instance obsRegW_persistent rc : Persistent (obsRegW (GF := GF) rc) := by
  unfold obsRegW; infer_instance

/-- (#68 H2b, helper lc) The observation token's state: before the observers (`false`), registered at the change
(`k = 1`) only with raft's `obsRegW`; after a filter ran (`true`), settled (`k ≠ 1`). -/
def obsDueOk (rc : RCtx GF) : Bool → Nat → IProp GF
  | false, k => iprop(⌜k = 1⌝ -∗ obsRegW rc)
  | true, k => iprop(⌜k ≠ 1⌝)

instance obsDueOk_persistent rc b k : Persistent (obsDueOk (GF := GF) rc b k) := by
  unfold obsDueOk; rcases b <;> infer_instance

/-- What an observer's filter gets with observation data `d` (and gives back), indexed by the
server's protocol state `s`: for the `Leader` state (`setState(Leader)`, by the main goroutine as
it becomes leader), the server's `leaderIs` witness (hraft_robust L0: no longer its protocol state,
which is in `srvDurInv`) and (#68 H2 R3) the election it won, as reported (`voteQuorum`); otherwise only
that a `RaftState` observation carries a `uint32` (`s` is then irrelevant), (#68 H2b, helper rw) and that
it is `Follower` or `Candidate` (`setState` stores only a role, `stateCell`; no program calls `Shutdown`,
so no observation of `Shutdown`: the tracer's observer reports only roles the checker knows). -/
def obsArg (γ : GNames) (hk : RaftHooks GF) (i : SID) (s : SState) (d : GoInterface) : IProp GF := by
  classical
  exact if d = leaderObs then iprop(leaderIs γ s.term i ∗ voteQuorum γ hk i s.term ∗ (voteIs γ i s.term i ∨ ∃ (L : RLog) (G : List SID), ⌜i ∉ cfgOfC γ.cv L ∧ isQuorumOf (cfgOfC γ.cv L) G⌝ ∗ llogPre γ (lastTerm L) L) ∗
      hk.elect.ran i s.term)
    else iprop(⌜∀ v, d = interface.mkOk RaftState.ty v →
      ∃ st : w32, v = #st ∧ (st = stFollower ∨ st = stCandidate)⌝)

instance obsArg_persistent γ hk i s d : Persistent (obsArg (GF := GF) γ hk i s d) := by
  unfold obsArg; split <;> infer_instance

/-- (#68 H2b, helper tn) **Observed as leader, if at `Leader`**: the hook `led` once the observation of a change to
`st = Leader` is given back (`roleLaw`'s second part); persistent. (Helper af) Of the term `T` led (`setState`'s
`s.term`). -/
def ledIf (hk : RaftHooks GF) (i : SID) (st : w32) (T : Nat) : IProp GF :=
  iprop(⌜st ≠ stLeader⌝ ∨ hk.elect.led i T)

instance ledIf_persistent hk i st T : Persistent (ledIf (GF := GF) hk i st T) := by
  unfold ledIf; infer_instance

/-- (#68 H2b, helper af) **What `setState(st)`'s caller lends the client's role law with the observation's return**:
at `Leader`, its view of its protocol state `s` (`srvV`, so the client reads the crash state's term, `s.term`, the term
it leads), given back. -/
def srvVIf (rc : RCtx GF) (s : SState) (st : w32) : IProp GF :=
  iprop(⌜st ≠ stLeader⌝ ∨ srvV rc s)

/-- (#68 H2b, helper hr: P5a) **The main goroutine's election tokens at the values `b`, `o`** in the role `st`: the
TimeoutNow token (`tnSt`) and the pre-election epoch token (`pvSt`), the epoch closed (`none`) unless a candidate (every
store of the role closes it, `roleLaw`; only `preElectSelf`, a candidate's, opens one). -/
def mslotV (hk : RaftHooks GF) (i : SID) (st : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) : IProp GF :=
  iprop(hk.elect.tnSt i b ∗ hk.elect.pvSt i o ∗ ⌜st ≠ stCandidate → o = none⌝)

/-- (helper hr) **The main goroutine's election tokens** at some values (`mainOwnAt`'s slot). -/
def mslot (hk : RaftHooks GF) (i : SID) (st : w32) : IProp GF :=
  iprop(∃ (b : Bool) (o : Option (Nat × Nat × Nat × Nat)), mslotV hk i st b o)

/-- (#68 H2b, helper hk: X1) **The TimeoutNow token at a store of the role `st`** (`setState`, `roleLaw`): a change to
`Candidate` lends nothing; any other takes the token at some value and gives it back at `false`. (#68 H2b, helper hr:
P5c, P5-G3) Every store, `Candidate` too, takes the pre-election epoch token at some value and gives it back at
`none`: the epoch closes before `timeoutNow`'s flag store. -/
def tnIn (hk : RaftHooks GF) (i : SID) (st : w32) : IProp GF :=
  iprop((⌜st = stCandidate⌝ ∨ ∃ b : Bool, hk.elect.tnSt i b) ∗ ∃ o : Option (Nat × Nat × Nat × Nat), hk.elect.pvSt i o)

/-- (helper hk) What `tnIn` gives back. -/
def tnOut (hk : RaftHooks GF) (i : SID) (st : w32) : IProp GF :=
  iprop((⌜st = stCandidate⌝ ∨ hk.elect.tnSt i false) ∗ hk.elect.pvSt i none)

/-- (helper hk) The tokens, for `setState` to a role other than `Candidate` (`tnIn`). -/
theorem tnIn_of (hk : RaftHooks GF) (i : SID) (st0 st : w32) :
    mslot hk i st0 ⊢ tnIn hk i st := by
  unfold mslot mslotV
  iintro ⟨%b, %o, Hb, Ho, -⟩; unfold tnIn; isplitl [Hb]
  · iright; iexists b; iexact Hb
  · iexists o; iexact Ho

/-- (helper hr) `tnIn_of` at the values. -/
theorem tnIn_ofV (hk : RaftHooks GF) (i : SID) (st0 st : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) :
    mslotV hk i st0 b o ⊢ tnIn hk i st := by
  iintro H; iapply tnIn_of hk i st0 st; unfold mslot; iexists b, o; iexact H

/-- (helper hk) The tokens, back from `setState` to a role other than `Candidate` (`tnOut`). -/
theorem tnOut_neV (hk : RaftHooks GF) (i : SID) (st : w32) (h : st ≠ stCandidate) :
    tnOut hk i st ⊢ mslotV hk i st false none := by
  unfold tnOut mslotV
  iintro ⟨(%h' | H), Ho⟩
  · exact absurd h' h
  · iframe; ipureintro; intro _; rfl

/-- (helper hk) The tokens, back from `setState` to a role other than `Candidate` (`tnOut`). -/
theorem tnOut_ne (hk : RaftHooks GF) (i : SID) (st : w32) (h : st ≠ stCandidate) :
    tnOut hk i st ⊢ mslot hk i st := by
  iintro H; unfold mslot; iexists false, none; iapply tnOut_neV hk i st h $$ H

/-- (helper hr) `setState(Candidate)`: the TimeoutNow token kept, the epoch lent and given back closed. -/
theorem tnIn_candV (hk : RaftHooks GF) (i : SID) (st0 : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) :
    mslotV hk i st0 b o ⊢ tnIn hk i stCandidate ∗ (tnOut hk i stCandidate -∗ mslotV hk i stCandidate b none) := by
  unfold mslotV tnIn tnOut
  iintro ⟨Hb, Ho, -⟩
  isplitl [Ho]
  · isplitr; · ileft; ipureintro; rfl
    iexists o; iexact Ho
  iintro ⟨-, Ho⟩
  iframe; ipureintro; intro _; rfl

/-- (helper hr) The tokens stay a candidate's (no epoch constraint on a candidate). -/
theorem mslot_cand (hk : RaftHooks GF) (i : SID) (st : w32) : mslot hk i st ⊢ mslot hk i stCandidate := by
  unfold mslot mslotV
  iintro ⟨%b, %o, Hb, Ho, -⟩
  iexists b, o; iframe; ipureintro; intro h; exact absurd rfl h

/-- (#68 H2b, helper hr: O5) **A handler's election tokens, relative to its entry's** (`b`, `o` in the role `st`): kept
in the same role, or (a step down to `Follower`) the epoch closed. -/
def mslotJ (hk : RaftHooks GF) (i : SID) (st : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) (st1 : w32) :
    IProp GF :=
  iprop(∃ (b1 : Bool) (o1 : Option (Nat × Nat × Nat × Nat)), mslotV hk i st1 b1 o1 ∗
    ⌜(st1 = st ∧ b1 = b ∧ o1 = o) ∨ (st1 = stFollower ∧ o1 = none)⌝)

/-- (helper hr) At the entry. -/
theorem mslotJ_keep (hk : RaftHooks GF) (i : SID) (st : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) :
    mslotV hk i st b o ⊢ mslotJ hk i st b o st := by
  iintro H; unfold mslotJ; iexists b, o; iframe H; ipureintro; exact Or.inl ⟨rfl, rfl, rfl⟩

/-- (helper hr) The tokens lent to a step down (`tnIn`). -/
theorem mslotJ_tnIn (hk : RaftHooks GF) (i : SID) (st : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat))
    (st1 st' : w32) : mslotJ hk i st b o st1 ⊢ tnIn hk i st' := by
  unfold mslotJ
  iintro ⟨%b1, %o1, H, -⟩; iapply tnIn_ofV hk i st1 st' b1 o1 $$ H

/-- (helper hr) The tokens back from a step down to `Follower`. -/
theorem mslotJ_down (hk : RaftHooks GF) (i : SID) (st : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) :
    tnOut hk i stFollower ⊢ mslotJ hk i st b o stFollower := by
  iintro H
  unfold mslotJ
  iexists false, none
  isplitl [H]; · iapply tnOut_neV hk i stFollower (by decide) $$ H
  ipureintro; exact Or.inr ⟨rfl, rfl⟩

/-- (helper hr: P5-G3) The epoch closed, lent (to a follower's log write's window, `winFlight`) and back. -/
theorem mslotJ_pvNone (hk : RaftHooks GF) (i : SID) (st : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat))
    (st1 : w32) (h : st1 ≠ stCandidate ∨ o = none) :
    mslotJ hk i st b o st1 ⊢ hk.elect.pvSt i none ∗ (hk.elect.pvSt i none -∗ mslotJ hk i st b o st1) := by
  unfold mslotJ mslotV
  iintro ⟨%b1, %o1, ⟨Hb, Ho, %hinv⟩, %hrel⟩
  have ho1 : o1 = none := by
    rcases hrel with ⟨-, -, h3⟩ | ⟨-, h2⟩
    · rcases h with h | h
      · exact hinv h
      · rw [h3, h]
    · exact h2
  subst ho1
  iframe Ho
  iintro Ho
  iexists b1, none
  isplitl [Hb Ho]
  · iframe; ipureintro; exact hinv
  ipureintro; exact hrel

/-- (helper hr) `tnIn_cand` at a role equal to `Candidate`. -/
theorem tnIn_candS (hk : RaftHooks GF) (i : SID) (st0 st' : w32) (h : st' = stCandidate) :
    mslot hk i st0 ⊢ tnIn hk i st' ∗ (tnOut hk i st' -∗ mslot hk i st') := by
  subst h
  unfold mslot
  iintro ⟨%b, %o, H⟩
  icases tnIn_candV hk i st0 b o $$ H with ⟨Hi, Hk⟩
  iframe Hi; iintro Ho; iexists b, none; iapply Hk $$ Ho

/-- (helper hr) `tnIn_candV` at some values. -/
theorem tnIn_cand (hk : RaftHooks GF) (i : SID) (st0 : w32) :
    mslot hk i st0 ⊢ tnIn hk i stCandidate ∗ (tnOut hk i stCandidate -∗ mslot hk i stCandidate) := by
  unfold mslot
  iintro ⟨%b, %o, H⟩
  icases tnIn_candV hk i st0 b o $$ H with ⟨Hi, Hk⟩
  iframe Hi; iintro Ho; iexists b, none; iapply Hk $$ Ho

/-- (#68 H2b, helper hr: P5b) **The client's pre-election open law** at server `i` (a part of `roleLaw`, so `NewRaft`'s
premise and kept by `isRaft`): at `preElectSelf`, from the main goroutine's quarter of its view of its state `s`
(`srvVq`), its role quarter at `Candidate` (`roleW`) and the pre-election epoch token at any `o`, the client opens a
fresh epoch `e` for the request of term `s.term + 1` with last entry `(|s.log|, lastTerm s.log)`: the token at
`some (e, …)` and the epoch's persistent read (`pvRd`), which `preElectSelf`'s goroutines pass to the transport with
each request. A client that watches nothing takes `pvSt`, `pvRd := True` (`pvOpen_true`). (#68 H2b, helper ht: P5-G5,
fix (a)) Raft lends the client's mirror of its role (`rc.hk.elect.role i stCandidate`, the `state` cell's, under the cell's later,
which `preElectSelf` opens around the call), so the law runs at `⊤ \ stateN`. -/
def pvOpen (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(□ ∀ (s : SState) (o : Option (Nat × Nat × Nat × Nat)), srvVq rc s -∗ roleW rc stCandidate -∗
    ▷ rc.hk.elect.role i stCandidate -∗
    rc.hk.elect.pvSt i o ={⊤ \ ↑stateN}=∗ ∃ e : Nat, srvVq rc s ∗ roleW rc stCandidate ∗
      ▷ rc.hk.elect.role i stCandidate ∗
      rc.hk.elect.pvSt i (some (e, s.term + 1, s.log.length, lastTerm s.log)) ∗
      rc.hk.elect.pvRd i e (s.term + 1) s.log.length (lastTerm s.log))

instance pvOpen_persistent γ rc i : Persistent (pvOpen (GF := GF) γ rc i) := by
  unfold pvOpen; infer_instance

omit sem package_sem in
/-- (helper hr) A client whose epoch tokens are `True` opens nothing. -/
theorem pvOpen_true (γ : GNames) (rc : RCtx GF) (i : SID)
    (hp : ∀ o, rc.hk.elect.pvSt i o = iprop(True)) (hr : ∀ e T li lt, rc.hk.elect.pvRd i e T li lt = iprop(True)) :
    ⊢ pvOpen (GF := GF) γ rc i := by
  unfold pvOpen
  iintro !> %s %o Hs Hr Hm -
  imodintro
  iexists 0
  iframe Hs Hr Hm
  rw [hp, hr]
  isplitl <;> itrivial

/-- (#68 H2b, helper rx) **The client's role law** at server `i`, `NewRaft`'s premise (`isRaft` keeps it):
at every store of the `state` cell (`setState(st)`, by the main goroutine, the cell at `st0`), with what the
observers of the change get (`obsArg`, persistent: for `Leader`, the election won), the client moves its mirror
of the role (`rc.hk.elect.role i`, in the cell's invariant) from `st0` to `st`, in the same atomic step (at the
mask of the cell's invariant opening). So the mirror is always the cell's value, and `Raft.State()` hands it to
the client at its read (`Raft.State.spec`'s third form). A client that watches nothing takes `role := True`
(`roleLaw_trivial`). (#68 H2b, helper lcd) Persistent, not pure: the client proves it in its invariants' context
(the deployment's role invariant names raft's context, which the hooks cannot). (#68 H2b, helper hk: X1) At a change to a
role other than `Candidate` it takes the TimeoutNow token and gives it back at `false` (`tnIn`, `tnOut`); (helper hr:
P5c, P5-G3) at every change it takes the pre-election epoch token and gives it back at `none`. (helper hr: P5b) Its third
part is the pre-election open law (`pvOpen`). -/
def roleLaw (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop((□ ∀ (st0 st : w32) (s : SState), ⌜st = stFollower ∨ st = stCandidate ∨ st = stLeader⌝ -∗
    ⌜st = stLeader → st0 = stCandidate⌝ -∗
    obsArg γ rc.hk i s (interface.mkOk RaftState.ty #st) ∗ rc.hk.elect.role i st0 ∗ rc.hk.elect.ready i ∗
      tnIn rc.hk i st -∗
      |={(⊤ \ ↑stateN) \ ↑durN}=> rc.hk.elect.role i st ∗ tnOut rc.hk i st ∗
        ∃ k : Nat, rc.hk.elect.due i st k s.term ∗ obsDueOk rc false k ∗ ⌜st0 = st → k ≠ 1⌝) ∗
  (□ ∀ (st : w32) (k : Nat) (s : SState), ⌜k ≠ 1⌝ -∗ rc.hk.elect.due i st k s.term -∗ srvVIf rc s st -∗
    |={⊤}=> rc.hk.elect.ready i ∗ srvVIf rc s st ∗ ledIf rc.hk i st s.term) ∗
  pvOpen γ rc i)

instance roleLaw_persistent γ rc i : Persistent (roleLaw (GF := GF) γ rc i) := by
  unfold roleLaw; infer_instance

/-- (#68 H2b, helper lcd) The role law does not depend on raft's internal names. -/
theorem roleLaw_names (γ : GNames) (rc : RCtx GF) (i : SID) (nm : RNames) :
    roleLaw γ rc i ⊢ roleLaw γ { rc with names := nm } i := by
  with_unfolding_all exact .rfl

/-- (#68 H2b, helper rx) The trivial hooks' role law. -/
theorem roleLaw_trivial (γ : GNames) (rc : RCtx GF) (i : SID) (h : rc.hk = RaftHooks.trivial) :
    ⊢ roleLaw γ rc i := by
  unfold roleLaw
  rw [h]
  simp only [RaftHooks.trivial]
  isplitl
  · iintro !> %st0 %st %s %_ %_ ⟨-, -, -, Htn⟩
    imodintro
    isplitr; · itrivial
    isplitl [Htn]
    · unfold tnIn tnOut
      icases Htn with ⟨(%h | -), -⟩
      · isplitr; · ileft; ipureintro; exact h
        itrivial
      · isplitr; · iright; itrivial
        itrivial
    iexists 0
    isplitr; · itrivial
    unfold obsDueOk
    isplitr
    · iintro %h0; exact absurd h0 (by decide)
    ipureintro; intro _ h0; exact absurd h0 (by decide)
  isplitl
  · iintro !> %st %k %s %_ - Hv
    imodintro
    isplitr; · itrivial
    iframe Hv
    unfold ledIf
    iright; itrivial
  · iapply pvOpen_true γ rc i (fun _ => by rw [h]; rfl) (fun _ _ _ _ => by rw [h]; rfl)

/-- (#68 H2 R6) **What the observers of a role change get besides `obsArg`**: for the observation of a new
role `st` (`setState(st)` from the role `st0 ≠ st`, after the `state` cell's store), a quarter of the role at
`st` (`roleW`), lent for the call (so the role stays `st` meanwhile, and `Raft.State()` returns it exactly); for
an observation that is no `RaftState`, nothing. -/
def obsRole (rc : RCtx GF) (i : SID) (st0 : w32) (b : Bool) (d : GoInterface) (T : Nat) : IProp GF :=
  iprop(⌜∀ v, d ≠ interface.mkOk RaftState.ty v⌝ ∨
    ∃ st : w32, ⌜d = interface.mkOk RaftState.ty #st ∧ st0 ≠ st⌝ ∗ roleW rc st ∗
      ∃ k : Nat, rc.hk.elect.due i st k T ∗ obsDueOk rc b k)

/-- (#68 H2b, helper lc) **What `setState(st)`'s caller lends for the crash state's term view**: a follower or
candidate nothing; a leader its view of its state `s` (no term step pending, `X.s = s`), so the crash state's role
quarter goes to `Leader` with `s.term`'s facts (`tvOwn`). -/
def ldrArg (rc : RCtx GF) (s : SState) (st0 st : w32) : IProp GF :=
  iprop(⌜st = stFollower ∨ st = stCandidate⌝ ∨ (⌜st = stLeader ∧ st0 = stCandidate⌝ ∗ srvV rc s))

/-- (#68 H2b, helper af) What `setState`'s caller lends for the crash state's term view, lent on to the role law's
second part (`srvVIf`) and taken back. -/
theorem ldrArg_srvVIf (rc : RCtx GF) (s : SState) (st0 st : w32) :
    ldrArg (GF := GF) rc s st0 st ⊢ srvVIf rc s st ∗ (srvVIf rc s st -∗ ldrArg rc s st0 st) := by
  unfold ldrArg srvVIf
  iintro (%h | ⟨%h, Hv⟩)
  · isplitr
    · ileft; ipureintro; rcases h with h | h <;> rw [h] <;> first | (unfold stFollower stLeader; decide) | (unfold stCandidate stLeader; decide)
    · iintro -; ileft; ipureintro; exact h
  · isplitl [Hv]
    · iright; iexact Hv
    · iintro (%h' | Hv)
      · exact absurd h.1 h'
      · iright; iframe Hv; ipureintro; exact h

/-- The spec of an observer's filter `fl` for server `i` at `r`: called with a fresh
`Observation{r, d}` and `obsArg γ i s d` (and the term cell, so it may call `r.CurrentTerm()`),
(#68 H2 R6) and, for a role change from `st0`, the new role's quarter (`obsRole`), it returns them (for the
same `s`, `st0`). -/
def filterOk (γ : GNames) (rc : RCtx GF) (i : SID) (r : Loc) (fl : GoFunc) : IProp GF :=
  iprop(□ ∀ (ob : Loc) (s : SState) (st0 : w32) (d : GoInterface) (Φ : val → IProp GF),
    termCell r γ rc i -∗ obsArg γ rc.hk i s d -∗ obsRole rc i st0 false d s.term -∗ ob ↦ Observation.mk r d -∗
    ▷ (∀ b : Bool, obsArg γ rc.hk i s d -∗ obsRole rc i st0 true d s.term -∗ ob ↦ Observation.mk r d -∗ Φ #b) -∗
    WP (App (Val #fl) (Val #ob)) {{ Φ }})

instance filterOk_persistent γ rc i r fl : Persistent (filterOk (GF := GF) γ rc i r fl) := by
  unfold filterOk; infer_instance

/-- A registered observer: no channel, not blocking, a filter meeting `filterOk`. -/
def obsOk (γ : GNames) (rc : RCtx GF) (i : SID) (r : Loc) (o : Loc) : IProp GF :=
  iprop(∃ (fl : GoFunc) (id : w64),
    o.[Observer, go!"channel"] ↦□ chan.nil ∗ o.[Observer, go!"blocking"] ↦□ false ∗
    o.[Observer, go!"filter"] ↦□ fl ∗ o.[Observer, go!"id"] ↦□ id ∗ filterOk γ rc i r fl ∗ ⌜fl ≠ func.nil⌝)

instance obsOk_persistent γ rc i r o : Persistent (obsOk (GF := GF) γ rc i r o) := by
  unfold obsOk; infer_instance

/-- (#68 H2b, helper lc) The registration counter's value at the observers map `mv`: `1` once it is not empty. -/
def regN (mv : GMap w64 Loc) : Nat := if mv.size = 0 then 0 else 1

theorem regN_le (mv : GMap w64 Loc) : regN mv ≤ 1 := by
  unfold regN; split <;> omega

theorem regN_insert (mv : GMap w64 Loc) (k : w64) (o : Loc) : regN (<[k := o]> mv) = 1 := by
  unfold regN
  have := GMap.map_size_nonzero_lookup (<[k := o]> mv) k o (by simp)
  rw [if_neg (by omega)]

theorem regN_pos (mv : GMap w64 Loc) (h : 1 ≤ regN mv) : 0 < mv.size := by
  unfold regN at h; split at h <;> omega

/-- `observersLock`'s resource: the observers map, each registered observer `obsOk`; (#68 H2b, helper lc) the
registration counter's authority at `regN mv` (a fraction `q` of it). -/
def observersP (γ : GNames) (rc : RCtx GF) (i : SID) (r : Loc) (q : Qp) : IProp GF :=
  iprop(∃ (m : GoMap) (mv : GMap w64 Loc),
    r.[Raft, go!"observers"] ↦{DFrac.own q} m ∗ m ↦${DFrac.own q} mv ∗
    ([∗map] _k ↦ o ∈ mv, obsOk γ rc i r o) ∗ monoNatAuthOwn rc.dur.reg q (regN mv))

/-! ## `isRaft` -/

/-- `isRaft`'s immutable fields. -/
def raftImm (r : Loc) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(r.[Raft, go!"protocolVersion"] ↦□ (W64 3) ∗
    r.[Raft, go!"localID"] ↦□ (i : ServerID) ∗ r.[Raft, go!"localAddr"] ↦□ (i : ServerAddress) ∗
    r.[Raft, go!"preVoteDisabled"] ↦□ rc.pvd ∗ (∃ nlt : Bool, r.[Raft, go!"noLegacyTelemetry"] ↦□ nlt) ∗
    (∃ rcl : Bool, r.[Raft, go!"RestoreCommittedLogs"] ↦□ rcl))

instance raftImm_persistent r rc i : Persistent (raftImm (GF := GF) r rc i) := by
  unfold raftImm; infer_instance

/-! ### The stores' window families (hraft_robust, R3 Q2) -/

/-- (hraft_robust) The log store write `op` that the pending step `p` at state `s` makes (its `StoreLogs`
or `DeleteRange`; `False` for a step that is not a log write). A follower's append stores from
`prev + j + 1`, the first entry past the matched prefix (hraft_robust lo: was any `prev + k + 1`, `k ≤ j`,
re-storing entries the log has, which could store below `lo`; fix 4 raises `lastLog` to the snapshot's
index, so `appendEntries` never does). -/
def pendLogOk (s : SState) : Pend → LogOp → Prop
  | .app es, op => op = .store (s.log.length + 1) es
  | .cfg e _ _, op => op = .store (s.log.length + 1) [e]
  | .fstore prev _ ents _ j _ _, op => op = .store (prev + j + 1) (ents.drop j)
  | .trunc prev _ _ _ j _, op => op = .del true (prev + 1 + j) s.log.length
  | .discard _, op => ∃ mn mx, op = .del true mn mx
  | _, _ => False

/-- (hraft_robust) The stable store write `op` that the pending step `p` at state `s` makes. -/
def pendStOk (s : SState) : Pend → StableOp → Prop
  | .vote _ _ _, op => op = .setU (go!"LastVoteTerm" : List w8) (W64 s.term)
  | .term (.set t), op => op = .setU (go!"CurrentTerm" : List w8) (W64 t)
  | .term .elect, op => op = .setU (go!"CurrentTerm" : List w8) (W64 (s.term + 1))
  | _, _ => False

/-- (hraft_robust dsc, r6x R6) **A discard's range covers the store** (`logWin`'s main writes): with an exact
`FirstIndex` (`rc.fx = true`), the deleted range `mn..mx` reaches the log's end (`|s.log| ≤ mx`) and starts at
most at `max lo 1` (`loLb rc mn`, or `mn ≤ 1`), so that, every stored key being in `max lo 1..|s.log|`
(`logOk`'s clauses), a crash keeping the delete finds the store empty (`dead_discard_empty`). The install's discard
deletes `1..mx` with `|s.log| ≤ mx`; fix 2's (`NewRaft`) `FirstIndex..LastIndex` of a non-empty store. With
`rc.fx = false` (no crash) nothing. (#68 H2b, helper hc: N1) A discard is of a snapshot, so the hook `noSnap` is
off (`rc.hk.noSnap = false`: the install's restore, `InstallBase`; fix 2's latest snapshot, `bootV_noSnap`): a client
with `noSnap` refutes the window. Other writes: nothing. -/
def discLo (rc : RCtx GF) (s : SState) : Pend → LogOp → IProp GF
  | .discard _, .del _ mn mx => iprop(⌜rc.hk.noSnap = false⌝ ∗
      (⌜rc.fx = false⌝ ∨ ⌜s.log.length ≤ mx⌝ ∗ (⌜mn ≤ 1⌝ ∨ loLb rc mn)))
  | _, _ => iprop(True)

instance discLo_persistent (rc : RCtx GF) s p op : Persistent (discLo (GF := GF) rc s p op) := by
  unfold discLo; rcases p with _ | _ | _ | _ | _ | _ | _ <;> rcases op with _ | _ <;> infer_instance

/-- (hraft_robust) **Raft's window family for its log store** (`isLogStore`'s `Wl`): a write of the main
goroutine lends `winRes` of the step it fires; the snapshot goroutine's compaction (`DeleteRange` up to the
frontier) lends only the frontier's bound, and (hraft_robust dsc) with an exact `FirstIndex` its start's bound
(`loLb`, or `≤ 1`: so that a surviving compaction deletes a prefix of the stored keys, `dead_compact`). (Pre-model writes, `BootstrapCluster` on a fresh disk: stage
R5/the kit.) -/
def logWin (γ : GNames) (rc : RCtx GF) (i : SID) (op : LogOp) : IProp GF :=
  iprop((∃ (s : SState) (p : Pend), ⌜pendLogOk s p op⌝ ∗ discLo rc s p op ∗ winRes γ rc i s p) ∨
    (∃ mn mx : Nat, ⌜op = .del false mn mx⌝ ∗ ⌜rc.hk.noSnap = false⌝ ∗ compLb rc mx ∗ latLb rc mx ∗ durLb γ i mx ∗
      (⌜rc.fx = false⌝ ∨ ⌜mn ≤ 1⌝ ∨ loLb rc mn)))

/-- (hraft_robust) **Raft's window family for its stable store** (`isStableStore`'s `Ws`): the vote's second
write and the term writes lend `winRes`; the vote's first write (`LastVoteCand`) lends a quarter of the main
goroutine's view at a state that has not voted in its term (hraft_robust lo, r6x R7: so a crash keeping the new
candidate keeps `voteMatches`, `dead_voteCand`), (#68 H2b, helper fy) the window's half of the pending-write record,
set to the vote's (`pwW`, as `winRes`'s), (#68 H2b) with the candidate's election in that term, not
behind the log, and the client's vote token (`pendAnn`), and (#68 H2 R6) a quarter of the role. The windows carry
the client's tokens (`pendAnn`). (#68 H2b, helper sl) The rewrite of a value already stored (the third disjunct) is
`NewRaft`'s of `CurrentTerm` only (`setCurrentTerm(currentTerm)`): the tracer reports it as the checker's unchanged term. -/
def stWin (γ : GNames) (rc : RCtx GF) (i : SID) (op : StableOp) : IProp GF :=
  iprop((∃ (s : SState) (p : Pend), ⌜pendStOk s p op⌝ ∗ winRes γ rc i s p) ∨
    (∃ (vb : List w8) (s : SState), ⌜op = .set (go!"LastVoteCand" : List w8) vb ∧ s.vterm < s.term⌝ ∗
      srvVq rc s ∗ (∃ li lt : Nat, candIs γ vb s.term li lt ∗ ⌜upToDate li lt s.log⌝ ∗
        pendAnn rc.hk i s (.vote vb li lt) ∗ pwW rc.hk i rc.dur.pw (some (.vote vb li lt))) ∗ ∃ st : w32, roleW rc st) ∨
    (∃ (kb : List w8) (v : w64) (D : StableAbs) (g : w64),
      ⌜op = .setU kb v ∧ (D.ints.lookup kb).getD (W64 0) = v ∧ kb = (go!"CurrentTerm" : List w8)⌝ ∗ stVq rc D g ∗
      ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend)))

/-- (#68 H2b, helper ev) **What a write's window carries back** from its store (`isStableStoreH`'s `Wb`): for
an election's term write (`.term .elect`), the client's term and vote tokens of the election, at the window's
state's last entry (the store wrapper's report minted them: `hk.net.term`, `hk.net.vote`); `electSelf` passes them
to its own vote (`pendAnn`) and to its vote requests (`isTransport`'s `RequestVote`). Nothing for the other steps. -/
def winPost (hk : RaftHooks GF) (i : SID) (s : SState) : Pend → IProp GF
  | .term .elect => iprop(hk.net.term i (s.term + 1) ∗ hk.net.vote i (s.term + 1) s.log.length (lastTerm s.log) ∗
      hk.elect.ran i (s.term + 1) ∗ hk.elect.tnSt i false ∗ hk.elect.pvSt i none)
  | _ => iprop(True)

/-- (helper ev) Under the trivial hooks (the kits) a window carries nothing back. -/
theorem winPost_triv (i : SID) (s : SState) (p : Pend) : ⊢ winPost (GF := GF) RaftHooks.trivial i s p := by
  rcases p with _ | _ | _ | _ | _ | _ | (_ | _) <;> simp only [winPost, RaftHooks.trivial, NetHooks.trivial] <;>
    first | (iintro; itrivial) | (iintro; isplitr <;> itrivial) |
      (iintro; isplitr <;> first | itrivial | (isplitr <;> first | itrivial |
        (isplitr <;> first | itrivial | (isplitr <;> itrivial))))

/-- (#68 H2b, helper ev) **Raft's window family for its stable store, as given back** (`isStableStoreH`'s `Wb`):
`stWin`, its first disjunct with the step's `winPost`. -/
def stWinB (γ : GNames) (rc : RCtx GF) (i : SID) (op : StableOp) : IProp GF :=
  iprop((∃ (s : SState) (p : Pend), ⌜pendStOk s p op⌝ ∗ winResB γ rc i s p ∗ winPost rc.hk i s p) ∨
    (∃ (vb : List w8) (s : SState), ⌜op = .set (go!"LastVoteCand" : List w8) vb ∧ s.vterm < s.term⌝ ∗
      srvVq rc s ∗ (∃ li lt : Nat, candIs γ vb s.term li lt ∗ ⌜upToDate li lt s.log⌝ ∗
        pendAnn rc.hk i s (.vote vb li lt) ∗ pwW rc.hk i rc.dur.pw (some (.vote vb li lt))) ∗ ∃ st : w32, roleW rc st) ∨
    (∃ (kb : List w8) (v : w64) (D : StableAbs) (g : w64),
      ⌜op = .setU kb v ∧ (D.ints.lookup kb).getD (W64 0) = v ∧ kb = (go!"CurrentTerm" : List w8)⌝ ∗ stVq rc D g ∗
      ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend)))

/-- (helper ev) The window given back, without what it carries back; (helper ht: P5-G7) of a write that is no
election's (whose given-back window has no `winElect`). -/
theorem stWinB_stWin (γ : GNames) (rc : RCtx GF) (i : SID) (op : StableOp)
    (hop : ∀ s, ¬ pendStOk s (.term .elect) op) :
    stWinB (GF := GF) γ rc i op ⊢ stWin γ rc i op := by
  unfold stWinB stWin
  iintro (⟨%s, %p, %h, HW, -⟩ | H | H)
  · ileft; iexists s, p
    have hp : p ≠ .term .elect := by rintro rfl; exact hop s h
    ihave We := winElect_other γ rc i s p hp
    unfold winResB winRes
    icases HW with ⟨H1, H2, H3, H4, H5, H6, H7, H9⟩
    iframe
    isplitr
    · ipureintro; exact h
    iexact We
  · iright; ileft; iexact H
  · iright; iright; iexact H

/-- (helper ev) A window carrying nothing back (`winPost` holds of every step: the kits' hooks). -/
theorem stWin_stWinB (γ : GNames) (rc : RCtx GF) (i : SID) (op : StableOp)
    (hP : ∀ s p, ⊢ winPost (GF := GF) rc.hk i s p) :
    stWin (GF := GF) γ rc i op ⊢ stWinB γ rc i op := by
  unfold stWinB stWin
  iintro (⟨%s, %p, %h, HW⟩ | H | H)
  · ileft; iexists s, p
    ihave HW := winRes_winResB γ rc i s p $$ HW
    iframe HW
    isplitr
    · ipureintro; exact h
    iapply hP
  · iright; ileft; iexact H
  · iright; iright; iexact H

/-- (helper ev) **A stable store, for raft with the trivial hooks** (the kits) at raft's windows: it gives back the
window it was lent, which carries nothing back. -/
theorem isStableStore_trivW
    (x : GoInterfaceOk) (own : StableAbs → IProp GF) (γ : GNames) (rc : RCtx GF) (i : SID)
    (hk : rc.hk = RaftHooks.trivial) :
    isStableStore x own (stWin γ rc i) ⊢ isStableStoreH x own (stWin γ rc i) (stWinB γ rc i)
      (fun op => (RaftHooks.trivial (GF := GF)).img.ar i op.w) (fun op => (RaftHooks.trivial (GF := GF)).img.cl i op.w) :=
  isStableStore_triv x own _ _ (fun op => stWin_stWinB γ rc i op (fun s p => by rw [hk]; exact winPost_triv i s p)) i

/-- (hraft_robust, sw) **The snapshot goroutine's close obligation** (`takeSnapshot`'s sink) for the snapshot
`m`: its index `x` durable at `i`, at most `lastApplied` and the compaction frontier (persistent facts, so the
FSM's `Persist` can be given it from `snapP`). At a crash in the Close's window, `applLb x` bounds the main
goroutine's `lastApplied` half that a pending install or discard keeps in `latestDur` (`dead_snapfire`), and
`compLb x` tells it from an install's (`snapInstW`, at a frontier `c < x`). -/
def snapOwnW (γ : GNames) (rc : RCtx GF) (i : SID) (m : SnapshotMeta) : IProp GF :=
  iprop(durLb γ i (uint.nat m.Index') ∗ applLb rc (uint.nat m.Index') ∗ compLb rc (uint.nat m.Index'))

/-- (hraft_robust, sw) **An install's close obligation** (`installSnapshot`'s sink, the main goroutine) for the
snapshot `m` at `(x, st)`: what the install's commit (`install_commit`) and a crash in its window
(`dead_snapfire`) need of the main goroutine, lent until the commit: a quarter of its view `s` (no term step,
no discard pending; the install keeps the other quarter, so the commit and the crash find the same `s`), its
half of `lastApplied`'s authority at `a < x`, a quarter of the compaction frontier's at `c ≤ a` (the install
keeps the other), its halves of the pending-install record (none) and of the pending-write record (none: no
log or stable write of the main goroutine is in its window meanwhile), the install's `snapFollow`, and the
discard `dp` decided before (`install_prep`: none when the log has the snapshot's entry, durable). -/
def snapInstW (γ : GNames) (rc : RCtx GF) (i : SID) (m : SnapshotMeta) : IProp GF :=
  iprop(∃ (s : SState) (a c : Nat) (dp : Option DiscPend),
    srvVPq rc s none none ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗
    monoNatAuthOwn rc.dur.comp (1 : Qp).half.half c ∗
    ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
    ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
    snapFollow γ i (uint.nat m.Index') (uint.nat m.Term') ∗ dpRes γ i s dp ∗
    ⌜a < uint.nat m.Index' ∧ c ≤ a ∧
      ((dp = none ∧ prevMatch s.log (uint.nat m.Index') (uint.nat m.Term') ∧ uint.nat m.Index' ≤ s.dur.1) ∨
        (∃ ℓ, dp = some ⟨uint.nat m.Index', uint.nat m.Term', ℓ⟩ ∧ ℓ ≠ i ∧
          ¬ prevMatch s.log (uint.nat m.Index') (uint.nat m.Term')))⌝)

/-- (hraft_robust; sw: the window carries the crash's link) **Raft's close obligation for its snapshot store**
(`isSnapStore`'s `Qc`, which a durable store gives back at a crash in the Close's window, its new file
surviving): given the bytes' bound (the store has it from its Go slice), the closed snapshot's facts
(`latestOk`) and the closer's obligation: the snapshot goroutine's (`snapOwnW`, persistent) or an install's
(`snapInstW`, the main goroutine's resources). `dead_snapfire` (core/SnapFire.lean) turns it and the dead
crash state into the crash state at the new latest. -/
def snapWin (γ : GNames) (rc : RCtx GF) (i : SID) (m : SnapshotMeta) (b : List w8) : IProp GF :=
  iprop(⌜b.length < 2 ^ 63⌝ -∗ latestOk γ rc (some (m, b)) ∗ (snapOwnW γ rc i m ∨ snapInstW γ rc i m))

/-- (hraft_robust, sw) `snapWin` shows the configuration's servers (`latestOk`'s `cfgVal`), for bytes of a Go
slice's length (the durable snapshot store encodes them: `snaps_isSnapStore`'s `hQc`). -/
theorem snapWin_servers (γ : GNames) (rc : RCtx GF) (i : SID) (m : SnapshotMeta) (b : List w8)
    (hb : b.length < 2 ^ 63) :
    snapWin γ rc i m b ⊢ (∃ svs : List Server, m.Configuration'.Servers' ↦*□ svs) ∗ snapWin γ rc i m b := by
  iintro Hw
  iunfold snapWin at Hw
  ihave ⟨Hl, Hr⟩ := Hw $$ %hb
  simp only [latestOk]
  icases Hl with ⟨HC, HP, ⟨%ss, #Hcv, Hsc⟩, %Hp⟩
  ihave #Hcv' := Hcv
  iunfold cfgVal at Hcv'
  icases Hcv' with ⟨#Hs, -⟩
  isplitr
  · iexists ss; iexact Hs
  · unfold snapWin
    iintro %_
    iframe Hr
    simp only [latestOk]
    iframe HC HP
    isplitl [Hsc]
    · iexists ss; iframe Hsc; iexact Hcv
    · ipureintro; exact Hp

/-- `isRaft`'s interface values and their contracts. (Stage 3: the log store over a partial map,
not a `MonotonicLogStore`; the snapshot store `isSnapStore` with `io.EOF`'s value; the transport and
the FSM with the FSMs' snapshot meaning `rc.snapP`.) -/
def raftIfaces (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(∃ (logsI stableI snapsI transI fsmI : GoInterfaceOk) (rpcCh : Loc) (eof : GoInterface),
    r.[Raft, go!"logs"] ↦□ (GoInterface.ok logsI) ∗
      isLogStoreH logsI rc.ownL (logWin γ rc i) (fun op => rc.hk.img.ar i op.w) (fun op => rc.hk.img.cl i op.w) ∗
    ⌜go.typeSetContains logsI.ty MonotonicLogStore.ty = false⌝ ∗
    r.[Raft, go!"stable"] ↦□ (GoInterface.ok stableI) ∗
      isStableStoreH stableI rc.ownS (stWin γ rc i) (stWinB γ rc i) (fun op => rc.hk.img.ar i op.w) (fun op => rc.hk.img.cl i op.w) ∗
    r.[Raft, go!"snapshots"] ↦□ (GoInterface.ok snapsI) ∗ isSnapStore snapsI rc.ownSS eof (snapWin γ rc i) ∗
    globalAddr io.EOF ↦□ eof ∗
    r.[Raft, go!"trans"] ↦□ (GoInterface.ok transI) ∗ isTransport transI γ rc.hk rc.snapP i rpcCh rc.pvd (cidxProvLe γ rc i) ∗
    ⌜go.typeSetContains transI.ty WithPreVote.ty = true⌝ ∗
    r.[Raft, go!"rpcCh"] ↦□ rpcCh ∗
    r.[Raft, go!"fsm"] ↦□ (GoInterface.ok fsmI) ∗ isFSM fsmI γ rc.hk i rc.fsmOwn rc.respP rc.snapP (cidxLb rc) ∗
    ⌜fsmNotBatching fsmI⌝ ∗
    -- (hraft_robust lo) with `rc.fx`, the log store's exact `FirstIndex`
    (⌜rc.fx = false⌝ ∨ ⌜rc.fx = true⌝ ∗ isLogStoreFirst logsI rc.ownL) ∗
    -- (#68 H2b, helper rb) the snapshot store's no-snapshot clause, at the hook `noSnap`
    snapNone rc.ownSS rc.hk.noSnap)

set_option synthInstance.maxSize 10000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance raftIfaces_persistent r γ rc i : Persistent (raftIfaces (GF := GF) r γ rc i) := by
  unfold raftIfaces; infer_instance

def latestCfgN : Namespace := raftN.@"latestConfiguration"

/-- (stage 3, D33) The `latestConfiguration` cell's invariant body: the `atomic.Pointer[Configuration]`
is `nil` (API-S4-2: a non-member's, until its first configuration entry; `getLatestConfiguration` returns
`Configuration{}`) or points to a read-only copy of a configuration with no servers or a valid one (`cfgOpt`;
stage 4; stage 3: a bootstrap configuration, `cfgIs`). -/
def latestCfgCell (r : Loc) (γ : GNames) : IProp GF :=
  iprop(∃ p : Loc,
    sync.atomic.ownPointer (T' := Configuration) (r.[Raft, go!"latestConfiguration"]) (DFrac.own 1) p ∗
    (⌜p = null⌝ ∨ ∃ cfg : Configuration, p ↦□ cfg ∗ cfgOpt γ cfg))

/-- `isRaft`'s configuration (`conf`, never stored again: `config()` returns `c` with
`cfgOk c i`) and (stage 3, review T1-6; D33: an `atomic.Pointer`) the latest cluster configuration: an
invariant cell (stored by `NewRaft` and, by `setLatestConfiguration`, the main goroutine whenever its
latest configuration changes; read with `Load`), always pointing to a configuration with no servers or a
valid one (`latestCfgCell`). -/
def raftConf (r : Loc) (γ : GNames) (i : SID) : IProp GF :=
  iprop(∃ c : Config,
    sync.atomic.ownValue (r.[Raft, go!"conf"]) DFrac.discard (interface.mkOk Config.ty #c) ∗
    ⌜cfgOk c i⌝ ∗
    inv latestCfgN (latestCfgCell r γ))

instance raftConf_persistent r γ i : Persistent (raftConf (GF := GF) r γ i) := by
  unfold raftConf; infer_instance

/-- `isRaft`'s cells. -/
def raftCells (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(termCell r γ rc i ∗ cidxCell r γ rc i ∗ srvDurInv γ rc i ∗ stateCell r rc i ∗
    appliedCell r rc ∗ cftCell r rc.names.cft ∗ ltipCell r ∗
    dghostVar rc.names.llb DFrac.discard (none : Option (w64 × w64 × w64 × w64)))

instance raftCells_persistent r γ rc i : Persistent (raftCells (GF := GF) r γ rc i) := by
  unfold raftCells; infer_instance

/-- (hraft_robust rcl) `raftCells` without its last conjunct, the end of `NewRaft`'s `lastLock` pin
(`llb` discarded): what `isRaftCore` holds of the cells. -/
def raftCellsCore (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(termCell r γ rc i ∗ cidxCell r γ rc i ∗ srvDurInv γ rc i ∗ stateCell r rc i ∗
    appliedCell r rc ∗ cftCell r rc.names.cft ∗ ltipCell r)

instance raftCellsCore_persistent r γ rc i : Persistent (raftCellsCore (GF := GF) r γ rc i) := by
  unfold raftCellsCore; infer_instance

/-- `isRaft`'s locks and routines group. -/
def raftLocks (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop((∃ γm, sync.isMutex γm (r.[Raft, go!"raftState"].[raftState, go!"lastLock"]) (lastLockInv r γ rc i)) ∗
    rwLock leaderLockN (r.[Raft, go!"leaderLock"]) (leaderLockP r) ∗
    rwLock lastContactLockN (r.[Raft, go!"lastContactLock"]) (lastContactP r) ∗
    rwLock observersLockN (r.[Raft, go!"observersLock"]) (observersP γ rc i r) ∗
    rgOk r)

instance raftLocks_persistent r γ rc i : Persistent (raftLocks (GF := GF) r γ rc i) := by
  unfold raftLocks; infer_instance

/-- The channel field `fld` of `r` holds a dead channel (never sent on, never closed). -/
def deadField (V : Type) [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] (r : Loc)
    (fld : GoString) : IProp GF :=
  iprop(∃ ch : Loc, r.[Raft, fld] ↦□ ch ∗ deadChan V ch)

instance deadField_persistent V [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] r fld :
    Persistent (deadField (GF := GF) V r fld) := by
  unfold deadField; infer_instance

/-- `isRaft`'s channels: `applyCh` (a bag of client futures, `applyP`), `fsmMutateCh` (the FSM
batch channel, `fsmP`), `leaderCh` (its location; the main goroutine owns it), (stage 2)
`verifyCh` (a bag of verify futures, `verifyP`) and `leadershipTransferCh` (a bag of transfer
futures, `ltfP`), (stage 3) `fsmSnapshotCh` (snapshot requests, `snapReqP`), `userSnapshotCh` (user
snapshot requests, `userSnapP`) and `configurationsCh` (configurations requests, `cfgReqP`), (stage 4)
`configurationChangeCh` (a bag of configuration change futures, `ccfP`), and the channels that are
never used in scope (`shutdownCh` is never closed). -/
def raftChans (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop((∃ applyCh : Loc, r.[Raft, go!"applyCh"] ↦□ applyCh ∗
      ∃ γa : ChanNames, isChanBag (V := Loc) γa applyCh (applyP γ rc i)) ∗
    (∃ vch : Loc, r.[Raft, go!"verifyCh"] ↦□ vch ∗
      ∃ γv : ChanNames, isChanBag (V := Loc) γv vch (verifyP γ rc i vch)) ∗
    (∃ lch : Loc, r.[Raft, go!"leadershipTransferCh"] ↦□ lch ∗
      ∃ γt : ChanNames, isChanBag (V := Loc) γt lch (ltfP γ i)) ∗
    (∃ fsmCh : Loc, r.[Raft, go!"fsmMutateCh"] ↦□ fsmCh ∗
      isSpsc (V := GoInterface) rc.names.fsmCh fsmCh (fsmP γ rc i) (fun _ => iprop(False))) ∗
    (∃ leaderCh : Loc, r.[Raft, go!"leaderCh"] ↦□ leaderCh) ∗
    (∃ sch : Loc, r.[Raft, go!"fsmSnapshotCh"] ↦□ sch ∗
      ∃ γs : ChanNames, isChanBag (V := Loc) γs sch (snapReqP γ rc)) ∗
    (∃ uch : Loc, r.[Raft, go!"userSnapshotCh"] ↦□ uch ∗
      ∃ γu : ChanNames, isChanBag (V := Loc) γu uch userSnapP) ∗
    (∃ cch : Loc, r.[Raft, go!"configurationsCh"] ↦□ cch ∗
      ∃ γq : ChanNames, isChanBag (V := Loc) γq cch (cfgReqP γ rc i)) ∗
    (∃ cch : Loc, r.[Raft, go!"configurationChangeCh"] ↦□ cch ∗
      ∃ γq : ChanNames, isChanBag (V := Loc) γq cch (ccfP γ)) ∗
    deadField Unit r go!"shutdownCh" ∗
    deadField Loc r go!"userRestoreCh" ∗
    deadField Loc r go!"bootstrapCh" ∗
    deadField Unit r go!"leaderNotifyCh" ∗
    deadField Unit r go!"followerNotifyCh")

instance raftChans_persistent r γ rc i : Persistent (raftChans (GF := GF) r γ rc i) := by
  unfold raftChans; infer_instance

/-- The body of `isRaft` (see `isRaft`). -/
def isRaftDef (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(Inv γ ∗ isSrv γ i ∗ raftImm r rc i ∗ raftIfaces r γ rc i ∗ raftConf r γ i ∗
    raftCells r γ rc i ∗ raftLocks r γ rc i ∗ raftChans r γ rc i ∗ ⌜γ.cv = cfgDec γ.srvs ∧ respLaw γ rc i⌝ ∗ roleLaw γ rc i)

/-- **What every goroutine of server `i` knows about `r`** (persistent): the protocol (stage 4: whose
decoding of a configuration's voters is `DecodeConfiguration`'s, `cfgDec`), the
immutable fields, the contracts of the interface values (with the client handles of `rc`), the
`Config` (`cfgOk`), the cells, locks and channels. Sealed: use the laws of `core/Laws.lean`. -/
@[irreducible] def isRaft (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  isRaftDef r γ rc i
theorem isRaft_unseal : @isRaft = @isRaftDef := by funext; with_unfolding_all rfl

instance isRaft_persistent r γ rc i : Persistent (isRaft (GF := GF) r γ rc i) := by
  rw [isRaft_unseal]; unfold isRaftDef; infer_instance

/-- The body of `isRaftCore` (see `isRaftCore`). -/
def isRaftCoreDef (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(Inv γ ∗ isSrv γ i ∗ raftImm r rc i ∗ raftIfaces r γ rc i ∗ raftConf r γ i ∗
    raftCellsCore r γ rc i ∗ raftLocks r γ rc i ∗ raftChans r γ rc i ∗ ⌜γ.cv = cfgDec γ.srvs ∧ respLaw γ rc i⌝ ∗ roleLaw γ rc i)

/-- (hraft_robust rcl) **`isRaft` but for the end of `NewRaft`'s `lastLock` pin**: `isRaft` is
`isRaftCore` and `dghostVar rc.names.llb DFrac.discard none` (`isRaft_iff_core`). For what runs while
`NewRaft` still pins `lastLock`'s fields: `restoreFromCommittedLogs`' `processLogs` (and its `config`), which
`RestoreCommittedLogs` runs before the configuration scan reads the pinned snapshot index. Sealed: use
the laws of `core/Laws.lean`. -/
@[irreducible] def isRaftCore (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  isRaftCoreDef r γ rc i
theorem isRaftCore_unseal : @isRaftCore = @isRaftCoreDef := by funext; with_unfolding_all rfl

instance isRaftCore_persistent r γ rc i : Persistent (isRaftCore (GF := GF) r γ rc i) := by
  rw [isRaftCore_unseal]; unfold isRaftCoreDef; infer_instance

/-! ## The commitment -/

/-- **The commitment's lock invariant** (`cm.Mutex`), for the leader `i` of term `T`: (stage 4) the
commitment's half of the configuration it counts (`ccfgOwn γ i T p`, the main goroutine holds the
other: `commitment.setConfiguration` joins them, `gprot.installCfg_upd`), a configuration entry at
`p` of `llog T`, whose voters are the match indexes' keys (stage 3: the fixed voters); each match
index is `0`, acknowledged in `T`, or (stage 3) the commit index of a valid install of `T` the
replication goroutine of `T` counted (`sendLatestSnapshot`'s `commitment.match`: `lciOk γ T m`); the
commit index is `0`, or past the election part and covered by a recorded commit of `T`
(`gprot.commit_upd`, `gprot.commit_or_snap`, by a quorum of the configuration at `p`), (#68 R4) with that
quorum's justified match indexes (`ledCommit`; each match index's justification is `matchJ`); the start
index is past the leader's log at its election; the commit channel is a notification bag, (#68 H2b, helper
ci) each notification a lower bound `n0 + 1` of the commit index (`cmChan`: sent once the index passed the start
index); the commit index's monotone ghost `γcm` (its authority: `getCommitIndex` returns a value at least any
lower bound held). -/
def commitInv (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (cm : Loc) (γcm : GName) : IProp GF :=
  iprop(∃ (ch : Loc) (mi : GoMap) (mm : GMap SID w64) (ci si : w64) (n0 p : Nat) (e : Entry),
    cm.[commitment, go!"commitCh"] ↦ ch ∗ cmChan γcm n0 ch ∗
    cm.[commitment, go!"matchIndexes"] ↦ mi ∗ mi ↦$ mm ∗
    ccfgOwn γ i T p ∗ llogIdx γ T p e ∗
    ⌜e.kind = kConfig ∧ (∀ j, (mm.lookup j).isSome ↔ j ∈ γ.cv e.data) ∧
      (γ.cv e.data).length < 2 ^ 32⌝ ∗
    ([∗map] j ↦ m ∈ mm, ⌜m = W64 0⌝ ∨ matchJ γ rc i j T (uint.nat m)) ∗
    cm.[commitment, go!"commitIndex"] ↦ ci ∗ monoNatAuthOwn γcm 1 (uint.nat ci) ∗
    (⌜ci = W64 0⌝ ∨ (⌜n0 < uint.nat ci⌝ ∗ (∃ k p, ⌜uint.nat ci ≤ k⌝ ∗ commitIs γ T k p) ∗
      ledCommit γ rc i T (uint.nat ci))) ∗
    cm.[commitment, go!"startIndex"] ↦□ si ∗ len0Is γ T n0 ∗ ⌜uint.nat si = n0 + 1⌝ ∗
    leaderIs γ T i ∗ Inv γ)

/-- The commitment `cm` of the leader `i` of term `T` (persistent), at the name `γcm` of its commit index's
monotone ghost: its start index (read-only, never written after `newCommitment`;
`configurationChangeChIfStable` reads it without the lock), (review T1-2) `len0 + 1` (so a commit index
`≥ startIndex` is past the election-time log and covered by a recorded commit of `T`, `mainOwnAt`'s leader
arm), and its lock. -/
def isCommitmentG (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (cm : Loc) (γcm : GName) : IProp GF :=
  iprop((∃ (si : w64) (n0 : Nat), cm.[commitment, go!"startIndex"] ↦□ si ∗ len0Is γ T n0 ∗
      ⌜uint.nat si = n0 + 1⌝) ∗
    (∃ γm, sync.isMutex γm (cm.[commitment, go!"Mutex"]) (commitInv γ rc i T cm γcm)))

instance isCommitmentG_persistent γ rc i T cm γcm : Persistent (isCommitmentG (GF := GF) γ rc i T cm γcm) := by
  unfold isCommitmentG; infer_instance

/-- The commitment `cm` of the leader `i` of term `T` (persistent), at some name of its index's ghost. -/
def isCommitment (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (cm : Loc) : IProp GF :=
  iprop(∃ γcm : GName, isCommitmentG γ rc i T cm γcm)

instance isCommitment_persistent γ rc i T cm : Persistent (isCommitment (GF := GF) γ rc i T cm) := by
  unfold isCommitment; infer_instance

/-! ## Replication goroutines -/

/-- The `Server` value of voter `j` (`Voter`, address = id). -/
def voterSrv (j : SID) : Server := Server.mk (W64 0) j j

/-- (stage 2) The ghost names of a replication goroutine's stop channel: the channel's and its
"closed" flag; (review tier-2 5) the send token's. -/
structure StopNames where
  ch : ChanNames
  done : GName
  snd : GName

/-- (review tier-2 5) **The stop channel's send token** (exclusive): only the main goroutine sends on
it, once (`startStopReplication`'s `stopCh <- lastIdx` before `close(stopCh)`); a buffered value
holds the token, so the sender, holding it, finds the buffer empty (the send does not block). -/
def stopSendTok (γs : StopNames) : IProp GF := dghostVar γs.snd (.own 1) false

/-- (stage 2) The stop channel's invariant: a buffered `chan uint64` (capacity 1) holding at most one
value (stage 4: `startStopReplication` stops a removed server's goroutine with `stopCh <- lastIdx`
then `close(stopCh)`; the value is any `uint64`; stage 3: nothing was ever sent; review tier-2 5: a
buffered value holds the send token, `stopSendTok`), open with the closer's half of the flag at
`false`, or closed with the flag `true` forever. -/
def stopInv (γs : StopNames) : IProp GF :=
  iprop(∃ st : ChanState w64, ownChan γs.ch w64 st ∗
    (match st with
      | .Buffered [] => dghostVar γs.done (.own (1 : Qp).half) false
      | .Buffered [_] => dghostVar γs.done (.own (1 : Qp).half) false ∗ stopSendTok γs
      | .Closed [] => dghostVar γs.done .discard true
      | .Closed [_] => dghostVar γs.done .discard true ∗ stopSendTok γs
      | _ => iprop(False)))

/-- **The stop channel** of a replication goroutine (persistent; stage 2: a close-only broadcast
channel, as Perennial's `Idioms/Broadcast`, for `uint64` and capacity 1): closed (only) by the
main goroutine (`stopCloser`); any goroutine may receive on it any number of times, before and
after the close (`replicate`'s loop receives again after a pipeline stopped on the close). -/
def stopChan (γs : StopNames) (ch : Loc) : IProp GF :=
  iprop(isChan ch γs.ch w64 ∗ inv stopN (stopInv γs))

instance stopChan_persistent γs ch : Persistent (stopChan (GF := GF) γs ch) := by
  unfold stopChan; infer_instance

/-- (stage 2) The right to close the stop channel (the main goroutine's), (review tier-2 5) before
its one send: with the send token (`wp_stop_send` spends it, giving `stopCloseRight`). -/
def stopCloser (γs : StopNames) : IProp GF :=
  iprop(dghostVar γs.done (.own (1 : Qp).half) false ∗ stopSendTok γs)

/-- (review tier-2 5) The right to close the stop channel, without the send token (after the send, or
dropping it: `stopCloser_close`). -/
def stopCloseRight (γs : StopNames) : IProp GF := dghostVar γs.done (.own (1 : Qp).half) false

/-- (#68 H2b, helper rb: sd's finding 2) **What the leader of `T` keeps of its `nextIndex` `v` for `j`**
(persistent), with the hook `noSnap` `ns`: every own leader commit of `j` from before `T` is below `v`
(`gprot.lcBelow`). -/
def nextOk (γ : GNames) (ns : Bool) (j : SID) (T v : Nat) : IProp GF :=
  iprop(⌜ns = false⌝ ∨ lcBelow γ j T v)

instance nextOk_persistent γ ns j T v : Persistent (nextOk (GF := GF) γ ns j T v) := by
  unfold nextOk; infer_instance

theorem nextOk_mono [ReceiptBoundLe GF (2 ^ 62)] (γ : GNames) (ns : Bool) (j : SID) (T v v' : Nat) (h : v ≤ v') :
    nextOk (GF := GF) γ ns j T v ⊢ nextOk γ ns j T v' := by
  unfold nextOk
  iintro (%hn | #H)
  · ileft; ipureintro; exact hn
  · iright; iapply gprot.lcBelow_mono γ j T v v' h $$ H

/-- A request from `nextIndex = prev + 1` (`aePrev`). -/
theorem nextOk_aePrev (γ : GNames) (ns : Bool) (j : SID) (T prev : Nat) (ents : RLog) (lci : Nat) :
    nextOk (GF := GF) γ ns j T (prev + 1) ⊢ aePrev γ ns j T prev ents lci := by
  unfold nextOk aePrev
  iintro (%hn | #H)
  · ileft; ipureintro; exact Or.inl hn
  · iright; iexact H

/-- Back from a request's `aePrev` (not a heartbeat). -/
theorem aePrev_nextOk (γ : GNames) (ns : Bool) (j : SID) (T prev : Nat) (ents : RLog) (lci : Nat)
    (h : ¬ isHb prev ents lci) :
    aePrev (GF := GF) γ ns j T prev ents lci ⊢ nextOk γ ns j T (prev + 1) := by
  unfold nextOk aePrev
  iintro (%hn | #H)
  · ileft; ipureintro; rcases hn with hn | hn; · exact hn
    · exact absurd hn h
  · iright; iexact H

/-- The facts about a `*followerReplication` shared by the main goroutine and the replication
goroutine (persistent): for server `j ≠ i` (stage 4: any of the servers, a member of the leader's
latest configuration with any suffrage when started; stage 3: a voter), term `T`, commitment `cm`;
(stage 4) its `peer`, read-only: the `Server` with ID and address `j` and the suffrage it had when the
goroutine started (`startStopReplication` rewrites it, under `peerLock`, only when the address
changed, never in scope: every valid configuration has `Address = ID`, `srvsOk`); (stage 2) its
notify set
holds registered verify futures with `j`'s vote tokens (`notifyEntry`); `triggerDeferErrorCh`
carries the leadership transfer's `*deferError`s (answer anything, once); `nextIndex` (a plain
`uint64` accessed with `atomic.Load/StoreUint64`) is half in an invariant (any goroutine's atomic
load opens it: `pickServer`, the transfer goroutine) and half the writer's (`replOwn`: the
replication goroutine, lent to the pipeline decoder; a store needs both halves; the writer's plain
read `s.nextIndex-1` its own half). (#68 H2b, helper rb) Its value `v` keeps `nextOk` (every own leader commit
of `j` from before `T` below `v`, with the hook `noSnap`; was: no fact, REPL-3). -/
def replShared (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (j : SID) (s : Loc) :
    IProp GF :=
  iprop(∃ (cm stopCh trig notif sd tde : Loc) (γs : StopNames),
    s.[followerReplication, go!"currentTerm"] ↦□ (W64 T) ∗
    (∃ sf : ServerSuffrage, s.[followerReplication, go!"peer"] ↦□ Server.mk sf j j) ∗
    isSrv γ j ∗ ⌜j ≠ i⌝ ∗
    rwLock peerLockN (s.[followerReplication, go!"peerLock"]) (fun _ => iprop(True)) ∗
    s.[followerReplication, go!"commitment"] ↦□ cm ∗ isCommitment γ rc i T cm ∗
    s.[followerReplication, go!"stopCh"] ↦□ stopCh ∗ stopChan γs stopCh ∗
    s.[followerReplication, go!"triggerCh"] ↦□ trig ∗ notifyChan trig ∗
    s.[followerReplication, go!"notifyCh"] ↦□ notif ∗ notifyChan notif ∗
    s.[followerReplication, go!"stepDown"] ↦□ sd ∗ notifyChan sd ∗
    s.[followerReplication, go!"triggerDeferErrorCh"] ↦□ tde ∗
    (∃ γt : ChanNames, isChanBag (V := Loc) γt tde
      (fun d => deferResp d (fun _ => iprop(True)))) ∗
    inv nextIdxN iprop(∃ v : w64,
      s.[followerReplication, go!"nextIndex"] ↦{DFrac.own (1 : Qp).half} v ∗
      nextOk γ rc.hk.noSnap j T (uint.nat v)) ∗
    rwLock replContactLockN (s.[followerReplication, go!"lastContactLock"])
      (fun q => iprop(∃ t : time.Time, s.[followerReplication, go!"lastContact"] ↦{DFrac.own q} t)) ∗
    (∃ vch : Loc, r.[Raft, go!"verifyCh"] ↦□ vch ∗
      (∃ γm, sync.isMutex γm (s.[followerReplication, go!"notifyLock"])
        iprop(∃ (m : GoMap) (M : GMap Loc Unit), s.[followerReplication, go!"notify"] ↦ m ∗ m ↦$ M ∗
          [∗map] v ↦ _u ∈ M, notifyEntry γ rc i T vch j v))))

/-- The stop channel of `s` with its names (persistent; the closer is the main goroutine,
`stopCloser`; receivers need nothing more). -/
def replStopCh (s : Loc) (γs : StopNames) : IProp GF :=
  iprop(∃ stopCh : Loc, s.[followerReplication, go!"stopCh"] ↦□ stopCh ∗ stopChan γs stopCh)

/-- **The main goroutine's handle on a replication goroutine** for server `j`: the shared facts
and the right to close its stop channel. -/
def replMain (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (j : SID) (s : Loc) :
    IProp GF :=
  iprop(replShared r γ rc i T j s ∗
    ∃ γs : StopNames, replStopCh s γs ∗ stopCloser γs)

/-- **A replication goroutine's resources** (`replicate(s)`, leader `i` of term `T`): the shared
facts, `leaderIs γ T i` and `termLb γ i T`, (#68 H2b, helper af) the hook `led i T` (the client's observation of
`i` as the leader of `T`, for its `AppendEntries`), the right to receive on its stop channel, and its own
fields (`failures`, `allowPipeline`; stage 2: the writer's half of `nextIndex`, REPL-3). -/
def replOwn (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) (s : Loc) : IProp GF :=
  iprop(∃ j : SID, replShared r γ rc i T j s ∗ leaderIs γ T i ∗ termLb γ i T ∗ rc.hk.elect.led i T ∗
    (∃ γs : StopNames, replStopCh s γs) ∗
    (∃ v : w64, s.[followerReplication, go!"failures"] ↦ v) ∗
    (∃ b : Bool, s.[followerReplication, go!"allowPipeline"] ↦ b) ∗
    (∃ v : w64, s.[followerReplication, go!"nextIndex"] ↦{DFrac.own (1 : Qp).half} v))

/-! ## The main goroutine -/

-- (hraft_robust L0) `voteMatches` moved to the crash-state section.

/-- **The main goroutine's exclusive resources** (at every iteration of `run`, and passed to the
handlers): its protocol state `s` (and half of its durable-prefix view), (stage 3) its half of the
pending-install record (none), the compaction frontier's authority (at most `lastApplied`), the
stable store, its
halves of the `lastLog`, `state` and `lastApplied` ghost variables (the state `Leader` only with
`leaderIs` and, stage 2, its publications' bound `pubOwn`, at most what it handed to the FSM), its
half of the pending appends (none, stage 2), the verify futures' registry (stage 2, `verifyRegistry`; every registered
future has a non-zero quorum size), the FSM producer's state, the `configurations` field (stage 4; stage 3:
latest = committed = the bootstrap configuration at index 1):
* the latest at `li`, the last configuration entry of the protocol log (`0`: none, no servers);
* the committed at `ci`: the latest (`ci = li`), or its parent (the previous configuration entry) while
  the FSM position `a` is below `li` (`processConfigurationLogEntry` makes the previous latest the
  committed one; the commit index reaching `li` makes the latest committed); (review T1-1) `ci` is
  committed by a commit of a term `≤ s.term` whose leader log has the server's entry there
  (`gprot.cmtIdx`, from `gprot.cfgPrevCommitted` or `gprot.cmtIdx_dur`: so an `AppendEntries` of the
  current term truncates only above `ci`, `gprot.cmtIdx_llog`, and `ci ≥ 1` is an entry of the
  committed log, `gprot.cmtIdx_CIdx`);
* (review T1-1) the commit index is at most the FSM position `a` (`processLogs(idx)` follows every
  `setCommitIndex(idx)`; `installSnapshot` raises only `a`, to the snapshot's index);
* as leader of `s.term` (also): its half of the configuration its commitment counts, the latest
  (`ccfgOwn`; the commitment's lock holds the other), and what it knows of its commits: its commit
  index is within its election-time log `n0` or covered by a recorded commit of its term, and a
  latest configuration that is the committed one is within `n0` or covered by a recorded commit of its
  term (stage 4, FOLLOW-1; was: within `n0` or the commit index, not monotone in it) (what
  `configurationChangeChIfStable` checks before `appendConfigurationEntry`, `gprot.leaderAppendCfg_upd`);
`leaderCh` (owned alone: nobody receives). Not included:
the main goroutine's thread token (passed separately), the leader state (`leaderStateAny`, or `leaderOwn` inside `runLeader`). -/
def mainOwnAt (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) : IProp GF :=
  iprop(∃ (a : Nat) (sst : StableAbs) (cfg ccfg : Configuration) (cidx li : w64)
      (lch : Loc) (γl : ChanNames) (bs : List Bool) (c : Nat),
    srvV rc s ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
    (∃ g : w64, stVS rc sst g ∗ ⌜uint.nat g ≤ s.dur.1⌝) ∗ ⌜voteMatches sst s⌝ ∗
    ghostVar rc.names.lastLog (1 : Qp).half (s.log.length, lastTerm s.log) ∗
    ghostVar rc.dur.role (1 : Qp).half st ∗
    (⌜st ≠ stLeader⌝ ∨ leaderIs γ s.term i ∗ (∃ m : Nat, pubHalf γ i s.term m ∗ ⌜m ≤ a⌝) ∗
      ccfgOwn γ i s.term (lastCfgIdx s.log) ∗
      ∃ n0 : Nat, len0Is γ s.term n0 ∗
        (⌜s.cidx ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ s.term k p ∗ ⌜s.cidx ≤ k⌝ ∗ pubLe γ s.term s.cidx) ∗
        (⌜cidx ≠ li ∨ uint.nat li ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ s.term k p ∗ ⌜uint.nat li ≤ k⌝)) ∗
    mslot rc.hk i st ∗
    verifyRegistry γ rc i ∗
    monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜a ≤ s.dur.1 ∧ s.cidx ≤ a⌝ ∗ fsmProd γ rc a ∗
    ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
    monoNatAuthOwn rc.dur.comp (1 : Qp).half c ∗ ⌜c ≤ a⌝ ∗
    r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li ∗
    cfgAtIs γ s.log (uint.nat li) cfg ∗ cfgAtIs γ s.log (uint.nat cidx) ccfg ∗
    ⌜uint.nat li = lastCfgIdx s.log ∧
      (cidx = li ∨ (uint.nat cidx = lastCfgIdx (s.log.take (uint.nat li - 1)) ∧ a < uint.nat li))⌝ ∗
    cmtIdx γ s.term s.log (uint.nat cidx) ∗
    r.[Raft, go!"leaderCh"] ↦□ lch ∗ isChan lch γl Bool ∗ ownChan γl Bool (.Buffered bs) ∗
    ⌜sint.Z γl.chanCap = 1 ∧ bs.length ≤ 1⌝)

/-- (#68 H2b, helper hk: X1, design G) **`mainOwnAt` with the slot `P`** in place of the election tokens at some
values: `mainOwnAt = mainOwnAtG … (mslot rc.hk i st)` (`mainOwnAt_G`); (helper hr: O5) at the values `b`, `o`, `mainOwnAtV`; the
armed state (`timeoutNow`'s post, the flag set) is `mainOwnAtV … stCandidate true none`. -/
def mainOwnAtG (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (P : IProp GF) : IProp GF :=
  iprop(∃ (a : Nat) (sst : StableAbs) (cfg ccfg : Configuration) (cidx li : w64)
      (lch : Loc) (γl : ChanNames) (bs : List Bool) (c : Nat),
    srvV rc s ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
    (∃ g : w64, stVS rc sst g ∗ ⌜uint.nat g ≤ s.dur.1⌝) ∗ ⌜voteMatches sst s⌝ ∗
    ghostVar rc.names.lastLog (1 : Qp).half (s.log.length, lastTerm s.log) ∗
    ghostVar rc.dur.role (1 : Qp).half st ∗
    (⌜st ≠ stLeader⌝ ∨ leaderIs γ s.term i ∗ (∃ m : Nat, pubHalf γ i s.term m ∗ ⌜m ≤ a⌝) ∗
      ccfgOwn γ i s.term (lastCfgIdx s.log) ∗
      ∃ n0 : Nat, len0Is γ s.term n0 ∗
        (⌜s.cidx ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ s.term k p ∗ ⌜s.cidx ≤ k⌝ ∗ pubLe γ s.term s.cidx) ∗
        (⌜cidx ≠ li ∨ uint.nat li ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ s.term k p ∗ ⌜uint.nat li ≤ k⌝)) ∗
    P ∗
    verifyRegistry γ rc i ∗
    monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜a ≤ s.dur.1 ∧ s.cidx ≤ a⌝ ∗ fsmProd γ rc a ∗
    ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
    monoNatAuthOwn rc.dur.comp (1 : Qp).half c ∗ ⌜c ≤ a⌝ ∗
    r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li ∗
    cfgAtIs γ s.log (uint.nat li) cfg ∗ cfgAtIs γ s.log (uint.nat cidx) ccfg ∗
    ⌜uint.nat li = lastCfgIdx s.log ∧
      (cidx = li ∨ (uint.nat cidx = lastCfgIdx (s.log.take (uint.nat li - 1)) ∧ a < uint.nat li))⌝ ∗
    cmtIdx γ s.term s.log (uint.nat cidx) ∗
    r.[Raft, go!"leaderCh"] ↦□ lch ∗ isChan lch γl Bool ∗ ownChan γl Bool (.Buffered bs) ∗
    ⌜sint.Z γl.chanCap = 1 ∧ bs.length ≤ 1⌝)

/-- (#68 H2b, helper hr: O5) **`mainOwnAt` at the election tokens' values** `b` (the TimeoutNow token) and `o` (the
pre-election epoch): what the handlers return unchanged when they change neither the role nor the term, so that
`runCandidate` keeps its epoch (or the armed TimeoutNow token) across `processRPC`. -/
abbrev mainOwnAtV (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) : IProp GF :=
  mainOwnAtG r γ rc i s st (mslotV rc.hk i st b o)

/-- (helper hr) `mainOwnAtV` is `mainOwnAtG` at the values' slot. -/
theorem mainOwnAtV_eq (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) :
    mainOwnAtV r γ rc i s st b o ⊣⊢ mainOwnAtG r γ rc i s st (mslotV rc.hk i st b o) := .rfl

/-- (stage 4, hub L1) **`mainOwnAt` of a leader whose latest configuration is the committed one**
(`configurations.committedIndex = latestIndex`, what `configurationChangeChIfStable` checks): `mainOwnAt r γ rc
i s stLeader` with the committed index `cidx := li`. `configurationChangeChIfStable` returns it with the
channel, `appendConfigurationEntry` takes it (its new entry's parent is then the committed configuration). -/
def mainOwnAtSt (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) : IProp GF :=
  iprop(∃ (a : Nat) (sst : StableAbs) (cfg ccfg : Configuration) (li : w64)
      (lch : Loc) (γl : ChanNames) (bs : List Bool) (c : Nat),
    srvV rc s ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
    (∃ g : w64, stVS rc sst g ∗ ⌜uint.nat g ≤ s.dur.1⌝) ∗ ⌜voteMatches sst s⌝ ∗
    ghostVar rc.names.lastLog (1 : Qp).half (s.log.length, lastTerm s.log) ∗
    ghostVar rc.dur.role (1 : Qp).half stLeader ∗
    (leaderIs γ s.term i ∗ (∃ m : Nat, pubHalf γ i s.term m ∗ ⌜m ≤ a⌝) ∗
      ccfgOwn γ i s.term (lastCfgIdx s.log) ∗
      ∃ n0 : Nat, len0Is γ s.term n0 ∗
        (⌜s.cidx ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ s.term k p ∗ ⌜s.cidx ≤ k⌝ ∗ pubLe γ s.term s.cidx) ∗
        (⌜uint.nat li ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ s.term k p ∗ ⌜uint.nat li ≤ k⌝)) ∗
    mslot rc.hk i stLeader ∗
    verifyRegistry γ rc i ∗
    monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜a ≤ s.dur.1 ∧ s.cidx ≤ a⌝ ∗ fsmProd γ rc a ∗
    ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
    monoNatAuthOwn rc.dur.comp (1 : Qp).half c ∗ ⌜c ≤ a⌝ ∗
    r.[Raft, go!"configurations"] ↦ configurations.mk ccfg li cfg li ∗
    cfgAtIs γ s.log (uint.nat li) cfg ∗ cfgAtIs γ s.log (uint.nat li) ccfg ∗
    ⌜uint.nat li = lastCfgIdx s.log⌝ ∗
    cmtIdx γ s.term s.log (uint.nat li) ∗
    r.[Raft, go!"leaderCh"] ↦□ lch ∗ isChan lch γl Bool ∗ ownChan γl Bool (.Buffered bs) ∗
    ⌜sint.Z γl.chanCap = 1 ∧ bs.length ≤ 1⌝)

/-- (#68 H2b, helper hk: X1, design G) **The main goroutine's resources with the transfer flag's mirror** at `F`
(`cftH`), relative to the flag `F0` it had before: unchanged, or set (by `timeoutNow`) as a candidate with the
TimeoutNow token at `true`. (#68 H2b, helper hr: P5-G3) A set flag comes with the pre-election epoch closed. -/
def mainOwnP (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F0 : Bool) (s : SState) (st : w32) (F : Bool) :
    IProp GF :=
  iprop(cftH rc F ∗ ∃ (b : Bool) (o : Option (Nat × Nat × Nat × Nat)), mainOwnAtV r γ rc i s st b o ∗
    ⌜F = true → o = none⌝ ∗ ⌜F = F0 ∨ (F = true ∧ st = stCandidate ∧ b = true)⌝)

/-- (#68 H2b, helper hr: O5) **`processRPC`'s post, relative to its pre** `mainOwnAtV s st b o` with the flag `F`: the
handler kept the role, the flag and the election tokens (`processRPC` on a request but a TimeoutNow that changed neither
the role nor the term), or a TimeoutNow set the flag, the role `Candidate` and the token `true`, or the handler stepped
down (the epoch closed). The flag set always comes with the epoch closed. -/
def mainOwnR (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F : Bool) (st : w32) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) (s' : SState) (st' : w32) (F' : Bool) : IProp GF :=
  iprop(cftH rc F' ∗ ∃ (b' : Bool) (o' : Option (Nat × Nat × Nat × Nat)), mainOwnAtV r γ rc i s' st' b' o' ∗
    ⌜F' = true → o' = none⌝ ∗
    ⌜(F' = F ∧ st' = st ∧ b' = b ∧ o' = o) ∨ (F' = true ∧ st' = stCandidate ∧ b' = true) ∨
      (F' = F ∧ st' = stFollower ∧ o' = none)⌝)

/-- (#68 H2b, helper hk: X1, design G) **Between the loops**: the flag clear (`mainOwnAt`), or set with the token
at `true` as a candidate (`runCandidate` reads it and elects without a pre-election). -/
abbrev mainOwnC (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (F : Bool) : IProp GF :=
  mainOwnP r γ rc i false s st F

/-- The main goroutine's resources at some protocol state `s` and raft state `st`, between the
handlers of `run`: in the state `Leader` (just elected, `runLeader` not yet entered) nothing was
appended since the election (`len0Is`, which `runLeader`'s commitment needs), and (stage 4) the
commitment's half of the configuration it will count (`newCommitment` takes it). -/
def mainOwn (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(∃ (s : SState) (st : w32) (F : Bool), mainOwnC r γ rc i s st F ∗
    (⌜st ≠ stLeader⌝ ∨ len0Is γ s.term s.log.length ∗ ccfgOwn γ i s.term (lastCfgIdx s.log) ∗
      pubHalf γ i s.term 0 ∗ rc.hk.elect.led i s.term))

/-- The leader state fields outside `runLeader` (any values). -/
def leaderStateAny (r : Loc) (rc : RCtx GF) : IProp GF :=
  iprop(∃ (cc : GoChan) (cm : Loc) (infl : GoSlice) (rs nt : GoMap) (sd : GoChan),
    ghostMapAuth rc.names.vnm (1 : Qp).half (∅ : GMap Loc Unit) ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"commitCh"] ↦ cc ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"commitment"] ↦ cm ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"inflight"] ↦ infl ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"replState"] ↦ rs ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"notify"] ↦ nt ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"stepDown"] ↦ sd)

/-- One inflight future: the future, its index and entry. -/
structure InflightItem where
  f : Loc
  k : Nat
  e : Entry

/-- **The leader state** of the main goroutine during `runLeader` of term `T`: `leaderIs`, the
commit channel and the commitment (`isCommitment`, start index `len0 + 1`), the inflight futures
(in index order, each dispatched in `T`: an entry of `llog T`, with its responder obligation),
the replication goroutines' handles (one per started server `j ≠ i`; which ones: `leader.leaderOwnC`),
`notify` (stage 2) the
registered verify futures with their responder sides, `stepDown` a notification bag. -/
def leaderOwn (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (T : Nat) : IProp GF :=
  iprop(∃ (cc : GoChan) (cm : Loc) (infl : GoSlice) (fs : List InflightItem) (rs : GoMap)
      (rmap : GMap SID Loc) (nt : GoMap) (sd : GoChan) (n0 : Nat),
    leaderIs γ T i ∗ len0Is γ T n0 ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"commitCh"] ↦ cc ∗ cmChanAny cc ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"commitment"] ↦ cm ∗ isCommitment γ rc i T cm ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"inflight"] ↦ infl ∗
    infl ↦* fs.map InflightItem.f ∗ ownSliceCap Loc infl (DFrac.own 1) ∗
    ⌜(fs.map InflightItem.k).Pairwise (· < ·)⌝ ∗
    ([∗list] x ∈ fs, futResp γ rc i x.f x.k x.e ∗ llogIdx γ T x.k x.e) ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"replState"] ↦ rs ∗ rs ↦$ rmap ∗
    ([∗map] j ↦ s ∈ rmap, replMain r γ rc i T j s) ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"notify"] ↦ nt ∗
    (∃ (NM : GMap Loc Unit) (vch : Loc), nt ↦$ NM ∗ ghostMapAuth rc.names.vnm (1 : Qp).half NM ∗
      r.[Raft, go!"verifyCh"] ↦□ vch ∗
      [∗map] v ↦ _u ∈ NM, leaderNotifyEntry γ rc i T vch v) ∗
    r.[Raft, go!"leaderState"].[leaderState, go!"stepDown"] ↦ sd ∗ notifyChan sd)

end defs

end github_com.hashicorp.raft

end Perennial
