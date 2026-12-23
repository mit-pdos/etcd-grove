/-
The results of the server's apply thread (`server/v3/etcdserver`, the consistent index and the
apply loop), restated at top level, with the trust base of each printed in the build log
(`#print axioms`). Lean-first (no Rocq counterpart).

**The end-to-end result** (the apply package's unit 3, 2026-10-12): the apply thread's
`applyEntries` keeps the consistent-index protocol (`loopOk`: no entry's writes applied twice,
none above `ci` skipped; `InvApply.lean`) and, through the proved `apply.Apply`, takes the KV
from `x` to `x'` by `entriesStep c (unapplied ai ms) x x'` (`applyEntries_model`): the batch's
entries above the applied index, in order, each normal entry above the consistent index `c`
applied by the txn package's client model, each at or below it replayed without effect. Its
premises: the protocol's (`loopOk`, `entriesFrom`), the KV's (`logShape`: every normal entry's
data decode to a request with an id or a header, neither a compaction nor empty, satisfying the
txn package's premises at every state where the size clauses hold, which they do at the state it
meets, the apply thread's log being small by the store's time receipts: D19c's move), and the components' contracts (the apply
package's `Contracts.lean`, `applyConfChange`'s, the names-only callees').

The corollaries are on the run's trace (`entriesStep_trace`: the states it passes through):
* **A KV entry above `ci`** (`applyEntries_kv`): skipped or rejected by the admin check (the
  state as it is), or dispatched to the outcome of the uber-applier's chain (`alarmPut`,
  `alarmDelete`, `alarmRange`, `alarmTxn` of the apply package's `Results.lean`: the txn
  package's `putModel`, `deleteModel`, `txnModel`, the range, or a layer's rejection), the log
  the outcome commits (`apply.apply_kv`).
* **A replayed entry** (`applyEntries_replay_no_write`): an entry at or below `ci` changes
  nothing (the double-apply half of the consistent-index guarantee, on the KV).
* **A rejected entry** (`applyEntries_rejected_no_write`): rejected by the admin check or by a
  layer, the log as it is.

**The apply loop's step and the applied index** (the request path's unit 4b, 2026-10-13):
`applyAll_model` (linked `applyAll`: `applyEntries_model`'s content for the whole step, the
applied index's waiters triggered at the new applied index, under raft's no-snapshot contract);
`applied_log_at` (each `setAppliedIndex` publishes the KV log after its entry as the log applied
through that index, `appliedLogAt`, which agrees; since unit C2a, 2026-10-14, the log is deposited
ahead, `applied_predeposit`, before the entry's result reaches its proposer, and the applied logs
grow with the index, `appliedMono`); with `EtcdServer.Range.spec`, a linearizable read
at the committed index `c` returns the state of a log extending the one applied through some
index `ci₀ ≥ c`, and that log is exactly the apply thread's after the entry `ci₀`. The read
loop's contracts are met by the server's objects: `read_server` (`isReadServer` for `*EtcdServer`)
and `read_raft` (`isReadRaft` for its `raftNode`); `wait_time` (`pkg/wait`'s `*timeList` is a
`WaitTime`).

**The server's raft contracts, from raft's specs** (stage R7b of the raft v3.7 retarget,
2026-10-16; D10): `node_contract_ifc` (`isRaftNodeIfc`: `Ready`, `Advance`, `Tick`, `ReadIndex`
from the node API's linked results at the server's storage model, `NodeApiLink.lean`; `Stop` the
premise `rnStopOk`), `node_contract_propose` (`raftPropose` from the node API's `Propose`) and `node_contract_memstor` (`isRNMemStor` from raft's
`memStorage_Append`), over the wrapper's names (`rnEnvOk`, raft's `isNode`, the commit invariant
and the committed index's); the errors are raft's (`NodeBridge.lean`; the two error facts
`rnCtxErrOk`, a done context's, and `rnPropErrOk`, a proposal's own result, were premises until
stage R7c).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.auth.TokenKeeperRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthBound
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Authenticate
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WarnLendLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthFuel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminChain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadRaft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeBridgeLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStart
public import Proof.go_etcd_io.etcd.pkg.v3.wait.TimeListIfc
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.HooksBackend
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorContract
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LessorOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDerive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.auth.NewAuthStoreOn
public import Proof.go_etcd_io.etcd.server.v3.auth.Boot
public import Proof.go_etcd_io.etcd.server.v3.auth.Latest
public import Proof.go_etcd_io.etcd.server.v3.auth.ReadLb
public import Proof.go_etcd_io.etcd.server.v3.auth.FreshCheck
public import Proof.go_etcd_io.etcd.server.v3.auth.FreshWrap
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__UserAdd_sure
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestAdmin
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthApplyLatestTxn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthCheckTxnLb
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnKVL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVOutcomeOn
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__UserAdd_tieSure
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrvLinked
public import Proof.go_uber_org.zap.Int
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerAllocOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyTieOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdminL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NoSpaceDeadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NoSpaceDeadAdminOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStartLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashesLinked

@[expose] public section

-- `#print axioms` prints the axioms by their full names: shortening each name to the
-- shortest unambiguous one in this environment took most of this module's build (25s of
-- 31s for the server's `txn/Results.lean`).
set_option pp.fullNames true

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-! ## One entry -/

/-- The chain stays one the uber-applier builds (`alarmChain`) across an entry. -/
theorem batchStep_alarmChain (on : Bool) (c : w64) {cl : w64} (m : EntryModel) (y y' : apply.ApplyKV) (ns cr : Bool)
    (h : batchStep c cl m y y') (hc : y.chain = apply.alarmChain on ns cr) :
    ∃ ns' cr', y'.chain = apply.alarmChain on ns' cr' := by
  unfold batchStep at h
  split at h
  · obtain ⟨out, h⟩ := h
    unfold entryStep at h
    split at h
    · rw [h.1]; exact ⟨ns, cr, hc⟩
    · obtain ⟨rq, -, -, -, h⟩ := h
      -- (ledger 2026-12-07) a revocation the claim skips keeps the state
      rcases apply.applyStepCl_or h with h | h
      swap
      · rw [h]; exact ⟨ns, cr, hc⟩
      cases out with
      | skipped => rw [h.2]; exact ⟨ns, cr, hc⟩
      | rejected => rw [h.2]; exact ⟨ns, cr, hc⟩
      | dispatched o sk =>
        rcases h.2.2.2 with h' | ⟨-, -, -, ns', cr', h'⟩
        · rw [h', hc]; exact ⟨ns, cr, rfl⟩
        · rw [hc, apply.alarmChain_authOn] at h'; exact ⟨ns', cr', h'⟩
  · rw [h]; exact ⟨ns, cr, hc⟩

/-- **A KV entry above `ci`** (`v3`): skipped (no data, or no waiter and no side effect) or
rejected by the admin check, the state as it is; or dispatched, its outcome the chain's in the
txn package's terms (`apply.apply_kv`). -/
theorem entryStep_kv (m : EntryModel) (y y' : apply.ApplyKV) (out : apply.ApplyOut)
    (rq : apply.IRRModel) (on ns cr : Bool) {cl : w64} (h : entryStep cl m true y y' out)
    (hd : apply.irrDecode m.data = some rq) (hk : apply.isKVKind (apply.dispatchKind rq) = true)
    (hc : y.chain = apply.alarmChain on ns cr) :
    ((out = .skipped ∨ out = .rejected) ∧ y' = y) ∨
    ∃ o sk, out = .dispatched o sk ∧ y'.log = o.logAfter y.log ∧ y'.chain = y.chain ∧
      ((∃ op, rq.put = some op ∧ apply.dispatchKind rq = .put ∧
          apply.alarmPut ns cr op y.log o) ∨
       (∃ op, rq.deleteRange = some op ∧ apply.dispatchKind rq = .deleteRange ∧
          apply.alarmDelete cr op y.log o) ∨
       (apply.dispatchKind rq = .range ∧ apply.alarmRange cr y.log o) ∨
       (∃ t, rq.txn = some t ∧ apply.dispatchKind rq = .txn ∧
          apply.alarmTxn ns cr t y.log o)) := by
  unfold entryStep at h
  split at h
  · exact Or.inl ⟨Or.inl h.2, h.1⟩
  · obtain ⟨rq', -, hd', -, h⟩ := h
    rw [hd] at hd'; cases hd'
    -- (ledger 2026-12-07) a KV request is no revocation: no claim skips it
    have hnr : apply.dispatchKind rq ≠ .leaseRevoke := fun h' => by rw [h'] at hk; cases hk
    exact apply.apply_kv rq y y' out on ns cr hc hk (apply.applyStep_of_Cl (apply.not_claimSkips_kind hnr) h)

/-- **A replayed entry changes nothing** (`v3 = false`). -/
theorem entryStep_no_v3 (m : EntryModel) {cl : w64} (y y' : apply.ApplyKV) (out : apply.ApplyOut)
    (h : entryStep cl m false y y' out) : y' = y := by
  unfold entryStep at h
  split at h
  · exact h.1
  · obtain ⟨rq, -, -, -, h⟩ := h
    rw [apply.applyStepCl_v3false] at h
    exact apply.apply_no_v3_no_write rq y y' out h

/-- **A rejected entry writes nothing**: rejected by the admin check, or dispatched to a layer's
or the backend's rejection. -/
theorem entryStep_rejected_no_write (m : EntryModel) {cl : w64} (v3 : Bool) (y y' : apply.ApplyKV)
    (out : apply.ApplyOut) (h : entryStep cl m v3 y y' out)
    (hr : out = .rejected ∨ ∃ k sk, out = .dispatched (.rejected k) sk) : y'.log = y.log := by
  unfold entryStep at h
  split at h
  · rw [h.1]
  · obtain ⟨rq, -, -, -, h⟩ := h
    rcases apply.applyStepCl_or h with h | h
    · exact apply.apply_rejected_no_write rq v3 y y' out hr h
    · rw [h]

/-! ## The apply loop -/

section triples
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The apply loop implements the client model over the committed entries** (`s.applyEntries
(ep, ap)`, linked): the consistent-index protocol kept (`loopOk`, `ep.appliedi` advanced to the
last entry), and the apply thread's KV taken from `x` to `x'` by `entriesStep c (unapplied ai ms)`
(`c` the consistent index at the start), under the entries' shapes (`logShape`). (R2d'a swap batch
3, 2026-11-06) At a restart point: `applyEntries.specBatch` is the restart form (Go's rows at Go's
log, the ghost rows at `ghostOf rp A`, `kvBatchR`, `srvRestR`), in place of the first-start form,
its instance at `rp = RestartPt.first`, `g = ai`; stronger at every caller with `ai0 ≤ ciEff` (every
existing caller). -/
theorem applyEntries_model [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : EtcdServer.applyEntries.spec (GF := GF) (hG := hG) :=
  EtcdServer.wp_applyEntries

/-- **The apply loop's step** (`s.applyAll(ep, ap)`, linked; the request path's unit 4b):
`applyEntries_model`'s content for the whole step (the KV from `x` to `x'` by `entriesStep`
over the entries above the applied index, `loopOk` kept), the applied index at the new `ai'`
(`srvAppliedOwn`, `appliedAtLeast`) with the log applied through it the KV's (`appliedLogAt γr ai'
x'.log`), the applied index's waiters through `ai'` released (`applyWait.Trigger`), under raft's
no-snapshot contract (`ap.snapshot = nil`) and the snapshot, compaction and merged-snapshot
contracts. (2026-10-26) Under `ErrorStringLeaf`: the compaction (`compactRaftLog`, proved since)
decides `errors.Is(err, raft.ErrCompacted)` of an `errors.New` error. (The auth component's stage 2, 2026-11-04) In both auth modes: the
batch over the component `C`, the snapshot payload `specSnapM` (its off corollary deleted in stage 3: no caller used it). (R2d'a swap
batches 2-3, 2026-11-06) Both at a restart point: the batch `specBatch` the restart form (the ghost
rows at `ghostOf rp`, `kvBatchR`, `srvRestR`), in place of the first-start form, its instance at
`rp = RestartPt.first`, `g = ai`, given `ai0 ≤ ciEff` (every existing caller). (restart3 A1,
2026-11-15) No window row: the fork's merge defers a merged snapshot inside the replay window; until
then the batch took `winNoMergedSendR` over a borrowed `T` and `srvSnapBagN`. -/
theorem applyAll_model [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : EtcdServer.applyAll.spec (GF := GF) (hG := hG) :=
  EtcdServer.wp_applyAll

/-- **The applied logs** (the apply-side half of a linearizable read's log, `EtcdServer.Range.spec`; the request path's
unit 4b): `setAppliedIndex` (linked), right after the entry at index `v'` with mvcc's certificate
of the KV log `L`, publishes `L` as the log applied through `v'` (`appliedLogAt γr v' L`; deposited
ahead since unit C2a, 2026-10-14, `srvAppliedPre`, `applied_predeposit`); `apply`
(linked) does it for every entry, so its result's index has the KV's log after the batch; and the
log applied through an index is unique. Together with `EtcdServer.Range.spec`: a linearizable read at
the committed index `c` returns the state of a log extending the one applied through some index
`ci₀ ≥ c`, and that log is exactly the apply thread's after the entry at `ci₀`. (R2d'a swap batch 3,
2026-11-06) `apply.spec` is the restart form (`apply.specAt (· ≠ .any)`: the applied index `g` the
ghost's, `appliedLogAt γr g'` after), in place of the first-start form, its instance at
`rp = RestartPt.first`, `g = f0 - 1`; stronger at every caller with `ai0 ≤ ciEff` (every existing
caller). -/
theorem applied_log_at [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdServer.setAppliedIndex.spec (GF := GF) (hG := hG) ∧
    EtcdServer.apply.spec (GF := GF) (hG := hG) ∧
    ∀ (γr : ReadNames) (i : w64) (L L' : mvcc.Log),
      ⊢ appliedLogAt (GF := GF) γr i L -∗ appliedLogAt γr i L' -∗ ⌜L = L'⌝ :=
  ⟨EtcdServer.wp_setAppliedIndex, EtcdServer.wp_apply, appliedLogAt_agree⟩

/-- **`*EtcdServer` meets the read loop's `server` contract** (`isReadServer`, the request path's
unit 4b; its nine methods linked): from the server's views at the deployment's auth setting `au`
(`isServerReqM`, `isServerReadM`; no-mode N3 m5a: until then the auth-off views), with
the caller's resource `srvReadLR s` (the logger's and the two notifiers' reader slots) and the id
resource `idCred ρ.ids 1` (the id budget; since R7b the id's `NextRequestID` also mints raft's
fresh read-context token and read credit from the server's mint, at the read names `ρ.rd = γr`). -/
theorem read_server (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (hρ : ρ.rd = γr) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM au s E ρ ∗ isServerReadM au s E γr ⊢
      isReadServer (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s) γr (srvReadLR s)
        (idCred ρ.ids 1) :=
  isReadServer_of_serverM au EtcdServer.wp_ApplyWait EtcdServer.wp_Done EtcdServer.wp_Stopping
    EtcdServer.wp_LeaderChanged EtcdServer.wp_FirstCommitInTermNotify EtcdServer.wp_NextRequestID
    EtcdServer.wp_RequestTimeout EtcdServer.wp_AppliedIndex EtcdServer.wp_Logger s E ρ γr hρ

/-- **The server's raft wrapper meets the read loop's `raftInterface` contract** (`isReadRaft`, the
request path's unit 4b; `ReadState` and `ReadIndex` linked): over the node contract
(`isRaftNodeIfc`, discharged from raft's node specs since stage R7b, `node_contract_ifc`:
`ReadIndex` registers at a committed bound, the `Ready`'s read states answer the registrations),
at the read names `E.γr` and registrations `E.RQ`. -/
theorem read_raft (E : RNEnv GF) (γ : RNNames GF) (r : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isRaftNode E γ r ⊢
      isReadRaft (interface.mkOk (go.GoType.PointerType raftNode.ty) #r) E.γr E.RQ :=
  isReadRaft_of_raftNode raftNode.wp_ReadState raftNode.wp_ReadIndex E γ r

/-- **The node meets the server's `raft.Node` contract** (`isRaftNodeIfc`; stage R7b, D10): `Ready`,
`Advance`, `Tick` and `ReadIndex` from raft's linked `node.wp_Ready`, `wp_Advance`, `wp_Tick`,
`wp_ReadIndex` (`isRaftNodeIfc_of_isNode`), over the wrapper's facts of `E` (`rnEnvOk`), raft's
`isNode` by the wrapper's names (`rnIsNode`), the server's view of raft's commit invariant
(`srvRaftLogInv`) and the committed index's invariant (`srvCommittedInv`, the log `ReadIndex`'s
bound is read from); `Stop` from raft's `node.Stop` (2026-10-30, the repair; until then the premise
`rnStopOk`), `ApplyConfChange` from `node.ApplyConfChange` (`raftApplyCC`). The context's
error is one the gRPC layer takes since stage R7c (raft's `ctxErr` names it, by the trust-boundary
spec `context.ErrDone`; until then the premise `rnCtxErrOk`). -/
theorem node_contract_ifc (E : RNEnv GF) (γ : RNNames GF) (s : Loc) (issued : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      rnEnvOk E γ ∗ rnIsNode γ ∗ srvCommittedInv s E.γr ∗
      rnMemStorReg γ ∗ srvRdCtxInv E.γr.raft issued ⊢
      isRaftNodeIfc E γ (rnNodeIface γ) :=
  isRaftNodeIfc_of_isNode E γ s issued (srvApi_wp_Ready γ.node) (srvApi_wp_Advance γ.node)
    (srvApi_wp_Tick γ.node) (srvApi_wp_Stop γ.node) (srvApi_wp_ReadIndex γ.node)
    (srvApi_wp_ApplyConfChange γ.node) srvMemIds_pend_law_holds
    (srvApi_wp_TransferLeadership γ.node)

/-- **The node meets the request path's `raftPropose`** (stage R7b, D10): from raft's linked
`node.wp_Propose` and, since audit phase B3 (2026-10-18), `node.wp_ApplyConfChange`
(`raftPropose_of_isNode`), over `rnEnvOk`, `rnIsNode` and `srvRaftLogInv`. The
errors are raft's since stage R7c (`propErr`: `nil`, `ErrStopped`, the context's `Canceled` or
`DeadlineExceeded`, the proposal's `ErrProposalDropped`), each one the gRPC layer takes
(`applyErrIs_of_propErr`, by the server's and the read package's facts). -/
theorem node_contract_propose (E : RNEnv GF) (γ : RNNames GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      rnEnvOk E γ ∗ rnIsNode γ ∗ srvRaftLogInv E.γr.raft ⊢
      raftPropose E.γr.raft (rnNodeIface γ) :=
  raftPropose_of_isNode E γ (srvApi_wp_Propose γ.node)

/-- **The `MemoryStorage` meets the wrapper's `isRNMemStor`** (stage R7b, D10; 2026-10-30, the
repair: over the linked `MemoryStorage.wp_Append`, under the storage's lock invariant), for a
registered storage. -/
theorem node_contract_memstor (γ : RNNames GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ rnMemStorReg γ ∗
      memStorLock γ.ms γ.γs ⊢
      isRNMemStor γ γ.ms :=
  isRNMemStor_of_memstorage γ

/-- **The server's raft wrapper from raft's `StartNode`** (stage R8b-C of the raft v3.7 retarget,
2026-10-16; D12, `NodeStart.lean`): on the new cluster's path, `bootstrappedRaft.newRaftNode`
(linked: through it raft's `wp_StartNode`, `Bootstrap`'s conf-change entries at term 1, and
`newRaftNode`) yields the wrapper's struct value with its components, the loop's and the apply
side's tokens at `[]`, `srvRaftLogInv` at `pre = []`, and the installer of `isRaftNode` at the
address `NewServer` copies the struct to, from the new cluster's ghost allocation
(`ownRaftGhost_alloc_boot`: a stub, `sorryAx` below, until stage R8b-A lands), the budget, a fresh
registered `MemoryStorage`, the server's own invariants and the trust-boundary premises
(`NodeStart.lean`'s header classifies them). `PreVote` and `CheckQuorum` either way (etcd's
default configuration) since 2026-10-17. -/
theorem server_raft_node_start [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    NodeStartSpec (GF := GF) :=
  raftNode_of_StartNode bootstrappedRaft.wp_newRaftNode srvApi_wp_MemInitialState
    srvApi_wp_MemSnapshot srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm
    srvApi_wp_MemEntries srvApi_wp_Ready srvApi_wp_Advance srvApi_wp_Tick srvApi_wp_Stop
    srvApi_wp_ReadIndex srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot
    srvApi_wp_Propose srvApi_wp_ApplyConfChange

/-- **`pkg/wait`'s `*timeList` is a `WaitTime`** (`isWaitTime`, the request path's unit 4b;
`Wait`, `Trigger` linked): for a predicate `P` of deadlines monotone downward (`NewTimeList`'s
premise, with `P 0` and `closec` closed). -/
theorem wait_time (tl : Loc) (P : w64 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.wait ∗ isTimeList tl P ⊢
      isWaitTime (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.wait.timeList.ty)
        #tl) P :=
  isWaitTime_of_timeList wait.timeList.wp_Wait wait.timeList.wp_Trigger tl P

/-- **`NewStorage`'s contract over the real WAL** (wal-item3, 2026-11-21; `RnNewStorageLinked.lean`): given the
storage package's initialization, `rnNewStorageOk`, from `NewStorage`'s proof and the storage methods' proofs over
the WAL's linked results at the server's message model (whose hard-state marshal law rests on
`raftpb.HardState`'s proved `PbCodecOk`, `pbHsC_codecOk_linked`; until #37 S5 its registration `pbHsC_reg`).
Under `os`'s field assumptions (the WAL's). Since wal-nostorageok
(2026-11-21) the server's `Link` passes it to `bootstrappedRaft.newRaftNode` (until then its spec's premise
`rnNewStorageOk`), and the results reaching it take those two classes. -/
theorem new_storage_contract [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
     : rnNewStorageOk.law (GF := GF) (hG := hG) :=
  rnNewStorageOk_law_holds raftpb.SnapshotMetadata.wp_GetIndex

end triples

/-- **The batch, entry by entry** (`entriesStep_trace` on the batch `applyEntries` applies): the
states `xs` the KV passes through, `xs[n]` before the `n`-th entry. -/
theorem applyEntries_trace (c ai : w64) (cf : List EntryModel → w64) (ms : List EntryModel) (x x' : apply.ApplyKV)
    (h : entriesStep c cf (unapplied ai ms) x x') :
    ∃ xs : List apply.ApplyKV, xs.length = (unapplied ai ms).length + 1 ∧ xs[0]? = some x ∧
      xs[(unapplied ai ms).length]? = some x' ∧
      ∀ (n : Nat) (m : EntryModel) (y y' : apply.ApplyKV), (unapplied ai ms)[n]? = some m →
        xs[n]? = some y → xs[n + 1]? = some y' → batchStep c (cf ((unapplied ai ms).take n)) m y y' :=
  entriesStep_trace c cf _ x x' h

/-- **Every KV entry above `ci` is applied by the client model**: in a run of a batch from a KV
whose chain is one the uber-applier builds, each normal entry above `c` whose request is a KV
request is skipped or rejected by the admin check (the state as it is), or dispatched to the
outcome of the chain at the state it meets (`alarmPut`/`alarmDelete`/`alarmRange`/`alarmTxn`:
the txn package's `putModel`/`deleteModel`/the range/`txnModel`, or a layer's rejection), which
commits the log `o.logAfter`. -/
theorem applyEntries_kv (c : w64) (cf : List EntryModel → w64) (ms : List EntryModel) (x x' : apply.ApplyKV)
    (on ns0 cr0 : Bool) (h : entriesStep c cf ms x x') (hc0 : x.chain = apply.alarmChain on ns0 cr0) :
    ∃ xs : List apply.ApplyKV, xs.length = ms.length + 1 ∧ xs[0]? = some x ∧
      xs[ms.length]? = some x' ∧
      ∀ (n : Nat) (m : EntryModel) (y y' : apply.ApplyKV) (rq : apply.IRRModel),
        ms[n]? = some m → xs[n]? = some y → xs[n + 1]? = some y' →
        m.typ = W32 0 → uint.Z c < uint.Z m.index → apply.irrDecode m.data = some rq →
        apply.isKVKind (apply.dispatchKind rq) = true →
        ∃ (ns cr : Bool) (out : apply.ApplyOut), y.chain = apply.alarmChain on ns cr ∧
          (((out = .skipped ∨ out = .rejected) ∧ y' = y) ∨
          ∃ o sk, out = .dispatched o sk ∧ y'.log = o.logAfter y.log ∧ y'.chain = y.chain ∧
            ((∃ op, rq.put = some op ∧ apply.dispatchKind rq = .put ∧
                apply.alarmPut ns cr op y.log o) ∨
             (∃ op, rq.deleteRange = some op ∧ apply.dispatchKind rq = .deleteRange ∧
                apply.alarmDelete cr op y.log o) ∨
             (apply.dispatchKind rq = .range ∧ apply.alarmRange cr y.log o) ∨
             (∃ t, rq.txn = some t ∧ apply.dispatchKind rq = .txn ∧
                apply.alarmTxn ns cr t y.log o))) := by
  induction ms generalizing x ns0 cr0 cf with
  | nil =>
    simp only [entriesStep] at h; subst h
    exact ⟨[x'], rfl, rfl, rfl, by simp⟩
  | cons m0 ms ih =>
    obtain ⟨x1, h1, hr⟩ := h
    obtain ⟨ns1, cr1, hc1⟩ := batchStep_alarmChain on c m0 x x1 ns0 cr0 h1 hc0
    obtain ⟨xs, hl, h0, hL, hs⟩ := ih (fun p => cf (m0 :: p)) x1 ns1 cr1 hr hc1
    refine ⟨x :: xs, by simp [hl], rfl, by simpa using hL, ?_⟩
    intro n m y y' rq hm hy hy' ht hgt hd hk
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hy
      simp only [Nat.zero_add, List.getElem?_cons_succ, h0, Option.some.injEq] at hy'
      subst hm hy hy'
      unfold batchStep at h1
      rw [ite_eq_left ht] at h1
      obtain ⟨out, h1⟩ := h1
      rw [decide_eq_true hgt] at h1
      exact ⟨ns0, cr0, out, hc0, entryStep_kv _ _ _ out rq on ns0 cr0 h1 hd hk hc0⟩
    | succ n =>
      simp only [List.getElem?_cons_succ] at hm hy hy'
      exact hs n m y y' rq hm hy hy' ht hgt hd hk

/-- **The replayed entries write nothing** (the double-apply half of the consistent-index
guarantee, on the KV): every step of a batch at an entry at or below `ci` leaves the KV as it
is; so a batch at or below `ci` leaves it. -/
theorem applyEntries_replay_no_write (c : w64) {cl : w64} (m : EntryModel) (y y' : apply.ApplyKV)
    (h : batchStep c cl m y y') (hle : uint.Z m.index ≤ uint.Z c) : y' = y := by
  unfold batchStep at h
  split at h
  · obtain ⟨out, h⟩ := h
    rw [decide_eq_false (by omega)] at h
    exact entryStep_no_v3 m y y' out h
  · exact h

theorem applyEntries_replay_all (c : w64) (cf : List EntryModel → w64) (ms : List EntryModel)
    (x x' : apply.ApplyKV)
    (h : entriesStep c cf ms x x') (hle : ∀ m ∈ ms, uint.Z m.index ≤ uint.Z c) : x' = x := by
  induction ms generalizing x cf with
  | nil => exact h
  | cons m ms ih =>
    obtain ⟨x1, h1, hr⟩ := h
    have e1 := applyEntries_replay_no_write c m x x1 h1 (hle m (by simp))
    rw [e1] at hr
    exact ih (fun p => cf (m :: p)) x hr (fun m' hm' => hle m' (by simp [hm']))

/-- **A rejected entry writes nothing**: a step of a batch at a normal entry whose outcome is a
rejection (the admin check's, or a layer's or the backend's in `dispatch`) leaves the log. -/
theorem applyEntries_rejected_no_write (c : w64) {cl : w64} (m : EntryModel) (y y' : apply.ApplyKV)
    (out : apply.ApplyOut) (h : entryStep cl m (decide (uint.Z c < uint.Z m.index)) y y' out)
    (hr : out = .rejected ∨ ∃ k sk, out = .dispatched (.rejected k) sk) : y'.log = y.log :=
  entryStep_rejected_no_write m _ y y' out h hr

/-! ## The request path (`v3_server.go`, `pkg/wait`, `pkg/idutil`; unit 2 of the request path)

**The handoff** (`processInternalRaftRequestOnce`, linked): a request proposed through raft with a
fresh id (`idutil.Generator.Next`), registered in the wait (`pkg/wait`) with the expectation that
its result be the apply thread's result of applying it (`resultΨ`), returns that result: the
apply package's `applyStep` and `applyResultIs` of the request the proposed data decode to, at
the KV state the entry met, with mvcc's certificate of the log after (`resultIs`); or an error,
with the proposal, if made, deposited with raft (it may still be applied: etcd's documented
behavior on a timeout). Its premises: the raft contract (`raftPropose`), the server's request-path
fields and invariants (`isServerReq`), a reader slot of `s.leadTimeMu`, one id credit, and, on the
apply side, the entries' claims (`entryWaitOk`, from raft's `batchCommitted`, unit 4).

**`put_applied`, `deleteRange_applied`** (linked `EtcdServer.Put`, `DeleteRange`): a `(resp, nil)`
return is the apply package's answer to the request (`putOutcomeIs`/`deleteOutcomeIs` at the log
`x.log` the entry met, no error), dispatched at `x` to `x'`, with `idxCert` of `x'.log`; an error
is the apply's (`appliedErr`) or the proposal's (`srvMaybeDeposited`: `put_err` is the right
disjunct of the same postcondition). (Auth-lease S3b D3) The success's client result is at a state
where the put's lease is not missing (`¬ leaseMissing`: the update's step committed the put).
`put_applied_model`/`deleteRange_applied_model`: through the
uber-applier's chain (`alarmChain`), the outcome is `alarmPut`/`alarmDelete` (the txn package's
`putModel`/`deleteModel`, or a layer's rejection) and the log after is the outcome's
(`apply.apply_kv`). The writing `Txn` and the read side: unit 3b's, below. -/

section request
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The handoff** (see the section header). -/
theorem request_handoff [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdServer.processInternalRaftRequestOnce.spec (GF := GF) (hG := hG) :=
  EtcdServer.wp_processInternalRaftRequestOnce

/-- **`put_applied` and `put_err`** (see the section header). -/
theorem put_applied [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdServer.Put.spec (GF := GF) (hG := hG) :=
  EtcdServer.wp_Put

/-- **`deleteRange_applied`** (see the section header). -/
theorem deleteRange_applied [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdServer.DeleteRange.spec (GF := GF) (hG := hG) :=
  EtcdServer.wp_DeleteRange

/-- **The wait registry** (`pkg/wait`'s `New`, linked). -/
theorem wait_new [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : wait.New.spec (GF := GF) (hG := hG) :=
  wait.wp_New

/-- **The id generator** (`pkg/idutil`, linked). -/
theorem idutil_next : idutil.Generator.Next.spec (GF := GF) (hG := hG) :=
  idutil.Generator.wp_Next

end request

/-- **What a successful `Put` applied** (pure; the success components of `put_applied`): through
the uber-applier's chain `alarmChain on ns cr`, the put's outcome is `alarmPut` (the txn package's
`putModel`, or a layer's rejection) and the log after is the outcome's. -/
theorem put_applied_model (op : OpFull) (hm : apply.HeaderModel) (x x' : apply.ApplyKV)
    (o : apply.Outcome) (skip on ns cr : Bool) (hc : x.chain = apply.alarmChain on ns cr)
    (h : apply.applyStep (apply.withHeader (irrPut op) hm) true x x' (.dispatched o skip)) :
    x'.log = o.logAfter x.log ∧ apply.alarmPut ns cr op x.log o := by
  have hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
    simp [apply.dispatchKind, apply.withHeader, irrPut, apply.irrEmpty]
  rcases apply.apply_kv _ x x' _ on ns cr hc (by rw [hk]; rfl) h with ⟨hout, -⟩ | ⟨o', sk, hout, hlog, -, hcases⟩
  · rcases hout with h1 | h1 <;> cases h1
  · cases hout
    refine ⟨hlog, ?_⟩
    rcases hcases with ⟨op', hop, -, ha⟩ | ⟨-, -, hd, -⟩ | ⟨hd, -⟩ | ⟨-, -, hd, -⟩
    · simp [apply.withHeader, irrPut] at hop
      subst hop; exact ha
    all_goals (rw [hk] at hd; cases hd)

/-- **What a successful `DeleteRange` applied** (pure): through `alarmChain on ns cr`, the delete's
outcome is `alarmDelete` of the decoded request's delete `op'` (`deleteModel`, or a layer's
rejection), the log after the outcome's. -/
theorem deleteRange_applied_model (op op' : OpFull) (hm : apply.HeaderModel) (rq' : apply.IRRModel)
    (x x' : apply.ApplyKV) (o : apply.Outcome) (skip on ns cr : Bool)
    (hc : x.chain = apply.alarmChain on ns cr)
    (hw : irrWireOf (apply.withHeader (irrDeleteRange op) hm) rq')
    (hop : rq'.deleteRange = some op')
    (h : apply.applyStep rq' true x x' (.dispatched o skip)) :
    x'.log = o.logAfter x.log ∧ apply.alarmDelete cr op' x.log o := by
  have hk : apply.dispatchKind rq' = .deleteRange := by
    rw [hw.2.2.1]; simp [apply.dispatchKind, apply.withHeader, irrDeleteRange, apply.irrEmpty]
  rcases apply.apply_kv _ x x' _ on ns cr hc (by rw [hk]; rfl) h with ⟨hout, -⟩ | ⟨o', sk, hout, hlog, -, hcases⟩
  · rcases hout with h1 | h1 <;> cases h1
  · cases hout
    refine ⟨hlog, ?_⟩
    rcases hcases with ⟨-, -, hd, -⟩ | ⟨op'', hop', -, ha⟩ | ⟨hd, -⟩ | ⟨-, -, hd, -⟩
    · rw [hk] at hd; cases hd
    · rw [hop] at hop'; cases hop'; exact ha
    all_goals (rw [hk] at hd; cases hd)

/-! ## The read side and `Txn` (unit 3b of the request path)

**`txn_applied_model`** (pure): through the uber-applier's chain the outcome is `alarmTxn` (the txn
package's `txnModel` or a layer's rejection), the log after the outcome's. (No-mode N3 m5a, 2026-12-06:
the mode-off results `range_linearizable`, `range_serializable`, `txn_readonly`, `txn_applied` and
`request_delivered`, over the mode-off views, deleted: every server runs its auth store.) -/

/-- **What a successful writing `Txn` applied** (pure; the success components of `txn_applied`):
through the uber-applier's chain `alarmChain on ns cr`, the transaction `t'` of the decoded request
has the outcome `alarmTxn` (the txn package's `txnModel`, or a layer's rejection), the log after
the outcome's. -/
theorem txn_applied_model (tw : txn.TxnModelW) (t' : TxnModel) (hm : apply.HeaderModel) (rq' : apply.IRRModel)
    (x x' : apply.ApplyKV) (o : apply.Outcome) (skip on ns cr : Bool)
    (hc : x.chain = apply.alarmChain on ns cr)
    (hw : irrWireOf (apply.withHeader (irrTxn tw) hm) rq')
    (ht : rq'.txn = some t')
    (h : apply.applyStep rq' true x x' (.dispatched o skip)) :
    x'.log = o.logAfter x.log ∧ apply.alarmTxn ns cr t' x.log o := by
  have hk : apply.dispatchKind rq' = .txn := by
    rw [hw.2.2.1]; simp [apply.dispatchKind, apply.withHeader, irrTxn, apply.irrEmpty]
  rcases apply.apply_kv _ x x' _ on ns cr hc (by rw [hk]; rfl) h with ⟨hout, -⟩ | ⟨o', sk, hout, hlog, -, hcases⟩
  · rcases hout with h1 | h1 <;> cases h1
  · cases hout
    refine ⟨hlog, ?_⟩
    rcases hcases with ⟨-, -, hd, -⟩ | ⟨-, -, hd, -⟩ | ⟨hd, -⟩ | ⟨t'', ht', -, ha⟩
    · rw [hk] at hd; cases hd
    · rw [hk] at hd; cases hd
    · rw [hk] at hd; cases hd
    · rw [ht] at ht'; cases ht'; exact ha

/-! ## The apply thread's KV over the real backend (2026-10-13, unit 6)

The server's results above are generic in the store's backend instance (`txn.isKV` no longer
pins `γ.kb = none`). `NewStore` over the real backend (`mvcc_NewStore_backend`, resting on the
backend's proof and bbolt's key-value contract) makes what the apply thread starts with: the
store as the txn package's `isKV`, its reader slots, the sole writer of the initial log, and a
supply of `N` write tokens (`txn.storeWTs`, the backend's write-back tokens: `applyEntries`
spends one per entry). The premises are the backend creator's (the backend's constructor is not
proved): the backend made for the real instance, its post-lock hook set for good (until premise
fixes 5, 2026-11-10, also `keySized`, fewer than `2 ^ 62` entries of the `Key` bucket in any state a
read transaction holds, assumed; now proved, `mvcc.keySized_at`, from bbolt's address-space bound
`backend.rtxSnap_size`), the clients' view of the empty
`Key` bucket, the lock resource's registration right, `N + 2` write-back tokens (`NewStore`
spends two) and a reader token per reader slot; and, since the merge with the store's compaction
(unit 5a, 2026-10-13), `NewStore`'s premise on its configuration (`mvcc.batchLimitOk`:
`0 ≤ CompactionBatchLimit ≤ 2^56`, the backend-compaction stage's scope premise).
The store is never compacted here: `NewStore`'s half of the compaction revision's authority is
given up (`crevFrozen_alloc`), so its readers are those of a never-compacted store
(`storeReader`); the backend records no compaction (`bkNoCmp`, `NewStore`'s: D19l (v) (A), D22 S-g),
and the right to close the store holds its scheduler's stop token (D19m (C)). (Question 5's core
stage, part (1), the review's N4: the store does not compact, `hcm : d.cm = false`, so it keeps no
reader back for a compaction job and needs none of its budgets; M2 turns the server's compaction
on.) -/

section backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}
/- (T10 session 10) Generic over the apply protocol's image row `Rw` (`consInv γA Rw`). -/
variable {Rw : TRow GF}
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The apply thread's KV over the real backend** (restated over mvcc's API, R8, 2026-11-07;
until then over mvcc's internals, `txn.isKV`/`soleWriter` at a non-compacting instance): `NewStore`
on a fresh backend of the real instance `d` (in compaction mode, `bridgeParams`/`leaseParams`; its
data the empty history's image: no key, no compaction recorded), its storage opened at `mvccStart`
(`etcdStorage_open.law`, `mvccImage_fresh.law`), gives a store of the API (`isMvcc` at `*store`), at
`mvccStart`, open, with the backend's whole share at the batch lock `Pk` and the hook `f` frozen
(`hookIs`), its reader tokens and range deleter, the client's rest (`backendRest`) and two counted
reader slots. (mvccfull's Freeze, 2026-11-10) The lessor's owner part with no lease
(`lease.leaseOwn γl [] ∅`, `NewLessor`'s post) is lent and given back: `NewStore` on any image
re-attaches the restored keys' leases through it. -/
theorem server_kv_backend [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (lg : Loc) (le : GoInterface)
    (cfg : go_etcd_io.etcd.server.v3.storage.mvcc.StoreConfig)
    (d : mvcc.KBReal) (hP : mvcc.bridgeParams d.P) (hlp : mvcc.leaseParams d.P) (hcm : d.cm = true)
    (Pk K : backend.BNames → IProp GF) (D : backend.Data)
    (hk : ∀ k, backend.dget D mvcc.keyName k = none)
    (hsch : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes = none)
    (hfin : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes = none)
    (γl : GName) (f : GoFunc) (rd0 : GoFunc) (hcfg : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hrb : receiptBound GF ≤ 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        -- (premise-fixes-6) the logger nil or a zap logger (mvcc's `NewStore`, approved D2b)
        zapLoggerOrNil lg ∗
        backend.plHookRO d.γB f ∗
        backend.newPostKP d.γB d.P (fun _ => mvcc.api.mvccW d.gx) Pk K d.be D ∗
        mvcc.api.mvccWReg d.gx ∗ backend.wbTok d.γB ∗ backend.wbTok d.γB ∗
        □ (⧗ 1 ={⊤}=∗ backend.wbTok d.γB) ∗
        ([∗list] _x ∈ List.replicate (backend.rdStockN - 2) (), backend.bOpen d.γB backend.rdOpen) ∗
        lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗ lease.leaseOwn γl [] ∅ }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.NewStore)) (Val #lg))
        (Val #(interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
        (Val #le)) (Val #cfg))
    {{ (s : Loc), RET #s;
        ∃ γ : mvcc.api.MvccName, ⌜mvcc.api.mvccLeases γ = γl⌝ ∗
          mvcc.api.isMvcc (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.mvcc.store.ty) #s) γ ∗
          mvcc.api.mvccState γ mvcc.api.mvccStart ∗ mvcc.api.mvccOpen γ ∗
          mvcc.api.mvccBackend γ 1 (mvcc.api.etcdStorage d) (Pk d.γB) ∗
          mvcc.api.hookIs (mvcc.api.etcdStorage d) f ∗
          mvcc.api.mvccReaders γ mvcc.api.mvccReaderN ∗
          (∃ rd : GoFunc, lease.rdOwn γl rd ∗ mvcc.api.mvccDeleter rd γ) ∗
          mvcc.api.backendRest d.γB d.P K d.be D ∗
          backend.rdTok d.γB d.P d.be ∗ backend.rdTok d.γB d.P d.be ∗
          lease.leaseOwn γl [] ∅ }} := by
  iintro %Φ ⟨#Hpkg, #Hbpkg, #Hsch, #Hzl, #Hhk, HPKP, Hreg, Hw1, Hw2, #Hsup, Hos, Hlrd, #Hle, Hro, Hlo⟩ HΦ
  ihave #Hsz := mvcc.keySized_at (GF := GF) d.P
  imod (mvcc.api.mvccApi_mvccImage_fresh_law_holds D hk hsch hfin) with #Him
  imod (mvcc.api.mvccApi_etcdStorage_open_law_holds d Pk K D mvcc.api.mvccStart.log
      mvcc.api.mvccStart.crev false hP hlp hcm) $$ [Hsz Him HPKP Hreg Hw1 Hw2 Hsup Hos]
    with ⟨Hsto, Hrest, Hrt1, Hrt2⟩
  · iframe Hsz Him HPKP Hreg Hw1 Hw2 Hsup Hos
  rw [← mvcc.api.etcdStorage_val d]
  haveI : ReceiptBoundLe GF (2 ^ 48) := ⟨hrb⟩
  -- (mvccfull's Freeze, 2026-11-10) the spec on any image, at the fresh one; the lessor's owner part
  -- (no lease) lent and given back
  iapply (mvcc.api.mvccApi_NewStore_wp_proof lg le cfg (mvcc.api.etcdStorage d) (Pk d.γB) γl rd0
      mvcc.api.mvccStart false [] (DFrac.own 1) func.nil iprop(True) iprop(True) iprop(True)
      iprop(True) iprop(True))
    $$ [Hsto Hlrd Hro Hlo]
  · iframe Hpkg Hbpkg Hsch Hzl Hsto Hlrd Hle Hro Hlo
    isplitr
    · ipureintro; exact ⟨hcfg, .start, rfl⟩
    isplitr
    · ipureintro; intro it lid hl; rw [mvcc.api.pendItems_mvccStart] at hl; cases hl
    simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  inext
  iintro %s ⟨%γ, %Hγ, #Hkv, Hst, Hop, HB, Hrds, -, Hdel, Hlo, -, -⟩
  iapply HΦ
  iexists γ
  first | rw [mvcc.api.pendItems_mvccStart] | rw [show mvcc.pendItems [[], []] [] = ∅ from mvcc.api.pendItems_mvccStart]
  iframe Hkv Hst Hop HB Hrds Hdel Hrest Hrt1 Hrt2 Hlo
  isplitr
  · ipureintro; exact Hγ
  rw [mvcc.api.etcdStorage_hookIs]
  iexact Hhk

/-- **The server's KV over the real backend: `mvcc.New`'s watchable store** (restated over mvcc's
API, R8, 2026-11-07; until then over mvcc's internals, `txn.isKV`/`kvWriter`/`isWatchableStore` at a
non-compacting instance): as `server_kv_backend`, for `New` (`isMvcc` at `*watchableStore`). -/
theorem server_kv_watchable [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (lg : Loc) (le : GoInterface)
    (cfg : go_etcd_io.etcd.server.v3.storage.mvcc.StoreConfig)
    (d : mvcc.KBReal) (hP : mvcc.bridgeParams d.P) (hlp : mvcc.leaseParams d.P) (hcm : d.cm = true)
    (Pk K : backend.BNames → IProp GF) (D : backend.Data)
    (hk : ∀ k, backend.dget D mvcc.keyName k = none)
    (hsch : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes = none)
    (hfin : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes = none)
    (γl : GName) (f : GoFunc) (rd0 : GoFunc) (hcfg : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hrb : receiptBound GF ≤ 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        -- (premise-fixes-6) the logger nil or a zap logger (mvcc's `NewStore`, approved D2b)
        zapLoggerOrNil lg ∗
        backend.plHookRO d.γB f ∗
        backend.newPostKP d.γB d.P (fun _ => mvcc.api.mvccW d.gx) Pk K d.be D ∗
        mvcc.api.mvccWReg d.gx ∗ backend.wbTok d.γB ∗ backend.wbTok d.γB ∗
        □ (⧗ 1 ={⊤}=∗ backend.wbTok d.γB) ∗
        ([∗list] _x ∈ List.replicate (backend.rdStockN - 2) (), backend.bOpen d.γB backend.rdOpen) ∗
        lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗ lease.leaseOwn γl [] ∅ }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.New)) (Val #lg))
        (Val #(interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
        (Val #le)) (Val #cfg))
    {{ (s : Loc), RET #(interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #s);
        ∃ γ : mvcc.api.MvccName, ⌜mvcc.api.mvccLeases γ = γl⌝ ∗
          mvcc.api.isMvcc (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #s) γ ∗
          mvcc.api.mvccState γ mvcc.api.mvccStart ∗ mvcc.api.mvccOpen γ ∗
          mvcc.api.mvccBackend γ 1 (mvcc.api.etcdStorage d) (Pk d.γB) ∗
          mvcc.api.hookIs (mvcc.api.etcdStorage d) f ∗
          mvcc.api.mvccReaders γ mvcc.api.mvccReaderN ∗
          (∃ rd : GoFunc, lease.rdOwn γl rd ∗ mvcc.api.mvccDeleter rd γ) ∗
          mvcc.api.backendRest d.γB d.P K d.be D ∗
          backend.rdTok d.γB d.P d.be ∗ backend.rdTok d.γB d.P d.be ∗
          lease.leaseOwn γl [] ∅ }} := by
  iintro %Φ ⟨#Hpkg, #Hbpkg, #Hsch, #Hzl, #Hhk, HPKP, Hreg, Hw1, Hw2, #Hsup, Hos, Hlrd, #Hle, Hro, Hlo⟩ HΦ
  ihave #Hsz := mvcc.keySized_at (GF := GF) d.P
  imod (mvcc.api.mvccApi_mvccImage_fresh_law_holds D hk hsch hfin) with #Him
  imod (mvcc.api.mvccApi_etcdStorage_open_law_holds d Pk K D mvcc.api.mvccStart.log
      mvcc.api.mvccStart.crev false hP hlp hcm) $$ [Hsz Him HPKP Hreg Hw1 Hw2 Hsup Hos]
    with ⟨Hsto, Hrest, Hrt1, Hrt2⟩
  · iframe Hsz Him HPKP Hreg Hw1 Hw2 Hsup Hos
  rw [← mvcc.api.etcdStorage_val d]
  haveI : ReceiptBoundLe GF (2 ^ 48) := ⟨hrb⟩
  -- (mvccfull's Freeze, 2026-11-10) the spec on any image, at the fresh one; the lessor's owner part
  -- (no lease) lent and given back
  iapply (mvcc.api.mvccApi_New_wp_proof lg le cfg (mvcc.api.etcdStorage d) (Pk d.γB) γl rd0
      mvcc.api.mvccStart false [] (DFrac.own 1) func.nil iprop(True) iprop(True) iprop(True)
      iprop(True) iprop(True))
    $$ [Hsto Hlrd Hro Hlo]
  · iframe Hpkg Hbpkg Hsch Hzl Hsto Hlrd Hle Hro Hlo
    isplitr
    · ipureintro; exact ⟨hcfg, .start, rfl⟩
    isplitr
    · ipureintro; intro it lid hl; rw [mvcc.api.pendItems_mvccStart] at hl; cases hl
    simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  inext
  iintro %s ⟨%γ, %Hγ, #Hkv, Hst, Hop, HB, Hrds, -, Hdel, Hlo, -, -⟩
  iapply HΦ
  iexists γ
  first | rw [mvcc.api.pendItems_mvccStart] | rw [show mvcc.pendItems [[], []] [] = ∅ from mvcc.api.pendItems_mvccStart]
  iframe Hkv Hst Hop HB Hrds Hdel Hrest Hrt1 Hrt2 Hlo
  isplitr
  · ipureintro; exact Hγ
  rw [mvcc.api.etcdStorage_hookIs]
  iexact Hhk

/-- **The consistent index's pre-commit hook over the real backend** (unit 7, 2026-10-13): on
the real backend's batch transaction, in the hook's window (`hookPre`), the consistent index's
`UnsafeSave` with the server's batch-lock resource (`batchLockInv γA (metaTM γ P)`: the stored
index's mirror, the meta keys as the client's half of the hook's own keys, the lock's token) is a
hook step (`hookStep`) and gives the resource back, the meta keys at what the commit persists.
For backend parameters whose hook's own keys are the consistent index's two (`ciKeys`: a real
instance's, `ciKeys_of`, for a hook's bound of at least 2). Its trust base: bbolt's contract,
the backend's and schema's, and the consistent index's (`verify.Verify`, `binary`). -/
theorem cindex_hook_backend [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (cl : Cluster) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams)
    (W Pk : IProp GF) (b t : Loc) (hP : ciKeys P) (st : backend.BSess) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      backend.isBackend γ P W Pk b ∗ backend.bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw) ∗ applyRegd γA ⊢
      {{ backend.batchLocked γ P b st ∗ batchLockInv γA (metaTMR cl γA.ph γ P) ∗ ⌜backend.hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : backend.BSess, backend.batchLocked γ P b st' ∗
          batchLockInv γA (metaTMR cl γA.ph γ P) ∗ ⌜backend.hookStep P st st'⌝ }} :=
  ci_hook_backend cl consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut
    backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket γA ci γ P W Pk b t hP st

/-- The backend's hook contract (`hookFnSpec`, what `NewHooks` wraps into the backend's
`hooksSpec`) of any hook function that runs the consistent index's `UnsafeSave` on the batch
transaction (etcd's `BackendHooks.OnPreCommitUnsafe` does, then saves the `confState` when it
is dirty: `storage/hooks.go`, not translated), the hooks' resource the server's batch-lock
resource. -/
theorem cindex_hookFnSpec [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (cl : Cluster) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams)
    (W Pk : IProp GF) (b t : Loc) (hP : ciKeys P) (f : GoFunc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      backend.isBackend γ P W Pk b ∗ backend.bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw) ∗ regdOrLink γA γ ∗
      □ (∀ (v : val) (Ψ : val → IProp GF),
          WP (App (Val (ci @!! go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"UnsafeSave"))
            (Val v)) {{ Ψ }} -∗
          WP (App (Val #f) (Val v)) {{ Ψ }}) ⊢
      backend.hookFnSpec γ P (batchLockInv γA (metaTMR cl γA.ph γ P)) b t f :=
  ci_hookFnSpec cl consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut
    backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket γA ci γ P W Pk b t hP f

/-- **The backend over the server's hooks** (unit 8, 2026-10-13): a backend whose `hooks` field
is the server's `BackendHooks` `bh` over the consistent index `ci` (`isBackendNH`: every fact of
`isBackend` but the hooks' contract; `isBackendHooks`: `NewBackendHooks`' result), the hooks'
resource the server's batch-lock resource, is `isBackend`: the hooks' contract is derived from
`BackendHooks.OnPreCommitUnsafe` (the consistent index's save, then the `confState`'s, a put
into `Meta`), by Löb induction. For backend parameters whose hook's own keys are the consistent
index's (`ciKeys`) and that let the hook save the `confState` (`hooksParams`: `Meta` a hook's
bucket, its `confState` key not a hook's own key, `hookMax ≥ 3`). Its trust base adds
`schema.MustUnsafeSaveConfStateToBackend` (its `json.Marshal`) to the consistent index's. -/
theorem backend_server_hooks [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (cl : Cluster) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames)
    (P : backend.BParams) (W : IProp GF) (b bh lgh : Loc) (hP : ciKeys P)
    (hH : storage.hooksParams P) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.isBackendNH γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) b (storage.hooksIface bh) ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw) ∗ regdOrLink γA γ ⊢
      backend.isBackend γ P W (batchLockInv γA (metaTMR cl γA.ph γ P)) b :=
  backend_server_hooks_of storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket cl γA ci γ P W b bh lgh hP hH

/-- **The apply thread's KV over the real backend, its batch lock the server's** (restated over
mvcc's API, R8, 2026-11-07): `server_kv_backend` at the batch lock of the apply protocol
(`batchLockInv γA (metaTM γB d.P)`); the backend's hooks are the server's by `backend_server_hooks`. -/
theorem server_kv_backend_hooks [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (lg : Loc) (le : GoInterface) (γA : ApplyNames)
    (cfg : go_etcd_io.etcd.server.v3.storage.mvcc.StoreConfig)
    (d : mvcc.KBReal) (hP : mvcc.bridgeParams d.P) (hlp : mvcc.leaseParams d.P) (hcm : d.cm = true)
    (K : backend.BNames → IProp GF) (D : backend.Data)
    (hk : ∀ k, backend.dget D mvcc.keyName k = none)
    (hsch : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes = none)
    (hfin : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes = none)
    (γl : GName) (f : GoFunc) (rd0 : GoFunc) (hcfg : mvcc.batchLimitOk cfg.CompactionBatchLimit')
    (hrb : receiptBound GF ≤ 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        zapLoggerOrNil lg ∗
        backend.plHookRO d.γB f ∗
        backend.newPostKP d.γB d.P (fun _ => mvcc.api.mvccW d.gx) (fun γB => batchLockInv γA (metaTM γB d.P)) K d.be D ∗
        mvcc.api.mvccWReg d.gx ∗ backend.wbTok d.γB ∗ backend.wbTok d.γB ∗
        □ (⧗ 1 ={⊤}=∗ backend.wbTok d.γB) ∗
        ([∗list] _x ∈ List.replicate (backend.rdStockN - 2) (), backend.bOpen d.γB backend.rdOpen) ∗
        lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗ lease.leaseOwn γl [] ∅ }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.NewStore)) (Val #lg))
        (Val #(interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
        (Val #le)) (Val #cfg))
    {{ (s : Loc), RET #s;
        ∃ γ : mvcc.api.MvccName, ⌜mvcc.api.mvccLeases γ = γl⌝ ∗
          mvcc.api.isMvcc (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.mvcc.store.ty) #s) γ ∗
          mvcc.api.mvccState γ mvcc.api.mvccStart ∗ mvcc.api.mvccOpen γ ∗
          mvcc.api.mvccBackend γ 1 (mvcc.api.etcdStorage d) (batchLockInv γA (metaTM d.γB d.P)) ∗
          mvcc.api.hookIs (mvcc.api.etcdStorage d) f ∗
          mvcc.api.mvccReaders γ mvcc.api.mvccReaderN ∗
          (∃ rd : GoFunc, lease.rdOwn γl rd ∗ mvcc.api.mvccDeleter rd γ) ∗
          mvcc.api.backendRest d.γB d.P K d.be D ∗
          backend.rdTok d.γB d.P d.be ∗ backend.rdTok d.γB d.P d.be ∗
          lease.leaseOwn γl [] ∅ }} :=
  server_kv_backend lg le cfg d hP hlp hcm (fun γB => batchLockInv γA (metaTM γB d.P)) K D hk hsch hfin
    γl f rd0 hcfg hrb

/-- **The lessor's contracts, of the real lessor** (unit 8, 2026-10-13): the lessor at `lp`
(`lease.lessorInv`) is the txn package's `isTxnLessor` (mvcc's `isLessor`, and `Lookup` for the
lease owner), from the proofs of its `GetLease`, `Attach`, `Detach`, `SetRangeDeleter` and
`Lookup`. -/
theorem lessor_txn_contract (lp : Loc) (γl : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lease.lessorInv lp γl ⊢
      txn.isTxnLessor (lease.lessorIface lp) γl :=
  lease.isTxnLessor_of_lessorInv lease.lessor.wp_GetLease lease.lessor.wp_Attach
    lease.lessor.wp_Detach lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lp γl

/-- **The server's lessor contract, of the real lessor** (unit 9, 2026-10-13): the lessor at `lp`
(`lease.lessorInv`, its configuration, its `expiredC` at the server's grant guard, D19n, the
lease-grant plan's D1) meets `lessorOk`: `ExpiredLeasesC` proved,
`Demote` proved (prove-ps2-lease, 2026-11-21), `Promote` proved (prove-ps2-promote, 2026-11-21),
under the bounds its sort needs. -/
theorem lessor_server_contract [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (hb : threadBound GF ≤ 2 ^ 30 - 1) (hr : receiptBound GF ≤ 2 ^ 48)
    (lp : Loc) (γl : GName) (γk : KVNames) (lg on : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lease.lessorInv lp γl ∗
      lease.lessorCfg lp ∗ lease.lessorExpiredC lp (srvGrantGuard lg on) ∗ lease.lessorRdPool γl ⊢
      lessorOk γk lg on (lease.lessorIface lp) :=
  lessorOk_of_lessorInv lease.lessor.wp_Promote lease.lessor.wp_Demote
    lease.lessor.wp_ExpiredLeasesC hb hr lp γl γk lg on

/-- **The apply package's lessor contract, of the real lessor** (unit 9, 2026-10-13): the lessor
at `lp` (`lease.lessorInv`, its configuration, its backend's contract for the `Lease` bucket,
`lease.lessorBackend`) meets `apply.isApplyLessor`'s `isTxnLessor`, `Grant`, `Checkpoint` and
(the lease-revoke plan, 2026-10-31) `Revoke` clauses, from their proofs: the store watchable, its
hook's facts, and the rest resource `RO` lending the store's right to the tracked buckets and the
lessor's half of `le.b` (given back at buckets agreeing with `rs.bk` off `lease`: 2026-11-02, the
backend-auth-split stage). (prove-ps2-newlessor5, 2026-11-21) The last premise, the token-free `Lookup`
triple, was `isApplyLessor`'s `Lookup` clause, which no proof used and none over the real code can give (the
code read-locks the lessor's `mu`, which the model bounds by reader slots); the clause is deleted, and the
premise kept unused so that this statement stays as it was (its conclusion loses exactly the conjunct the
premise restates). (#90 pg57 (2), ledger 2026-12-11 pg57) At the lessor's minimum TTL `mt`, its `minLeaseTTL` cell a
new premise. -/
theorem lessor_apply_contract [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (lp : Loc) (γ : mvcc.api.MvccName) (mt : w64) (Pk : mvcc.KBReal → IProp GF)
    (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RO : EtcdGrove.apply.RestM → IProp GF)
    (RW : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      EtcdGrove.apply.revokeLens lp BT RO ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp (mvcc.api.mvccLeases γ) ∗ lease.lessorCfg lp ∗
      -- (#90 pg57 (2)) the lessor's minimum TTL `mt`
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      □ (∀ B : mvcc.KBReal, BT B -∗ BT B ∗
        lease.lessorBackend lp (Pk B) #f (EtcdGrove.apply.bkWT B) (lease.lessorBeOn lp B.be)
          (EtcdGrove.apply.bkRT B) (backend.rbPart B.γB (· = mvcc.leaseName)) (fun _ _ _ => iprop(True))
          (backend.rtHeldBL B.γB B.P B.be)) ∗
      □ (∀ B : mvcc.KBReal, BT B -∗ RW -∗ BT B ∗ lease.lessorBeOn lp B.be ∗
        ∃ r, backend.rbPart B.γB (· = mvcc.leaseName) r ∗
          (∀ r', ⌜(r.lookup mvcc.leaseName).isSome → (r'.lookup mvcc.leaseName).isSome⌝ -∗
            lease.lessorBeOn lp B.be -∗ backend.rbPart B.γB (· = mvcc.leaseName) r' -∗ RW)) ∗
      □ (∀ id : w64,
        {{ True }} (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty
          @!! go!"Lookup")) (Val #id))
        {{ (l : Loc), RET #l; ⌜l = null⌝ ∨ EtcdGrove.apply.leaseIs l id }}) ⊢
      EtcdGrove.apply.isApplyLessor (lease.lessorIface lp) γ mt Pk f BT RO RW := by
  iintro ⟨H1, H2, H3, H4, H5, Hm, H6, H7, -⟩
  iapply (EtcdGrove.apply.isApplyLessor_of_lessorInv lease.lessor.wp_GetLease lease.lessor.wp_Attach
    lease.lessor.wp_Detach lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup
    lease.lessor.wp_GrantDomain lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_RevokeDomain
    lp γ mt Pk f BT RO RW) $$ [$H1 $H2 $H3 $H4 $H5 $Hm $H6 $H7]

/-- **The auth store's admin side as model steps, of the real store** (the auth plan's S4, its
apply part, 2026-10-24; `apply/AuthSteps.lean`): the store at `st` (`auth.authInv st R M`) has
`apply.isAuthSteps` with its write resource `auth.authWR st M P f T` and the admin side's share of
the token provider `auth.tpAdmin st M` (S5d), from S4's proofs of
`AuthEnable`, `AuthDisable`, `UserAdd`, `UserDelete`, `UserChangePassword`, `RoleAdd`, and S4b's of
`UserRevokeRole`, `RoleRevokePermission`, `RoleDelete`, S4c's of `UserGrantRole` and S4d's of
`RoleGrantPermission`. -/
theorem auth_apply_steps [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (st : Loc) (R : IProp GF) (M : auth.AuthMode) (P : IProp GF) (f : GoFunc)
    (T Wb : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ⊢
      EtcdGrove.apply.isAuthSteps (auth.authIface st) P f M
        iprop(auth.authWR st M P f T Wb ∗ auth.tpAdmin st M) Wb :=
  EtcdGrove.apply.isAuthSteps_of_authInv auth.authStore.wp_AuthEnable auth.authStore.wp_AuthDisable
    (auth.authStore.UserAdd.wp_proofSure auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.Logger.wp_Info)
    auth.authStore.wp_UserDelete auth.authStore.wp_UserChangePassword
    auth.authStore.wp_RoleAdd auth.authStore.wp_UserRevokeRole auth.authStore.wp_RoleRevokePermission
    auth.authStore.wp_RoleDelete auth.authStore.wp_UserGrantRole auth.authStore.wp_RoleGrantPermission
    st R M P f T Wb

/-- **The apply layer's admin requests perform the model's step** (`apply/AuthSteps.lean`):
`applierV3backend.X` from the backend's options' `isAuthSteps`, the admin side's authority and
the store's write resource. -/
theorem apply_AuthEnable_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.AuthEnable.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.AuthEnable.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_AuthDisable_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.AuthDisable.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.AuthDisable.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_UserAdd_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserAdd.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserAdd.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_UserDelete_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserDelete.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserDelete.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_UserChangePassword_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserChangePassword.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserChangePassword.wp_proofStep
    EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_RoleAdd_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleAdd.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleAdd.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_UserGrantRole_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserGrantRole.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserGrantRole.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_RoleGrantPermission_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleGrantPermission.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleGrantPermission.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_UserRevokeRole_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserRevokeRole.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserRevokeRole.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_RoleRevokePermission_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleRevokePermission.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleRevokePermission.wp_proofStep
    EtcdGrove.apply.applierV3backend.wp_newHeader

theorem apply_RoleDelete_step [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleDelete.stepSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleDelete.wp_proofStep EtcdGrove.apply.applierV3backend.wp_newHeader

/-- **The admin requests in the mode `on γa`, from the receipts' budget**
(the auth plan's E2l, `apply/AuthFuel.lean`): the step's premises from the admin side's fuel and
one receipt of the apply thread's, the fuel given back with the step's result. -/
theorem apply_UserAdd_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserAdd.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserAdd.wp_fuel apply_UserAdd_step

theorem apply_RoleAdd_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleAdd.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleAdd.wp_fuel apply_RoleAdd_step

theorem apply_UserGrantRole_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserGrantRole.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserGrantRole.wp_fuel apply_UserGrantRole_step

theorem apply_RoleGrantPermission_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleGrantPermission.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleGrantPermission.wp_fuel apply_RoleGrantPermission_step

theorem apply_AuthEnable_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.AuthEnable.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.AuthEnable.wp_fuel apply_AuthEnable_step

theorem apply_UserDelete_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserDelete.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserDelete.wp_fuel apply_UserDelete_step

theorem apply_UserChangePassword_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserChangePassword.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserChangePassword.wp_fuel apply_UserChangePassword_step

theorem apply_UserRevokeRole_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserRevokeRole.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserRevokeRole.wp_fuel apply_UserRevokeRole_step

theorem apply_RoleRevokePermission_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleRevokePermission.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleRevokePermission.wp_fuel apply_RoleRevokePermission_step

theorem apply_RoleDelete_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleDelete.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleDelete.wp_fuel apply_RoleDelete_step

theorem apply_AuthDisable_fuel [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.AuthDisable.fuelSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.AuthDisable.wp_fuel apply_AuthDisable_step

end backend

#print axioms Perennial.EtcdGrove.lessor_server_contract
#print axioms Perennial.EtcdGrove.lessor_apply_contract
#print axioms Perennial.EtcdGrove.auth_apply_steps
#print axioms Perennial.EtcdGrove.apply_AuthEnable_step
#print axioms Perennial.EtcdGrove.apply_AuthDisable_step
#print axioms Perennial.EtcdGrove.apply_UserAdd_step
#print axioms Perennial.EtcdGrove.apply_UserDelete_step
#print axioms Perennial.EtcdGrove.apply_UserChangePassword_step
#print axioms Perennial.EtcdGrove.apply_RoleAdd_step
#print axioms Perennial.EtcdGrove.apply_UserGrantRole_step
#print axioms Perennial.EtcdGrove.apply_RoleGrantPermission_step
#print axioms Perennial.EtcdGrove.apply_UserRevokeRole_step
#print axioms Perennial.EtcdGrove.apply_RoleRevokePermission_step
#print axioms Perennial.EtcdGrove.apply_RoleDelete_step
#print axioms Perennial.EtcdGrove.apply_UserAdd_fuel
#print axioms Perennial.EtcdGrove.apply_RoleAdd_fuel
#print axioms Perennial.EtcdGrove.apply_UserGrantRole_fuel
#print axioms Perennial.EtcdGrove.apply_RoleGrantPermission_fuel
#print axioms Perennial.EtcdGrove.apply_AuthEnable_fuel
#print axioms Perennial.EtcdGrove.apply_UserDelete_fuel
#print axioms Perennial.EtcdGrove.apply_UserChangePassword_fuel
#print axioms Perennial.EtcdGrove.apply_UserRevokeRole_fuel
#print axioms Perennial.EtcdGrove.apply_RoleRevokePermission_fuel
#print axioms Perennial.EtcdGrove.apply_RoleDelete_fuel
#print axioms Perennial.EtcdGrove.apply_AuthDisable_fuel
#print axioms Perennial.EtcdGrove.lessor_txn_contract
#print axioms Perennial.EtcdGrove.server_kv_backend
#print axioms Perennial.EtcdGrove.server_kv_watchable
#print axioms Perennial.EtcdGrove.new_storage_contract

section latest
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The apply thread's permission check at the latest state** (the auth plan's E2r,
`auth/Latest.lean`): with the admin side's authority `hs` and its halves of the flag and the
cache tied to the latest state (`latestTie`), `isOpPermitted`'s verdict is the latest state's
(`permVerdictL`), every callee linked. -/
theorem auth_op_permitted_latest [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.isOpPermitted.specL (GF := GF) (hG := hG) :=
  auth.authStore.isOpPermitted.wp_proofLatest auth.authStore.IsAuthEnabled.wp_proofLatest
    auth.authStore.wp_Revision zap.wp_Uint64 zap.wp_ByteString zap.wp_Error zap.Logger.wp_Warn
    zap.wp_String zap.Logger.wp_Error auth.wp_hasRootRole auth.authStore.lockedReadTx.wp_proofLatest
    (auth.authStore.isRangeOpPermitted.wp_proofLatest zap.wp_String zap.Logger.wp_Error
      auth.wp_checkKeyInterval auth.wp_checkKeyPoint)

/-- **`IsPutPermitted`, `IsRangePermitted`, `IsDeleteRangePermitted` on the apply thread at the
latest state** (the auth plan's E2r): the verdict of their one permission at the latest state
(`permVerdictL`; in `kvGranted`'s form for every request, `auth.permVerdictL_granted`). -/
theorem auth_put_permitted_latest [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.IsPutPermitted.specL (GF := GF) (hG := hG) :=
  auth.authStore.IsPutPermitted.wp_proofLatest auth_op_permitted_latest

theorem auth_range_permitted_latest [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.IsRangePermitted.specL (GF := GF) (hG := hG) :=
  auth.authStore.IsRangePermitted.wp_proofLatest auth_op_permitted_latest

theorem auth_delete_range_permitted_latest [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.IsDeleteRangePermitted.specL (GF := GF) (hG := hG) :=
  auth.authStore.IsDeleteRangePermitted.wp_proofLatest auth_op_permitted_latest

end latest

#print axioms Perennial.EtcdGrove.auth_op_permitted_latest
#print axioms Perennial.EtcdGrove.auth_put_permitted_latest
#print axioms Perennial.EtcdGrove.auth_range_permitted_latest
#print axioms Perennial.EtcdGrove.auth_delete_range_permitted_latest

section readLb
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The store's locked read transaction no older than a published index** (the auth plan's E3g,
`auth/ReadLb.lean`): a reader holding a lower bound `i` of the history's published index
(`authPubLbM`) gets a read transaction at a state recorded at an index at least `i`, over the
backend's read contract's lower-bound clause. -/
theorem auth_locked_read_tx_lb :
    auth.authStore.lockedReadTx.specLb (GF := GF) (hG := hG) :=
  auth.authStore.lockedReadTx.wp_proofLb

/-- **The store's fields read no older than a published index** (the auth plan's E3h,
`auth/Fresh.lean`, `auth/FreshCheck.lean`): with a reader's lower bound `n`, the revision and the
flag are a state's no older than `n` (the store's freshness, `revFresh`), and the permission checks'
verdicts are at states no older than `n` (`permVerdictFrom`). -/
theorem auth_revision_lb : auth.authStore.Revision.specLb (GF := GF) :=
  auth.authStore.Revision.wp_proofLb

theorem auth_enabled_lb : auth.authStore.IsAuthEnabled.specLb (GF := GF) :=
  auth.authStore.IsAuthEnabled.wp_proofLb

theorem auth_range_op_permitted_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : auth.authStore.isRangeOpPermitted.specLb (GF := GF) :=
  auth.authStore.isRangeOpPermitted.wp_proofLb zap.wp_String zap.Logger.wp_Error
    auth.wp_checkKeyInterval auth.wp_checkKeyPoint

theorem auth_op_permitted_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : auth.authStore.isOpPermitted.specLb (GF := GF) :=
  auth.authStore.isOpPermitted.wp_lb auth_enabled_lb auth_revision_lb zap.wp_Uint64
    zap.wp_ByteString zap.wp_Error zap.Logger.wp_Warn zap.wp_String zap.Logger.wp_Error
    auth.wp_hasRootRole auth.authStore.lockedReadTx.wp_proofLb auth_range_op_permitted_lb

/-- **The read wrappers no older than a reader's lower bound** (the auth plan's E3j,
`auth/FreshWrap.lean`): `IsRangePermitted` (the read path's check), `IsPutPermitted`,
`IsDeleteRangePermitted` over `isOpPermitted.specLb`, every callee linked. -/
theorem auth_range_permitted_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : auth.authStore.IsRangePermitted.specLb (GF := GF) :=
  auth.authStore.IsRangePermitted.wp_proofLb auth_op_permitted_lb

theorem auth_put_permitted_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : auth.authStore.IsPutPermitted.specLb (GF := GF) :=
  auth.authStore.IsPutPermitted.wp_proofLb auth_op_permitted_lb

theorem auth_delete_range_permitted_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : auth.authStore.IsDeleteRangePermitted.specLb (GF := GF) :=
  auth.authStore.IsDeleteRangePermitted.wp_proofLb auth_op_permitted_lb

/-- **`IsAdminPermitted` no older than a reader's lower bound** (the lease-src plan,
`auth/FreshAdmin.lean`): the lease checks' admin check, every callee linked. -/
theorem auth_admin_permitted_lb : auth.authStore.IsAdminPermitted.specLb (GF := GF) (hG := hG) :=
  auth.authStore.IsAdminPermitted.wp_lb auth_enabled_lb auth_locked_read_tx_lb auth.wp_hasRootRole

/-- **The guards' store calls no older than a reader's lower bound** (auth-guard-completeness G1,
`auth/FreshAdmin.lean`; since perheap C1a the one `AuthInfoFromCtx.spec`): `AuthInfoFromCtx` with why it gave no principal
(no token, or auth disabled at a state no older than the bound) or an error (a token the context
carries), and `IsAdminPermitted` of a `nil` auth info or not with its refusal half, every callee
linked. -/
theorem auth_ctx_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : auth.authStore.AuthInfoFromCtx.spec (GF := GF) (hG := hG) :=
  auth.authStore.wp_AuthInfoFromCtx

theorem auth_op_permitted_lbR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : auth.authStore.isOpPermitted.specLbR (GF := GF) :=
  auth.authStore.isOpPermitted.wp_proofLbR auth_enabled_lb auth_revision_lb zap.wp_Uint64
    zap.wp_ByteString zap.wp_Error zap.Logger.wp_Warn zap.wp_String zap.Logger.wp_Error
    auth.wp_hasRootRole auth.authStore.lockedReadTx.wp_proofLb auth_range_op_permitted_lb

theorem auth_range_permitted_lbR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : auth.authStore.IsRangePermitted.specLbR (GF := GF) :=
  auth.authStore.IsRangePermitted.wp_proofLbR auth_op_permitted_lbR

theorem auth_admin_permitted_lbO :
    auth.authStore.IsAdminPermitted.specLbO (GF := GF) (hG := hG) :=
  auth.authStore.IsAdminPermitted.wp_proofLbO auth_enabled_lb auth_locked_read_tx_lb auth.wp_hasRootRole

end readLb

#print axioms Perennial.EtcdGrove.auth_locked_read_tx_lb
#print axioms Perennial.EtcdGrove.auth_revision_lb
#print axioms Perennial.EtcdGrove.auth_enabled_lb
#print axioms Perennial.EtcdGrove.auth_range_op_permitted_lb
#print axioms Perennial.EtcdGrove.auth_op_permitted_lb
#print axioms Perennial.EtcdGrove.auth_range_permitted_lb
#print axioms Perennial.EtcdGrove.auth_put_permitted_lb
#print axioms Perennial.EtcdGrove.auth_delete_range_permitted_lb
#print axioms Perennial.EtcdGrove.auth_admin_permitted_lb
#print axioms Perennial.EtcdGrove.auth_ctx_lb
#print axioms Perennial.EtcdGrove.auth_admin_permitted_lbO
#print axioms Perennial.EtcdGrove.auth_op_permitted_lbR
#print axioms Perennial.EtcdGrove.auth_range_permitted_lbR

section latestApply
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **`IsAdminPermitted` on the apply thread at the latest state** (the auth plan's E2s,
`auth/LatestAdmin.lean`): exact both ways (`adminVerdictL`), every callee linked. -/
theorem auth_admin_permitted_latest :
    auth.authStore.IsAdminPermitted.specL (GF := GF) (hG := hG) :=
  auth.authStore.IsAdminPermitted.wp_proofLatest auth.authStore.IsAuthEnabled.wp_proofLatest
    auth.authStore.lockedReadTx.wp_proofLatest auth.wp_hasRootRole

/-- **The real store's checks at the latest state, as the apply package states them** (the auth
plan's E2s, `apply/AuthLatest.lean`): `isAuthStoreL` of the store's interface, with the reader
resource `authRd` and the apply thread's `latestResC` (with its write token on the backend names
`γc`; the auth-on snapshot plan's Prove step, 2026-11-03, the user's approval). -/
theorem apply_auth_store_latest [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (st : Loc) (R : IProp GF) (M : auth.AuthMode) (γc : auth.AuthBkNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ⊢
      EtcdGrove.apply.isAuthStoreL (auth.authIface st) (auth.authRd st R M) M
        (auth.latestResC st M γc) :=
  EtcdGrove.apply.isAuthStoreL_of_authInv auth_put_permitted_latest auth_range_permitted_latest
    auth_delete_range_permitted_latest auth_admin_permitted_latest st R M γc

/-- **The auth applier's KV methods on the apply thread** (the auth plan's E2s,
`apply/AuthApplyLatest*.lean`): the outcome decided at the latest state, a rejection with a checked
permission refused there or the inner chain's outcome with every checked permission granted
(`authOutL`; for `Put` and `Txn` with the lessor finding no lease). -/
theorem apply_range_latest :
    EtcdGrove.apply.authApplierV3.Range.specL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.authApplierV3.Range.wp_proofLatest

theorem apply_delete_range_latest :
    EtcdGrove.apply.authApplierV3.DeleteRange.specL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.authApplierV3.DeleteRange.wp_proofLatest

theorem apply_check_lease_puts_latest :
    EtcdGrove.apply.checkLeasePuts.specL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.checkLeasePuts.wp_proofLatest
    (EtcdGrove.apply.checkLeasePutsKeys.wp_proofLatest EtcdGrove.lease.Lease.Keys.wp_proof)

theorem apply_check_put_latest :
    EtcdGrove.apply.checkPutAuth.specL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.checkPutAuth.wp_proofLatest apply_check_lease_puts_latest

theorem apply_put_latest :
    EtcdGrove.apply.authApplierV3.Put.specL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.authApplierV3.Put.wp_proofLatest apply_check_put_latest

theorem apply_txn_latest :
    EtcdGrove.apply.authApplierV3.Txn.specL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.authApplierV3.Txn.wp_proofLatest
    (EtcdGrove.apply.CheckTxnAuth.wp_proofLatest
      (EtcdGrove.apply.checkTxnPermission.wp_proofLatest apply_check_put_latest))

/-- **The auth applier's `LeaseRevoke` on the apply thread** (auth-lease S2,
`apply/AuthApplyLatestRevoke.lean`): the outcome decided at the latest state for the lease. -/
theorem apply_lease_revoke_latest :
    EtcdGrove.apply.authApplierV3.LeaseRevoke.specL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.authApplierV3.LeaseRevoke.wp_latest apply_check_lease_puts_latest

/-- **The admin operations keep the apply thread's tie** (the auth plan's E2s, `auth/LatestTie.lean`):
each operation's spec with the admin side's halves of the flag and the cache exposed
(`authWRx`), carried from the latest state before to the latest state after (`tieStep`), every
callee linked. -/
theorem auth_auth_enable_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.AuthEnable.specT (GF := GF) (hG := hG) :=
  auth.authStore.AuthEnable.wp_tie auth.authStore.wp_refreshRangePermCache auth.authStore.wp_setRevision auth.wp_hasRootRole zap.Logger.wp_Info

theorem auth_auth_disable_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.AuthDisable.specT (GF := GF) (hG := hG) :=
  auth.authStore.AuthDisable.wp_tie auth.authStore.wp_commitRevision zap.Logger.wp_Info

theorem auth_user_add_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.UserAdd.specT (GF := GF) (hG := hG) :=
  auth.authStore.UserAdd.wp_proofTie auth.authStore.wp_commitRevision auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String zap.Logger.wp_Info

theorem auth_user_delete_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.UserDelete.specT (GF := GF) (hG := hG) :=
  auth.authStore.UserDelete.wp_tie auth.authStore.wp_commitRevision auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error zap.Logger.wp_Info

theorem auth_user_change_password_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.UserChangePassword.specT (GF := GF) (hG := hG) :=
  auth.authStore.UserChangePassword.wp_proofTie auth.authStore.wp_commitRevision auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String zap.wp_Strings zap.Logger.wp_Info

theorem auth_user_grant_role_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.UserGrantRole.specT (GF := GF) (hG := hG) :=
  auth.authStore.UserGrantRole.wp_tie auth.authStore.wp_commitRevision auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Warn zap.Logger.wp_Info

theorem auth_user_revoke_role_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.UserRevokeRole.specT (GF := GF) (hG := hG) :=
  auth.authStore.UserRevokeRole.wp_tie auth.authStore.wp_commitRevision auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error zap.Logger.wp_Info

theorem auth_role_add_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.RoleAdd.specT (GF := GF) (hG := hG) :=
  auth.authStore.RoleAdd.wp_tie auth.authStore.wp_commitRevision zap.wp_String zap.Logger.wp_Info

theorem auth_role_delete_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.RoleDelete.specT (GF := GF) (hG := hG) :=
  auth.authStore.RoleDelete.wp_tie auth.authStore.wp_commitRevision auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Error zap.Logger.wp_Info

theorem auth_role_grant_permission_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.RoleGrantPermission.specT (GF := GF) (hG := hG) :=
  auth.authStore.RoleGrantPermission.wp_tie auth.authStore.wp_commitRevision auth.authStore.wp_refreshRangePermCache auth.wp_isValidPermissionRange zap.wp_String zap.wp_ByteString zap.Logger.wp_Info

theorem auth_role_revoke_permission_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.RoleRevokePermission.specT (GF := GF) (hG := hG) :=
  auth.authStore.RoleRevokePermission.wp_tie auth.authStore.wp_commitRevision auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Info


/-- The auth store's contracts the auth queries rest on (#102 item 5). -/
theorem apply_auth_query_laws [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.authQueryLaws (GF := GF) (hG := hG) :=
  ⟨auth.authStore.wp_UserGet, auth.authStore.wp_UserList, auth.authStore.wp_RoleGet, auth.authStore.wp_RoleList, auth.authStore.wp_HasRole,
    auth.authStore.IsAuthEnabled.wp_proofLatest, auth.authStore.wp_Revision⟩

/-- **The real store's five `SetUp` admin steps with the tie** (the auth plan's E2v,
`apply/AuthStepsX.lean`): `isAuthStepsX` with the halves tied to the history (`auth.tieRes`),
from E2s's tie-keeping specs. -/
theorem apply_auth_steps_tie [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (st : Loc) (R : IProp GF) (M : auth.AuthMode) (P : IProp GF) (f : GoFunc)
    (T Wb : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ⊢
      EtcdGrove.apply.isAuthStepsX (auth.authIface st) P f M (auth.tieRes st M)
        iprop(auth.authWB st M P f T Wb ∗ auth.tpAdmin st M) Wb (auth.authRd st R M) :=
  EtcdGrove.apply.isAuthStepsX_of_authInvT
    (auth.authStore.AuthEnable.wp_tieB auth.authStore.wp_refreshRangePermCache
      auth.authStore.wp_setRevision auth.wp_hasRootRole zap.Logger.wp_Info)
    (auth.authStore.UserAdd.wp_tieSureB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.Logger.wp_Info)
    (auth.authStore.RoleAdd.wp_tieB auth.authStore.wp_commitRevision zap.wp_String
      zap.Logger.wp_Info)
    (auth.authStore.UserGrantRole.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Warn
      zap.Logger.wp_Info)
    (auth.authStore.RoleGrantPermission.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.wp_isValidPermissionRange zap.wp_String
      zap.wp_ByteString zap.Logger.wp_Info)
    (auth.authStore.Authenticate.wp_tieB auth.authStore.wp_IsAuthEnabled auth.authStore.wp_Revision
      auth.wp_redactToken zap.wp_String zap.Logger.wp_Check zapcore.CheckedEntry.wp_Write)
    (auth.authStore.AuthDisable.wp_tieB auth.authStore.wp_commitRevision zap.Logger.wp_Info)
    (auth.authStore.UserDelete.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error
      zap.Logger.wp_Info)
    (auth.authStore.UserChangePassword.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.wp_Strings zap.Logger.wp_Info)
    (auth.authStore.UserRevokeRole.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error
      zap.Logger.wp_Info)
    (auth.authStore.RoleDelete.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Error zap.Logger.wp_Info)
    (auth.authStore.RoleRevokePermission.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Info)
    apply_auth_query_laws
    st R M P f T Wb

theorem apply_UserAdd_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserAdd.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserAdd.wp_fuelX
    (EtcdGrove.apply.applierV3backend.UserAdd.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_RoleAdd_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleAdd.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleAdd.wp_fuelX
    (EtcdGrove.apply.applierV3backend.RoleAdd.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_UserGrantRole_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserGrantRole.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserGrantRole.wp_fuelX
    (EtcdGrove.apply.applierV3backend.UserGrantRole.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_RoleGrantPermission_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleGrantPermission.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleGrantPermission.wp_fuelX
    (EtcdGrove.apply.applierV3backend.RoleGrantPermission.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_AuthEnable_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.AuthEnable.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.AuthEnable.wp_fuelX
    (EtcdGrove.apply.applierV3backend.AuthEnable.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_AuthDisable_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.AuthDisable.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.AuthDisable.wp_fuelX
    (EtcdGrove.apply.applierV3backend.AuthDisable.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_UserDelete_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserDelete.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserDelete.wp_fuelX
    (EtcdGrove.apply.applierV3backend.UserDelete.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_UserChangePassword_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserChangePassword.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserChangePassword.wp_fuelX
    (EtcdGrove.apply.applierV3backend.UserChangePassword.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_UserRevokeRole_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.UserRevokeRole.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.UserRevokeRole.wp_fuelX
    (EtcdGrove.apply.applierV3backend.UserRevokeRole.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_RoleDelete_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleDelete.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleDelete.wp_fuelX
    (EtcdGrove.apply.applierV3backend.RoleDelete.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

theorem apply_RoleRevokePermission_fuelX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.RoleRevokePermission.fuelSpecX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.RoleRevokePermission.wp_fuelX
    (EtcdGrove.apply.applierV3backend.RoleRevokePermission.wp_proofStepX EtcdGrove.apply.applierV3backend.wp_newHeader)

/-- **The backend applier's `Authenticate` with auth on** (C1's A2, `apply/AuthStepsX.lean`). -/
theorem apply_Authenticate_specX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.applierV3backend.Authenticate.specX (GF := GF) (hG := hG) :=
  EtcdGrove.apply.applierV3backend.Authenticate.wp_proofSpecX context.wp_WithValue
    EtcdGrove.apply.applierV3backend.wp_newHeader

/-- **The backend applier's admin triples carrying the history's resource `X`** (the auth plan's
E2v, `apply/AdminChain.lean`): the authority with its fuel and `X` (the tie, `auth.tieRes`, for
the real store) through the five `SetUp` admin requests. -/
theorem apply_admin_backendX [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (E : EtcdGrove.apply.AEnv GF) (X : List auth.AuthState → IProp GF)
    (W : IProp GF) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      EtcdGrove.apply.backendIs E Ch p ∗ EtcdGrove.apply.backendAuthStepsX E p X W ⊢
      EtcdGrove.apply.applierAdmin E .backend
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend.ty) #p) W
        (fun γa h => iprop(auth.authOwnFu γa h ∗ X h)) :=
  EtcdGrove.apply.applierAdmin_backendX apply_UserAdd_fuelX apply_RoleAdd_fuelX apply_UserGrantRole_fuelX
    apply_RoleGrantPermission_fuelX apply_AuthEnable_fuelX apply_AuthDisable_fuelX apply_UserDelete_fuelX apply_UserChangePassword_fuelX apply_UserRevokeRole_fuelX apply_RoleDelete_fuelX apply_RoleRevokePermission_fuelX
    apply_Authenticate_specX E X W p

end latestApply

#print axioms Perennial.EtcdGrove.apply_auth_steps_tie
#print axioms Perennial.EtcdGrove.apply_admin_backendX
#print axioms Perennial.EtcdGrove.auth_admin_permitted_latest
#print axioms Perennial.EtcdGrove.apply_auth_store_latest
#print axioms Perennial.EtcdGrove.apply_range_latest
#print axioms Perennial.EtcdGrove.apply_delete_range_latest
#print axioms Perennial.EtcdGrove.apply_put_latest
#print axioms Perennial.EtcdGrove.apply_txn_latest
#print axioms Perennial.EtcdGrove.apply_lease_revoke_latest
#print axioms Perennial.EtcdGrove.auth_auth_enable_tie
#print axioms Perennial.EtcdGrove.auth_auth_disable_tie
#print axioms Perennial.EtcdGrove.auth_user_add_tie
#print axioms Perennial.EtcdGrove.auth_user_delete_tie
#print axioms Perennial.EtcdGrove.auth_user_change_password_tie
#print axioms Perennial.EtcdGrove.auth_user_grant_role_tie
#print axioms Perennial.EtcdGrove.auth_user_revoke_role_tie
#print axioms Perennial.EtcdGrove.auth_role_add_tie
#print axioms Perennial.EtcdGrove.auth_role_delete_tie
#print axioms Perennial.EtcdGrove.auth_role_grant_permission_tie
#print axioms Perennial.EtcdGrove.auth_role_revoke_permission_tie

section userAddSure
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **`UserAdd` of a request whose password choice cannot fail** (the auth plan's E2u,
`auth/authStore__UserAdd_sure.lean`): no `ErrNoPasswordUser`, the outcome the step's alone, every
callee linked (`selectPassword`'s boundary says a base64 encoding decodes without an error). -/
theorem auth_user_add_sure [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.UserAdd.specSure (GF := GF) (hG := hG) :=
  auth.authStore.UserAdd.wp_proofSure auth.authStore.wp_commitRevision
    auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
    zap.Logger.wp_Info

end userAddSure

#print axioms Perennial.EtcdGrove.auth_user_add_sure

section kvLatest
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **`UserAdd` keeping the tie, of a request whose password choice cannot fail** (the auth plan's
E2y, `auth/authStore__UserAdd_tieSure.lean`): E2s's `specT` and E2u's `specSure` in one triple,
every callee linked. -/
theorem auth_user_add_tie_sure [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    auth.authStore.UserAdd.specTSure (GF := GF) (hG := hG) :=
  auth.authStore.UserAdd.wp_tieSure auth.authStore.wp_commitRevision
    auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
    zap.Logger.wp_Info

/-- **The auth applier's KV triples at the latest state** (the auth plan's E2y,
`apply/DispatchKVL.lean`): `applierKVL` of the auth applier, from its methods' latest-state
specs, over its store at the latest state (auth-lease S2: until then also the lessor finding no lease). -/
theorem apply_applier_kv_latest (E : EtcdGrove.apply.AEnv GF) (ci : EtcdGrove.apply.Chain)
    (inner : GoInterface) (p : Loc) (L : List auth.AuthState → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      EtcdGrove.apply.authIs E p inner ∗ EtcdGrove.apply.authIsL E p L ∗
      EtcdGrove.apply.applierSpec E Ch ci inner ⊢
      EtcdGrove.apply.applierKVL E Ch (.auth E.authOn ci) ci
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.authApplierV3.ty) #p) L :=
  EtcdGrove.apply.applierKVL_auth apply_range_latest apply_delete_range_latest apply_put_latest
    apply_txn_latest apply_lease_revoke_latest E ci inner p L

/-- **The server's uber-applier's KV triples at the latest state, from its construction** (the
auth plan's E3k, `UberOn.lean`), every callee linked: over the server's store at the latest state
(`srvStoreLatest`) (until auth-lease S3c, 2026-11-15, also its lessor finding no lease, `srvLessorNil`). -/
theorem server_uber_kvl (s : Loc) (ua : GoInterface) (E : EtcdGrove.apply.AEnv GF)
    (L : List auth.AuthState → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      srvUberBase s ua E Ch ∗ srvStoreLatest s E L ⊢
      EtcdGrove.apply.uberKVL ua E Ch (.quota .backend) L :=
  srv_uberKVL apply_range_latest apply_delete_range_latest apply_put_latest apply_txn_latest
    apply_lease_revoke_latest s ua E L

/-- **The same with auth on, the store's fact from the construction** (the auth plan's E3l,
`UberOn.lean`): `srvStoreLatest` discharged by the built part's store fact (of the store's
invariant), at the family `auth.latestResC stl (.on γa) γc` of the store the server's `authStore`
field holds (at any backend's names `γc`) (until auth-lease S3c also the lessor finding no lease). -/
theorem server_uber_kvl_on (s : Loc) (ua : GoInterface) (E : EtcdGrove.apply.AEnv GF)
    (γa : auth.AuthNames) (hM : E.authMode = .on γa) (γc : auth.AuthBkNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      srvUberBase s ua E Ch ⊢
      ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        EtcdGrove.apply.uberKVL ua E Ch (.quota .backend) (auth.latestResC stl (.on γa) γc) :=
  srv_uberKVL_on apply_range_latest apply_delete_range_latest apply_put_latest apply_txn_latest
    apply_lease_revoke_latest s ua E γa hM γc

/-- **The server's uber-applier's admin triples at the latest state, with auth on** (the auth
plan's E3n, `UberOn.lean`), every callee linked: of the built part's store fact and the apply
thread's auth row, at the admin steps' resource `adminWC` (blocker 1's row; at the current
backend's names `γc` since the auth-on snapshot plan's Prove step). -/
theorem server_uber_auth_steps_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s : Loc) (ua : GoInterface) (E : EtcdGrove.apply.AEnv GF)
    (γa : auth.AuthNames) (st : auth.AuthState) (hM : E.authMode = .on γa) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      srvUberBase s ua E (srvApi.srvChan γA lw) ∗ srvAuthApplyResB s E st ⊢
      srvAuthApplyResB s E st ∗ ∃ (stl bel : Loc) (γc : auth.AuthBkNames) (Pk Wb : IProp GF),
        ⌜E.Pk = fun _ => Pk⌝ ∗
        srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        EtcdGrove.apply.uberAuthStepsL ua E (srvApi.srvChan γA lw) (adminWC stl bel γa Pk E.f γc Wb)
          (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
          (auth.latestResC stl (.on γa) γc) E.adminGate :=
  srv_uberAuthStepsL_on apply_UserAdd_fuelX apply_RoleAdd_fuelX apply_UserGrantRole_fuelX
    apply_RoleGrantPermission_fuelX apply_AuthEnable_fuelX apply_AuthDisable_fuelX apply_UserDelete_fuelX apply_UserChangePassword_fuelX apply_UserRevokeRole_fuelX apply_RoleDelete_fuelX apply_RoleRevokePermission_fuelX
    apply_Authenticate_specX
    (EtcdGrove.apply.authApplierV3.Apply.wp_proofLatest Perennial.EtcdGrove.apply.wp_needAdminPermission)
    Perennial.EtcdGrove.apply.applierV3backend.wp_Apply s ua E γa st hM

/-- **`dispatch` on a KV request, the verdict at the latest state** (the auth plan's E2y,
`apply/DispatchKVL.lean`), every callee linked. -/
theorem apply_dispatch_kv_latest [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.uberApplier.dispatch.kvSpecL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.uberApplier.dispatch.wp_kvL Perennial.EtcdGrove.apply.errors.wp_Is
    Perennial.EtcdGrove.txn.wp_ApplySecObserve Perennial.EtcdGrove.txn.wp_WarnOfExpensiveRequest
    Perennial.EtcdGrove.txn.wp_WarnOfFailedRequest
    EtcdGrove.apply.warnLend_law_holds

/-- **The uber-applier's `Apply` on a KV request with no alarm set, the verdict at the latest state
for the request's principal** (the auth plan's E2y, `apply/ApplyKVL.lean`). -/
theorem apply_uber_apply_kv_latest [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.uberApplier.Apply.kvSpecL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.uberApplier.Apply.wp_kvL apply_dispatch_kv_latest

/-- **`apply.Apply` on a KV entry with no alarm set, the verdict at the latest state for the
request's principal** (the auth plan's E2y, `apply/ApplyFnKVL.lean`): the hypothesis of
`kv_applied_out_on` through `outcomeOn_of_kvOutL`. -/
theorem apply_apply_kv_latest :
    EtcdGrove.apply.Apply.kvSpecL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.Apply.wp_kvL Perennial.EtcdGrove.apply.wp_Apply

end kvLatest

/-- **The apply thread's KV outcome is the mode-`on` model's** (the auth plan's E2v/E2y,
`KVOutcomeOn.lean`): the dispatched verdict at the latest state (`kvOutL`, `apply_apply_kv_latest`)
gives E2t's `outcomeOn`, for a KV request of the auth-on log at the start chain with auth on and no alarm
(auth-lease S3a2: a leased put or transaction too, at the widest lease mode, its outcome lease-exact at the
model's table) (a transaction's verdict on its own permissions a theorem since E3e, `txnVerdictOwn_of`;
since N1b-4 for every range end). -/
theorem kv_outcome_on_latest [GooseExts] (c₀ : w64) (s : OnState)
    (m : EntryModel) (rq : EtcdGrove.apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : EtcdGrove.apply.irrDecode m.data = some rq) (hv : uint.Z c₀ < uint.Z m.index)
    (hna : EtcdGrove.apply.needAdminPermission rq = false)
    (hk : EtcdGrove.apply.isKVKind (EtcdGrove.apply.dispatchKind rq) = true)
    (hp : plainReqL .revocable rq)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some s.1)
    (oc : EtcdGrove.apply.Outcome)
    (h : EtcdGrove.apply.kvOutL (.on γa) hs (auth.authInfoM (EtcdGrove.apply.principalOf rq))
      (.quota .backend) rq s.2.1 oc)
    (hex : plainCover rq ∨ EtcdGrove.apply.leaseExactL s.2.2.ids rq s.2.1 oc) :
    outcomeOn c₀ (EtcdGrove.apply.alarmChain true false false) s m (s.1, oc.logAfter s.2.1, s.2.2) :=
  outcomeOn_of_kvOutLL .revocable c₀ s m rq ht hd hdec hv hna hk hp γa hs hl oc h hex

#print axioms Perennial.EtcdGrove.auth_user_add_tie_sure
#print axioms Perennial.EtcdGrove.apply_applier_kv_latest
#print axioms Perennial.EtcdGrove.apply_dispatch_kv_latest
#print axioms Perennial.EtcdGrove.apply_uber_apply_kv_latest
#print axioms Perennial.EtcdGrove.apply_apply_kv_latest
#print axioms Perennial.EtcdGrove.kv_outcome_on_latest

section adminLatest
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The auth applier's `Apply` with the admin check at the latest state** (the auth plan's E3c,
`apply/ApplyAdminL.lean`), every callee linked. -/
theorem apply_auth_apply_latest :
    EtcdGrove.apply.authApplierV3.Apply.specL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.authApplierV3.Apply.wp_proofLatest Perennial.EtcdGrove.apply.wp_needAdminPermission

/-- **The base chain's inner applier does not reject** (the auth plan's E3c): the quota applier
over the backend. -/
theorem apply_apply_nr_base (pq pb : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.quotaApplierV3 go!"applierV3" pq ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend.ty) #pb : GoInterface) ⊢
      EtcdGrove.apply.applyNR (.quota .backend)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.quotaApplierV3.ty) #pq) :=
  EtcdGrove.apply.applyNR_base Perennial.EtcdGrove.apply.applierV3backend.wp_Apply pq pb

/-- **The auth applier's latest-state `Apply` as an applier fact** (the auth plan's E3c). -/
theorem apply_applier_admin_latest (E : EtcdGrove.apply.AEnv GF) (c : EtcdGrove.apply.Chain)
    (inner : GoInterface) (p : Loc) (L : List auth.AuthState → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      EtcdGrove.apply.authIs E p inner ∗ EtcdGrove.apply.authIsL E p L ∗
      EtcdGrove.apply.applyNR c inner ⊢
      EtcdGrove.apply.applierAdmL E (.auth E.authOn c)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.authApplierV3.ty) #p) L :=
  EtcdGrove.apply.applierAdmL_auth apply_auth_apply_latest E c inner p L

/-- **`dispatch` on an admitted admin request** (the auth plan's E2n, `apply/DispatchAdmin.lean`),
every callee linked. -/
theorem apply_dispatch_admin [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.uberApplier.dispatch.adminSpec (GF := GF) (hG := hG) :=
  EtcdGrove.apply.uberApplier.dispatch.wp_admin Perennial.EtcdGrove.apply.errors.wp_Is
    Perennial.EtcdGrove.txn.wp_ApplySecObserve Perennial.EtcdGrove.txn.wp_WarnOfExpensiveRequest
    Perennial.EtcdGrove.txn.wp_WarnOfFailedRequest
    EtcdGrove.apply.warnLend_law_holds

/-- **The uber-applier's `Apply` on an admitted admin request with no alarm set, the admin check at
the latest state** (the auth plan's E3c, `apply/ApplyAdminL.lean`). -/
theorem apply_uber_apply_admin_latest [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.apply.uberApplier.Apply.adminSpecL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.uberApplier.Apply.wp_proofAdminL apply_dispatch_admin

/-- **`apply.Apply` on an admitted admin entry with no alarm set, the admin check at the latest
state** (the auth plan's E3c, `apply/ApplyFnAdminL.lean`): a rejected entry's check refused at the
latest state (`adminStateR_of_rejL`), a dispatched one's passed (`adminOk_of_passL`). -/
theorem apply_apply_admin_latest :
    EtcdGrove.apply.Apply.adminSpecL (GF := GF) (hG := hG) :=
  EtcdGrove.apply.Apply.wp_adminL Perennial.EtcdGrove.apply.wp_Apply

/-- **An admin entry's application by the apply thread, with auth on** (the auth plan's E3n,
`AdminEntryOn.lean`), every callee linked: the store's half of `be` borrowed from the rest, the
outcome the model's admin step, the row back at the history after it. -/
theorem server_admin_entry_on : adminEntryOn.spec (GF := GF) (hG := hG) :=
  apply_admin_entry_on apply_apply_admin_latest

/-- **`applyAll` on a snapshot payload in the server's auth mode** (P6.3, `ApplyAllSnap.lean`):
over the install in the mode (the linked `applySnapshot`'s `specSnapM`). (The auth component's stage
2, 2026-11-04) The linked `applyAll`'s snapshot half. (R2d'a swap batch 2, 2026-11-06) In restart
form: Go's applied index at most the ghost one, the rest buckets at an image with the model's ids;
at a first start (the ghost index Go's, the image the model) the statement before the swap. -/
theorem server_apply_all_snap_m [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) none :=
  EtcdServer.wp_applyAll.2

end adminLatest

/-- **A refused admin check keeps the model's auth state; a passed one admits the principal** (the
auth plan's E3c, `ApplyTieOn.lean`): `adminStateR`'s two cases from the latest-state verdicts. -/
theorem admin_state_of_latest [GooseExts] (γa : auth.AuthNames) (hs : List auth.AuthState)
    (st : auth.AuthState) (rq : EtcdGrove.apply.IRRModel) (hl : hs.getLast? = some st) :
    (EtcdGrove.apply.adminRejL (.on γa) hs rq → adminStateR rq st st) ∧
      (EtcdGrove.apply.needAdminPermission rq = true → EtcdGrove.apply.adminPassL (.on γa) hs rq →
        auth.adminOk st (some (auth.authInfoM (EtcdGrove.apply.principalOf rq)))) :=
  ⟨adminStateR_of_rejL γa hs st rq hl, adminOk_of_passL γa hs st rq hl⟩

/-- **`AuthEnable`'s result is the model's step at the latest state's flag** (the auth plan's E3c,
`ApplyTieOn.lean`): `AdminReq.result`'s relation `authEnableR` in the mode `on`. -/
theorem admin_state_auth_enable [GooseExts] (γa : auth.AuthNames) (rq : EtcdGrove.apply.IRRModel)
    (st : auth.AuthState) (en : Bool) (o : auth.Outcome)
    (ha : auth.adminOk st (some (auth.authInfoM (EtcdGrove.apply.principalOf rq))))
    (hk : EtcdGrove.apply.dispatchKind rq = .authEnable) (h : EtcdGrove.apply.authEnableR (.on γa) en st o) :
    adminStateR rq st (outState st o) :=
  adminStateR_of_authEnable γa rq st en o ha hk h

#print axioms Perennial.EtcdGrove.apply_auth_apply_latest
#print axioms Perennial.EtcdGrove.admin_state_auth_enable
#print axioms Perennial.EtcdGrove.apply_apply_nr_base
#print axioms Perennial.EtcdGrove.apply_applier_admin_latest
#print axioms Perennial.EtcdGrove.apply_dispatch_admin
#print axioms Perennial.EtcdGrove.apply_uber_apply_admin_latest
#print axioms Perennial.EtcdGrove.apply_apply_admin_latest
#print axioms Perennial.EtcdGrove.server_admin_entry_on
#print axioms Perennial.EtcdGrove.admin_state_of_latest

section userAddHandler
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The server's `UserAdd` proposes a request whose password choice cannot fail** (the auth
plan's E2x, `EtcdServer__UserAdd.lean`): unless no password is asked for, the password is hashed
(`bcrypt.GenerateFromPassword`, the trust boundary, D-AU6) and its hash put base64-encoded
(`StdEncoding.EncodeToString`, base64's package fact) with the password cleared, so the proposed
model is `pwSure`: the proposer's obligation of E2t/E2u, discharged at the handler. -/
theorem server_user_add_sure :
    EtcdServer.UserAdd.spec (GF := GF) (hG := hG) :=
  EtcdServer.wp_UserAdd

end userAddHandler

#print axioms Perennial.EtcdGrove.server_user_add_sure

section tokens
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The simple token provider's constructor** (`newTokenProviderSimple`, the auth plan's S5e;
`auth/TokenKeeperRun.lean`): the provider's facts, its index waiter, the admin side's share and the
authority over the rights to issue tokens, under fresh names; the index waiter's contract once the
readiness cell `γy` is shot (`auth.tpShot γy`, auth-schema-fix S1 option A; `token_simple_ok` takes
it at the auth names' `γa.rdy`). -/
theorem token_simple_new (lg : Loc) (iw : GoFunc) (ttl : time.Duration) (hpos : 0 < sint.Z ttl)
    (γy : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOrNil lg ∗
        □ (∀ idx : w64, {{ auth.tpShot γy }} (App (Val #iw) (Val #idx))
          {{ (ch : Loc), RET #ch; auth.anyRecv ch }}) }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.newTokenProviderSimple)) (Val #lg)) (Val #iw))
        (Val #ttl))
    {{ (p : Loc), RET #p; ∃ γt γf : GName, auth.simpleOk p γt γf ∗ auth.simpleWaitOk p γy ∗
        auth.simpleAdmin p ∗ ghostMapAuth γt 1 (∅ : GMap GoString GoString) }} :=
  auth.tokenSimple_new zap.NewNop.wp_proof lg iw ttl hpos γy

/-- **The simple token provider meets the token contract** (`auth.tokenProviderOkA`, whose `info`
takes a context with `auth.ctxDoneAny` since auth-schema-fix S1; until then the context-premised
form `tokenProviderOkCtx`, S5e), in the mode `on γa`, with the admin side's share, and no
hypothesis on the provider (the keeper's goroutine proved, `simpleTokenTTLKeeper.run.wp_proof`). -/
theorem token_simple_ok [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p : Loc) (γa : auth.AuthNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.simpleOk p γa.tok γa.fresh ∗
        auth.simpleWaitOk p γa.rdy ⊢
      auth.tokenProviderOkA (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.tokenSimple.ty) #p)
        (.on γa) (auth.simpleAdmin p) :=
  auth.tokenSimple_okA_run zap.Logger.wp_Debug zap.wp_String
    auth.tokenSimple.wp_genTokenPrefix p γa

/-- **The auth store's constructor in the mode `on γa`** (`NewAuthStore`, the auth plan's E2a;
`auth/NewAuthStoreOn.lean`): over the store's backend contracts and the token provider's, the
store's invariant, the admin side's write resource, the provider's share, the authority (the
first revision committed if the backend's state had none) and the readers' slots. (The auth-on
snapshot plan's Prove step, 2026-11-03, the user's approval: at the backend's names `γc`, with the
lock's half of the current backend and its whole currency.) -/
theorem auth_store_new_on [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (lg : Loc) (ab tp : GoInterface) (cost : w64) (bi : GoInterfaceOk)
    (γa : auth.AuthNames) (γc : auth.AuthBkNames) (R P : IProp GF) (f : GoFunc) (T Wb A Pre Q Post : IProp GF)
    (hs : List auth.AuthState) (stl : auth.AuthState) (hlast : hs.getLast? = some stl)
    (hfit : auth.permsFit stl) (hempty : ∃ s ∈ hs, s.users = ∅) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
        ⌜ab = GoInterface.ok bi⌝ ∗ auth.authBackendOk ab R (.on γa) γc ∗
        auth.authBkCur γa (1 : Qp).half γc ∗ auth.authCur γc 1 ∗
        auth.authWBackendOkR ab (.on γa) P f T Wb ∗
        □ ({{ T ∗ Wb }} (App (Val #(methods bi.ty go!"CreateAuthBuckets" bi.v)) (Val #()))
          {{ RET #(); T }}) ∗
        T ∗ Wb ∗ Wb ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗ auth.tokenProviderOkA tp (.on γa) A ∗ A ∗
        auth.authOwn (.on γa) hs ∗ auth.authStoreInit γa hs stl ∗
        (∀ _h : stl.revision = 0, auth.capNext (.on γa) hs (auth.bump stl)) }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewAuthStore)) (Val #lg))
        (Val #ab)) (Val #tp)) (Val #cost))
    {{ (st : GoInterface), RET #st; ∃ (stp : Loc) (hs' : List auth.AuthState),
        ⌜st = auth.authIface stp⌝ ∗ auth.authInv stp R (.on γa) ∗
        auth.authWRAt stp (.on γa) P f T Wb ab ∗
        auth.tpAdmin stp (.on γa) ∗ Post ∗ auth.authOwn (.on γa) hs' ∗
        ⌜(stl.revision ≠ 0 ∧ hs' = hs) ∨ (stl.revision = 0 ∧ hs' = hs ++ [auth.bump stl])⌝ ∗
        ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (),
          auth.enabledRd stp (.on γa) ∗ auth.cacheRd stp (.on γa) ∗ auth.beRd stp R (.on γa)) }} := by
  iintro %Φ ⟨H1, H2, H3, H4, H5, H6, H7, Hrest⟩ HΦ
  ihave #HRb0 := auth.saveRevRb0_true (GF := GF) (.on γa)
  iapply (auth.newAuthStore_on zap.Logger.wp_Warn zap.Int'.wp_proof auth.authStore.wp_Revision
    auth.authStore.wp_commitRevision auth.authStore.wp_setupMetricsReporter
    auth.authStore.wp_refreshRangePermCache lg ab tp cost bi γa γc R P f T Wb A Pre Q Post hs stl hlast
    hfit hempty (Int.toNat sync.rwmutex.actualMaxReaders) (Nat.le_refl _)) $$ [H1 H2 H3 H4 H5 H6 H7 Hrest]
  · iframe H1 H2 H3 H4 H5 H6 H7 HRb0 Hrest
  iintro !> %st ⟨%stp, %hs', %Heq, Hinv, Hw, Ha, Hp, Ho, %Hh, -, -, Hr⟩
  iapply HΦ
  iexists stp, hs'
  iframe
  ipureintro; exact ⟨Heq, Hh⟩

/-- **`NewAuthStore` at the server's boot, in the mode `on γa`** (the auth plan's E2e;
`auth.newAuthStore_boot`, `Proof/go_etcd_io/etcd/server/v3/auth/Boot.lean`): the auth names
allocated over the boot state with the token provider's names, the batch lock's half of the history
handed to the backend, whose contracts for the new names are the named premise D22 discharges
(`auth.authSchemaBoot`); the store's invariant, the admin side's write resource, the provider's
share, the admin side's authority at `[bootState, bump bootState]` and the cap of the history at it
(H5); the names' readiness cell at the caller's `γy` (auth-schema-fix S1). -/
theorem auth_store_boot_on [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (lg : Loc) (ab tp : GoInterface) (cost : w64) (bi : GoInterfaceOk)
    (γt γf γy : GName) (R P : IProp GF) (f : GoFunc) (T Wb A Pre Q Post : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
        ⌜ab = GoInterface.ok bi⌝ ∗ auth.authSchemaBoot ab bi γt γf R P f T Wb ∗
        T ∗ Wb ∗ Wb ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post ∗ auth.tokenProviderBoot tp γt γf A ∗ A }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewAuthStore)) (Val #lg))
        (Val #ab)) (Val #tp)) (Val #cost))
    {{ (st : GoInterface), RET #st; ∃ (γa : auth.AuthNames) (stp : Loc),
        ⌜γa.tok = γt ∧ γa.fresh = γf ∧ γa.rdy = γy⌝ ∗ ⌜st = auth.authIface stp⌝ ∗
        auth.authInv stp R (.on γa) ∗
        auth.authWR stp (.on γa) P f T Wb ∗ auth.tpAdmin stp (.on γa) ∗ Post ∗
        auth.authOwn (.on γa) [auth.bootState, auth.bump auth.bootState] ∗
        auth.capAuth γa [auth.bootState, auth.bump auth.bootState] ∗
        ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (),
          auth.enabledRd stp (.on γa) ∗ auth.cacheRd stp (.on γa) ∗ auth.beRd stp R (.on γa)) }} :=
  auth.newAuthStore_boot zap.Logger.wp_Warn zap.Int'.wp_proof auth.authStore.wp_Revision
    auth.authStore.wp_commitRevision auth.authStore.wp_setupMetricsReporter
    auth.authStore.wp_refreshRangePermCache lg ab tp cost bi γt γf γy R P f T Wb A Pre Q Post

/-- **The server's bound request side, of the real store** (the auth plan's E2e;
`srvAuthBound_of_authInv`, `AuthBound.lean`): `srvAuthBound` from the store's invariant in the
server's mode, the guards' bound variants' premise; once the token provider is ready
(`auth.tpReady`, the token contract's `info` premise: auth-schema-fix S1 option A). -/
theorem srv_auth_bound_of_inv [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s stp : Loc) (R : IProp GF) (E : apply.AEnv GF)
    (hRD : E.RD = auth.authRd stp R E.authMode) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      structFieldRef EtcdServer go!"authStore" s ↦□ auth.authIface stp ∗
      auth.authInv stp R E.authMode ∗ auth.tpReady E.authMode ⊢ srvAuthBound s E :=
  srvAuthBound_of_authInv auth_enabled_lb auth.authStore.wp_AuthInfoFromCtx auth_admin_permitted_lbO s stp R E hRD

end tokens

#print axioms Perennial.EtcdGrove.token_simple_new
#print axioms Perennial.EtcdGrove.token_simple_ok
#print axioms Perennial.EtcdGrove.auth_store_new_on
#print axioms Perennial.EtcdGrove.auth_store_boot_on
#print axioms Perennial.EtcdGrove.srv_auth_bound_of_inv

section serverAuth
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The server's token provider and auth store with auth on** (the auth plan's E2i;
`authSrvTPAt_on`, at the caller's auth names since #50 F7 S2, `Proof/go_etcd_io/etcd/server/v3/etcdserver/AuthSrv.lean`): `NewTokenProvider`
with the simple provider gives the auth names allocated over the boot state and `NewAuthStore`'s
construction in the mode `on γa` (`authStoreKit`): the store from its proofs, not
`NewAuthStore`'s axiom, its request side and apply contract of its invariant (its admin clauses
vacuous: `apply.adminAdmitted`), its backend's contracts `authSchemaSrv`'s, proved by its realization
(`authReal.real_srv` over the backend's and schema's proofs; auth-schema-srv A7, approved by the user
2026-11-19: until then D22's named premise `hD22`). The provider's index waiter's contract is the
caller's, once the server has started (`auth.tpShot`; auth-schema-fix S1 option A, 2026-11-12: no
longer `isValidSimpleToken`'s spec for any context, `auth.ValidSpec`, which was false). What `NewServer`'s proof takes with auth on (`notes/decisions.md`, "E2i
of the auth plan"). -/
theorem srv_auth_tp_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : authSrvTPBuilt (GF := GF) (hG := hG) :=
  authSrvTPAt_on auth.wp_NewTokenProviderAt zap.Logger.wp_Debug zap.String.wp_proof
    auth.tokenSimple.wp_genTokenPrefix
    zap.Logger.wp_Warn zap.Int'.wp_proof auth.authStore.wp_Revision auth.authStore.wp_commitRevision
    auth.authStore.wp_setupMetricsReporter auth.authStore.wp_refreshRangePermCache
    auth.authStore.wp_AuthInfoFromCtx auth_admin_permitted_lbO
    auth.authStore.wp_AuthInfoFromTLS auth.authStore.wp_IsPutPermitted auth.authStore.wp_IsRangePermitted
    auth.authStore.wp_IsDeleteRangePermitted auth.authStore.wp_IsAdminPermitted
    auth.authStore.wp_IsAuthEnabled auth_put_permitted_latest auth_range_permitted_latest
    auth_delete_range_permitted_latest auth_admin_permitted_latest auth_range_permitted_lb
    auth_range_permitted_lbR auth_enabled_lb auth_revision_lb auth_admin_permitted_lb auth_put_permitted_lb
    (auth.authStore.AuthEnable.wp_tieB auth.authStore.wp_refreshRangePermCache
      auth.authStore.wp_setRevision auth.wp_hasRootRole zap.Logger.wp_Info)
    (auth.authStore.UserAdd.wp_tieSureB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.Logger.wp_Info)
    (auth.authStore.RoleAdd.wp_tieB auth.authStore.wp_commitRevision zap.wp_String
      zap.Logger.wp_Info)
    (auth.authStore.UserGrantRole.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Warn
      zap.Logger.wp_Info)
    (auth.authStore.RoleGrantPermission.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.wp_isValidPermissionRange zap.wp_String
      zap.wp_ByteString zap.Logger.wp_Info)
    (auth.authStore.Authenticate.wp_tieB auth.authStore.wp_IsAuthEnabled auth.authStore.wp_Revision
      auth.wp_redactToken zap.wp_String zap.Logger.wp_Check zapcore.CheckedEntry.wp_Write)
    (auth.authStore.AuthDisable.wp_tieB auth.authStore.wp_commitRevision zap.Logger.wp_Info)
    (auth.authStore.UserDelete.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error
      zap.Logger.wp_Info)
    (auth.authStore.UserChangePassword.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.wp_Strings zap.Logger.wp_Info)
    (auth.authStore.UserRevokeRole.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error
      zap.Logger.wp_Info)
    (auth.authStore.RoleDelete.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Error zap.Logger.wp_Info)
    (auth.authStore.RoleRevokePermission.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Info)
    apply_auth_query_laws
    auth.authStore.wp_CheckPassword auth.authStore.wp_GenTokenPrefix
    schema.authBatchTx.wp_Lock schema.authBatchTx.wp_Unlock schema.authBatchTx.wp_UnsafePutUser
    schema.authBatchTx.wp_UnsafeDeleteUser schema.authBatchTx.wp_UnsafePutRole
    schema.authBatchTx.wp_UnsafeDeleteRole schema.authBatchTx.wp_UnsafeSaveAuthEnabled
    schema.authBatchTx.wp_UnsafeSaveAuthRevision schema.authBatchTx.wp_UnsafeGetUser
    schema.authBatchTx.wp_UnsafeGetRole schema.authBatchTx.wp_UnsafeReadAuthEnabled
    schema.authBatchTx.wp_UnsafeReadAuthRevision schema.authBatchTx.wp_UnsafeGetAllUsers
    schema.authBackend.wp_BatchTx schema.authBackend.wp_ForceCommit schema.authBackend.wp_GetUser
    schema.authBackend.wp_GetRole schema.authBackend.wp_GetAllUsers schema.authBackend.wp_GetAllRoles
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_ReadTx
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.readTx.wp_UnsafeForEach backend.batchTxBuffered.wp_LockInsideApply
    backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_Commit backend.batchTxBuffered.wp_UnsafePut
    backend.batchTxBuffered.wp_UnsafeDelete backend.batchTxBuffered.wp_UnsafeRange
    backend.batchTxBuffered.wp_UnsafeForEach schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket schema.authBackend.wp_ReadTx schema.authReadTx.wp_RLock
    schema.authReadTx.wp_RUnlock schema.authReadTx.wp_UnsafeGetUser schema.authReadTx.wp_UnsafeGetRole
    schema.authReadTx.wp_UnsafeReadAuthEnabled schema.authReadTx.wp_UnsafeReadAuthRevision
    schema.authReadTx.wp_UnsafeGetAllUsers schema.authBackend.wp_CreateAuthBuckets
    backend.batchTxBuffered.wp_LockOutsideApply backend.batchTxBuffered.wp_UnsafeCreateBucket

/-- **`srv_auth_tp_on` at a restart's history** (#92 auth-on recovery, 2026-12-14): the kit `authStoreKitH`, at
the lock's `Pr` (`authKitWin`) and the history the store starts at; `srv_auth_tp_onP` derived. -/
theorem srv_auth_tp_onH [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : authSrvTPBuiltH (GF := GF) (hG := hG) :=
  authSrvTPAtH_on auth.wp_NewTokenProviderAt zap.Logger.wp_Debug zap.String.wp_proof
    auth.tokenSimple.wp_genTokenPrefix
    zap.Logger.wp_Warn zap.Int'.wp_proof auth.authStore.wp_Revision auth.authStore.wp_commitRevision
    auth.authStore.wp_setupMetricsReporter auth.authStore.wp_refreshRangePermCache
    auth.authStore.wp_AuthInfoFromCtx auth_admin_permitted_lbO
    auth.authStore.wp_AuthInfoFromTLS auth.authStore.wp_IsPutPermitted auth.authStore.wp_IsRangePermitted
    auth.authStore.wp_IsDeleteRangePermitted auth.authStore.wp_IsAdminPermitted
    auth.authStore.wp_IsAuthEnabled auth_put_permitted_latest auth_range_permitted_latest
    auth_delete_range_permitted_latest auth_admin_permitted_latest auth_range_permitted_lb
    auth_range_permitted_lbR auth_enabled_lb auth_revision_lb auth_admin_permitted_lb auth_put_permitted_lb
    (auth.authStore.AuthEnable.wp_tieB auth.authStore.wp_refreshRangePermCache
      auth.authStore.wp_setRevision auth.wp_hasRootRole zap.Logger.wp_Info)
    (auth.authStore.UserAdd.wp_tieSureB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.Logger.wp_Info)
    (auth.authStore.RoleAdd.wp_tieB auth.authStore.wp_commitRevision zap.wp_String
      zap.Logger.wp_Info)
    (auth.authStore.UserGrantRole.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Warn
      zap.Logger.wp_Info)
    (auth.authStore.RoleGrantPermission.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.wp_isValidPermissionRange zap.wp_String
      zap.wp_ByteString zap.Logger.wp_Info)
    (auth.authStore.Authenticate.wp_tieB auth.authStore.wp_IsAuthEnabled auth.authStore.wp_Revision
      auth.wp_redactToken zap.wp_String zap.Logger.wp_Check zapcore.CheckedEntry.wp_Write)
    (auth.authStore.AuthDisable.wp_tieB auth.authStore.wp_commitRevision zap.Logger.wp_Info)
    (auth.authStore.UserDelete.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error
      zap.Logger.wp_Info)
    (auth.authStore.UserChangePassword.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.wp_Strings zap.Logger.wp_Info)
    (auth.authStore.UserRevokeRole.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error
      zap.Logger.wp_Info)
    (auth.authStore.RoleDelete.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Error zap.Logger.wp_Info)
    (auth.authStore.RoleRevokePermission.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Info)
    apply_auth_query_laws
    auth.authStore.wp_CheckPassword auth.authStore.wp_GenTokenPrefix
    schema.authBatchTx.wp_Lock schema.authBatchTx.wp_Unlock schema.authBatchTx.wp_UnsafePutUser
    schema.authBatchTx.wp_UnsafeDeleteUser schema.authBatchTx.wp_UnsafePutRole
    schema.authBatchTx.wp_UnsafeDeleteRole schema.authBatchTx.wp_UnsafeSaveAuthEnabled
    schema.authBatchTx.wp_UnsafeSaveAuthRevision schema.authBatchTx.wp_UnsafeGetUser
    schema.authBatchTx.wp_UnsafeGetRole schema.authBatchTx.wp_UnsafeReadAuthEnabled
    schema.authBatchTx.wp_UnsafeReadAuthRevision schema.authBatchTx.wp_UnsafeGetAllUsers
    schema.authBackend.wp_BatchTx schema.authBackend.wp_ForceCommit schema.authBackend.wp_GetUser
    schema.authBackend.wp_GetRole schema.authBackend.wp_GetAllUsers schema.authBackend.wp_GetAllRoles
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_ReadTx
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.readTx.wp_UnsafeForEach backend.batchTxBuffered.wp_LockInsideApply
    backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_Commit backend.batchTxBuffered.wp_UnsafePut
    backend.batchTxBuffered.wp_UnsafeDelete backend.batchTxBuffered.wp_UnsafeRange
    backend.batchTxBuffered.wp_UnsafeForEach schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket schema.authBackend.wp_ReadTx schema.authReadTx.wp_RLock
    schema.authReadTx.wp_RUnlock schema.authReadTx.wp_UnsafeGetUser schema.authReadTx.wp_UnsafeGetRole
    schema.authReadTx.wp_UnsafeReadAuthEnabled schema.authReadTx.wp_UnsafeReadAuthRevision
    schema.authReadTx.wp_UnsafeGetAllUsers schema.authBackend.wp_CreateAuthBuckets
    backend.batchTxBuffered.wp_LockOutsideApply backend.batchTxBuffered.wp_UnsafeCreateBucket

/-- **`srv_auth_tp_on` at the lock's `Pr`** (D67 lead 22; ledger 2026-12-13): the kit `authStoreKitP`, whose
`NewAuthStore` triple holds at any `Pr` its writes keep (`authKitWin`); `srv_auth_tp_onH` at the first start's
history (`authSrvTPAtP_of_H`). -/
theorem srv_auth_tp_onP [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : authSrvTPBuiltP (GF := GF) (hG := hG) :=
  authSrvTPAtP_of_H true srv_auth_tp_onH

/-- (m5a) **The uber-applier's kit with auth on** (`uberKitM`), as `server_new_auth_on` and the restart's
linking (`wp_NewServerR`, `wp_NewServerRAt`) take it. -/
theorem srv_uber_kit_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : uberKitM (GF := GF) (hG := hG) :=
  ⟨apply_uber_apply_kv_latest, apply_uber_apply_admin_latest, apply_range_latest,
      apply_delete_range_latest, apply_put_latest, apply_txn_latest, apply_lease_revoke_latest,
      apply_UserAdd_fuelX,
      apply_RoleAdd_fuelX, apply_UserGrantRole_fuelX, apply_RoleGrantPermission_fuelX,
      apply_AuthEnable_fuelX, apply_AuthDisable_fuelX, apply_UserDelete_fuelX, apply_UserChangePassword_fuelX, apply_UserRevokeRole_fuelX, apply_RoleDelete_fuelX, apply_RoleRevokePermission_fuelX,
      apply_Authenticate_specX,
      EtcdGrove.apply.authApplierV3.Apply.wp_proofLatest
      Perennial.EtcdGrove.apply.wp_needAdminPermission,
      Perennial.EtcdGrove.apply.applierV3backend.wp_Apply⟩

/-- **`NewServer`** (the auth plan's E2k; no-mode N3 m5a, 2026-12-06: every server at auth on, `NewServer.specG`,
until then `NewServer.specM true` beside the auth-off `wp_NewServer`): the server started with the simple token provider
and the auth store of `srv_auth_tp_on` (its proofs, not `NewAuthStore`'s axiom), the apply environment's auth on, the
start's chain with the auth layer enabled; the uber-applier's kit `srv_uber_kit_on`. No named premise (auth-schema-srv
A7, 2026-11-19: until then D22's `authSchemaSrv`, now proved; before auth-schema-fix S1, the false `auth.ValidSpec`). -/
theorem server_new_auth_on [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    :
    NewServer.specG (GF := GF) (hG := hG) :=
  NewServer.wp_proofG zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.Seconds.wp_proof math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onH
    srv_uber_kit_on mvcc.api.mvccApi_New_wp_proof
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds
    mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds
    mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarms EtcdServer.wp_NewUberApplier
    EtcdServer.wp_getTxPostLockInsideApplyHook EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
    rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach
    lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain
    lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote
    lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size
    backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock
    backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock
    backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket
    srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term
    EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion
    srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState
    srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries
    srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process
    EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot
    backend.batchTxBuffered.wp_UnsafeDelete 
    
    lease.lessor.wp_RevokeDomain v3alarm.AlarmStore.wp_Get
    bootstrappedServer.wp_Close backend.backend.wp_LockForSafeRangeDelete backend.backend.wp_UnlockForSafeRangeDelete backend.batchTxBuffered.wp_UnsafePut EtcdServer.wp_Compact raftNode_of_StartNode_law_holds srvTermPos_of_cluster_holds wp_clusterRestLaw membership.RaftCluster.wp_MembersMem

/-- (no-mode N3 m5a) **`NewServer` at `specG`, by the name the examples' `Link` takes** (`etcdserver_NewServer+G`):
`server_new_auth_on`. -/
theorem wp_NewServerG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    NewServer.specG (GF := GF) (hG := hG) :=
  server_new_auth_on

/-- (no-mode N3 m5a) **`NewServer` with the lessor at the caller's name** (`NewServer.specGAt`, the examples'
`etcdserver_NewServer+GAt`): `NewServer.wp_proofGAt` over `server_new_auth_on`'s argument list. -/
theorem wp_NewServerGAt [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    NewServer.specGAt (GF := GF) (hG := hG) :=
  NewServer.wp_proofGAt zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.Seconds.wp_proof math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onH
    srv_uber_kit_on mvcc.api.mvccApi_New_wp_proof
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds
    mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds
    mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarms EtcdServer.wp_NewUberApplier
    EtcdServer.wp_getTxPostLockInsideApplyHook EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
    rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach
    lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain
    lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote
    lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size
    backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock
    backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock
    backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket
    srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term
    EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion
    srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState
    srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries
    srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process
    EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot
    backend.batchTxBuffered.wp_UnsafeDelete 
    
    lease.lessor.wp_RevokeDomain v3alarm.AlarmStore.wp_Get
    bootstrappedServer.wp_Close backend.backend.wp_LockForSafeRangeDelete backend.backend.wp_UnlockForSafeRangeDelete backend.batchTxBuffered.wp_UnsafePut EtcdServer.wp_Compact raftNode_of_StartNode_law_holds srvTermPos_of_cluster_holds wp_clusterRestLaw membership.RaftCluster.wp_MembersMem

/-- **`NewServer` at the caller's names** (#84, the dist proof's linked result; no-mode N3 m5a: every server at auth
on): `NewServer.specGAtA`, with the lessor's and the auth store's names at the caller's (`specGAtA`'s `γl`, `γa`).
The argument list is `server_new_auth_on`'s, through `NewServer.wp_proofGAtA`. -/
theorem wp_NewServerGAtA [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    NewServer.specGAtA (GF := GF) (hG := hG) :=
  NewServer.wp_proofGAtA zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.Seconds.wp_proof math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onH
    ⟨apply_uber_apply_kv_latest, apply_uber_apply_admin_latest, apply_range_latest,
    apply_delete_range_latest, apply_put_latest, apply_txn_latest, apply_lease_revoke_latest,
    apply_UserAdd_fuelX,
    apply_RoleAdd_fuelX, apply_UserGrantRole_fuelX, apply_RoleGrantPermission_fuelX,
    apply_AuthEnable_fuelX, apply_AuthDisable_fuelX, apply_UserDelete_fuelX, apply_UserChangePassword_fuelX, apply_UserRevokeRole_fuelX, apply_RoleDelete_fuelX, apply_RoleRevokePermission_fuelX,
    apply_Authenticate_specX,
    EtcdGrove.apply.authApplierV3.Apply.wp_proofLatest
    Perennial.EtcdGrove.apply.wp_needAdminPermission,
    Perennial.EtcdGrove.apply.applierV3backend.wp_Apply⟩ mvcc.api.mvccApi_New_wp_proof
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds
    mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds
    mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarms EtcdServer.wp_NewUberApplier
    EtcdServer.wp_getTxPostLockInsideApplyHook EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
    rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach
    lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain
    lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote
    lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size
    backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock
    backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock
    backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket
    srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term
    EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion
    srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState
    srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries
    srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process
    EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot
    backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_RevokeDomain v3alarm.AlarmStore.wp_Get
    bootstrappedServer.wp_Close
    backend.backend.wp_LockForSafeRangeDelete
    backend.backend.wp_UnlockForSafeRangeDelete
    backend.batchTxBuffered.wp_UnsafePut EtcdServer.wp_Compact
    raftNode_of_StartNode_law_holds srvTermPos_of_cluster_holds wp_clusterRestLaw membership.RaftCluster.wp_MembersMem

/-- (m5a) **The restart at auth on** (`NewServer.wp_proofR`, `wp_proofRAt`: the server built at `.on γa`, the
deployment's `au = false`): linked here, not in `Link`, for the token provider and auth store with auth
on (`srv_auth_tp_on`) and the uber-applier's kit (`srv_uber_kit_on`), as `server_new_auth_on`. -/
theorem wp_NewServerR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    NewServer.specR (GF := GF) (hG := hG) :=
  NewServer.wp_proofR zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onH srv_uber_kit_on mvcc.api.mvccApi_New_wp_proof mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New EtcdServer.wp_restoreAlarms EtcdServer.wp_NewUberApplier EtcdServer.wp_getTxPostLockInsideApplyHook EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_RevokeDomain v3alarm.AlarmStore.wp_Get bootstrappedServer.wp_Close EtcdServer.wp_Compact wp_clusterRestLaw membership.RaftCluster.wp_MembersMem

/-- (m5a) `wp_NewServerR`'s, at the crash restart's spec (`specRAt`). -/
theorem wp_NewServerRAt [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    NewServer.specRAt (GF := GF) (hG := hG) :=
  NewServer.wp_proofRAt zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onH srv_uber_kit_on mvcc.api.mvccApi_New_wp_proof mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New EtcdServer.wp_restoreAlarms EtcdServer.wp_NewUberApplier EtcdServer.wp_getTxPostLockInsideApplyHook EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_RevokeDomain v3alarm.AlarmStore.wp_Get bootstrappedServer.wp_Close EtcdServer.wp_Compact wp_clusterRestLaw membership.RaftCluster.wp_MembersMem

end serverAuth

#print axioms Perennial.EtcdGrove.srv_auth_tp_on
#print axioms Perennial.EtcdGrove.server_new_auth_on
#print axioms Perennial.EtcdGrove.wp_NewServerGAtA

section serverAuthAlloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **A new cluster's resources with auth on** (the auth plan's E2z, `NewServerAllocOn.lean`):
`srvClusterBoot_alloc`'s, with the mode-`on` KV invariant `kvInv _ _` (and, 5b, the client's
view of the auth history, `authHistView`) at the start
chain with auth on; with `server_member_alloc_on`, what `server_new_auth_on`'s caller allocates.
(2026-11-09, raft-entsize [r3a]/[r3a']: the boot premises as one `BootCore`, which adds the bound
on the boot entries, `bootDataOk`, from which (2026-11-10) the allocation passes `maxData = some 2^30`.) -/
theorem server_cluster_alloc_on (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (xs : w64 → GName) (reg : GName)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (Hbc : BootCore ps ctxs boot) (Hnd : ps.Nodup) (Hne : ps ≠ []) (Hnz : W64 0 ∉ ps)
    -- (auth-lease S3c, decision C6) the cluster's lease mode, grant prefix and grant prefixes, as
    -- `srvClusterBoot_alloc`'s (lease-mono3 step 2)
    (lm : lease.Mode := .none) (gp : w64 := 0) (gps : List w64 := [gp])
    (hgps : lm = .revocable → gp ∈ gps ∧ (gps.map (· &&& leaseIdMask)).Nodup :=
      by first | exact fun h => nomatch h | exact fun _ => ⟨List.mem_singleton_self _, (by simp)⟩)
    -- (auth-lease S4, D-k) raft's no-snapshot mode, the caller's choice (`cluster_alloc_ns`'s)
    (ns : Bool := false)
    -- (no-mode N3 m5a) the deployment's auth setting and the cluster's workload pin
    (au : Bool := false) (wl : Option KVWl := none)
    (hwlau : au = true → wl = none := by first | exact fun h => nomatch h | exact fun _ => rfl)
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (issued cnt wn fs gen : GName) (γk : KVNames),
        ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧ γ.reg = reg ∧
          γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
          γk.ids.issued = issued ∧ γk.ids.cnt = cnt ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
          γk.lm = lm ∧ γk.ids.pfx = gp ∧ γk.gps = gps ∧
          -- (F7 S13) the KV names' raft log is raft's
          γk.rlog = γ.log ∧ γk.au = au⌝ ∗
        -- (auth-lease S4, D-k) in raft's no-snapshot mode exactly when `ns` (`cluster_alloc_ns`'s)
        ⌜clusterNoSnap γ.cl ↔ ns = true⌝ ∗
        srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) ∗
        kvInv ⟨γ, [], W64 0⟩ γk ∗ kvWlIs γk wl ∗
        (if γk.lg = true ∧ γk.au = false then iprop(True) else
          etcdKV γk (kvStateOf (kvModel γk (bootEntries γ.boot)))) ∗
        -- (5b) the client's view of the auth history, at the start
        authHistView γk [srvAuthSt0] ∗
        idClusterInv issued cnt wn fs gen srvFloorFacts ∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) ∗
        srvPropMint ⟨γ, [], W64 0⟩ γk.ids ∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued ∗
        ([∗list] id ∈ ps, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
          idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) (xs (idPfxOf (W16 (uint.Z id)))) ∗
          -- (2026-11-01, durability layer 4) with its durable state at `RaftState.init` and its
          -- vacant id (`cluster_alloc`'s, `StartNode`'s premises)
          (nodeBoot γ.cl srvClusterN ps ctxs id ∗ raftState γ.cl id RaftState.init ∗
            nodeVacant γ.cl id) ∗
          -- (2026-10-26, D22 J2) and its snapshot directory, empty (`SrvRaft.snapLoc`)
          ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit))) ∗
        -- (linkv-txn stage B1, 2026-10-20) each member's entry of the registries' map
        ([∗list] id ∈ ps, idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0)) ∗
        [∗list] id ∈ ps, idPfxInv gen (idPfxOf (W16 (uint.Z id))) := by
  -- (#90 pg4) `srvClusterBootOn_alloc`'s, its post's lease timing names (`γk.lt = {}`) dropped
  istart
  iintro #Htie
  iintro Hm
  imod (srvClusterBootOn_alloc ps ctxs boot xs reg Hrb Hrb2 Hbc Hnd Hne Hnz lm gp gps hgps ns au wl hwlau (clk := clk)) $$ Htie Hm
    with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, %Hp, Hns, Hsrl, Hkv, Hwl, Hetcd, Hhv, Hcl, H0, Hpm, Hrc, Hms,
      Hwns, Hpis, -⟩
  imodintro
  iexists γ, issued, cnt, wn, fs, gen, γk
  isplitr
  · ipureintro
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -⟩ := Hp
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  -- (#90 pg13) the members' registration rights dropped
  iframe Hns Hsrl Hkv Hwl Hetcd Hhv Hcl H0 Hpm Hrc Hms Hwns Hpis

/-- **A member's names with auth on** (`srvMemberBootOn_alloc`): the mode-`on` KV invariant at
its names, as `NewServer.specM true`'s `kvInv`. -/
theorem server_member_alloc_on (γ : SrvRaft) (cnt : GName) (γk : KVNames) (id : w64)
    (cok : GName)
    (hpfx : γk.lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) (hpo : kvPfxOk γk) :
    ⊢ kvInv (GF := GF) ⟨γ, [], W64 0⟩ γk -∗
      (idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) -∗
      idWaitTokAt γk.ids.wn (idPfxOf (W16 (uint.Z id)), 0) ==∗
      ∃ ρ : ReqNames,
        ⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧
          ρ.rd.kv.ch0 = γk.ch0 ∧ ρ.rd.kv.log0 = γk.log0 ∧
          ρ.rd.kv.cok = cok ∧ ρ.ids.issued = γk.ids.issued ∧ ρ.ids.cnt = cnt ∧
          ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) ∧ ρ.rd.kv.hist = γk.hist ∧
          ρ.rd.kv.lm = γk.lm ∧
          ρ.ids.wn = γk.ids.wn ∧ ρ.ids.fs = γk.ids.fs ∧ ρ.ids.inc = 0 ∧ ρ.ids.gen = γk.ids.gen ∧
          -- (F7 S2, 2026-11-26) the read names' KV names `kvCongr` to the cluster's (`srvMemberBoot_alloc`'s)
          kvCongr ρ.rd.kv γk ∧
          -- (no-mode N3 m5a) the deployment's auth setting the cluster's
          ρ.rd.kv.au = γk.au⌝ ∗
        kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv ∗ idShare ρ.ids ∗
        srvReadNamesFreshNK ρ.rd ∗ srvLateFresh ρ ∗ idWaitTok ρ.ids :=
  srvMemberBootOn_alloc γ cnt γk id cok hpfx hpo

/-- **`start`'s construction premise in the auth mode, from `NewServer.specM`'s built part**
(`isServerBuilt_of_gapM`, E2z): `isServerBuilt` with auth off, `isServerBuiltOn` (the mode-`on`
rows, the apply thread's KV ghost state over the mode-`on` model) with auth on. -/
theorem server_built_gap_on (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) :
    srvBuiltG s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N ∗ srvBuildGap s γn γr.cursor ai₀ at₀ ⊢
      isServerBuiltM s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N :=
  isServerBuilt_of_gapM s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N

end serverAuthAlloc

#print axioms Perennial.EtcdGrove.server_cluster_alloc_on
#print axioms Perennial.EtcdGrove.server_member_alloc_on
#print axioms Perennial.EtcdGrove.server_built_gap_on

section goroutines
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The server's apply loop** (`run`, the request path's unit 4c; `Spec/go_etcd_io/etcd/server/
v3/etcdserver/EtcdServer__run.lean`): from `isServerRunC` (`start`'s), it applies every batch raft
commits through the FIFO scheduler, the apply thread's resources chained from job to job, and
shuts down. (The auth component's stage 2, 2026-11-04) In both auth modes: over the component `C`
(`isServer…C`). -/
theorem server_run [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : EtcdServer.run.spec (GF := GF) (hG := hG) := EtcdServer.wp_run

/-- **The server's `start`** (the request path's unit 4c; `Spec/.../EtcdServer__start.lean`): from
the construction premise `isServerBuilt` alone, the server's views and `run` started. (The auth component's stage 2, 2026-11-04) In both auth modes: over the component `C`
(`isServer…C`). -/
theorem server_start [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : EtcdServer.start.spec (GF := GF) (hG := hG) := EtcdServer.wp_start

/-- **The server's `Start`** (the request path's unit 4c; `Spec/.../EtcdServer__Start.lean`):
`start`, then the read loop and nine names-only monitors through `GoAttach`. (The auth component's stage 2, 2026-11-04) In both auth modes: over the component `C`
(`isServer…C`). -/
theorem server_Start [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : EtcdServer.Start.spec (GF := GF) (hG := hG) := EtcdServer.wp_Start

/-- **The FIFO scheduler's contract** (`schedule.Scheduler.Schedule`, the trust boundary; the request
path's unit 4c): a job scheduled with a tracked chain runs after every job scheduled before it on
the same scheduler, its `Prev` the previous job's `Post` (`schedPre`/`schedPost`, the queue of saved
postconditions); untracked, it runs with its own `Pre` while the scheduler is live. -/
theorem scheduler_fifo : schedule.Scheduler.Schedule.spec (GF := GF) (hG := hG) :=
  schedule.Scheduler.wp_Schedule

end goroutines

#print axioms Perennial.EtcdGrove.cindex_hook_backend
#print axioms Perennial.EtcdGrove.cindex_hookFnSpec
#print axioms Perennial.EtcdGrove.backend_server_hooks
#print axioms Perennial.EtcdGrove.server_kv_backend_hooks
#print axioms Perennial.EtcdGrove.applyEntries_model
#print axioms Perennial.EtcdGrove.applyAll_model
#print axioms Perennial.EtcdGrove.applied_log_at
#print axioms Perennial.EtcdGrove.read_server
#print axioms Perennial.EtcdGrove.read_raft
#print axioms Perennial.EtcdGrove.node_contract_ifc
#print axioms Perennial.EtcdGrove.node_contract_propose
#print axioms Perennial.EtcdGrove.node_contract_memstor
#print axioms Perennial.EtcdGrove.wait_time
#print axioms Perennial.EtcdGrove.applyEntries_trace
#print axioms Perennial.EtcdGrove.applyEntries_kv
#print axioms Perennial.EtcdGrove.applyEntries_replay_no_write
#print axioms Perennial.EtcdGrove.applyEntries_replay_all
#print axioms Perennial.EtcdGrove.applyEntries_rejected_no_write
#print axioms Perennial.EtcdGrove.EtcdServer.wp_apply
#print axioms Perennial.EtcdGrove.EtcdServer.wp_applyEntryNormal
#print axioms Perennial.EtcdGrove.request_handoff
#print axioms Perennial.EtcdGrove.put_applied
#print axioms Perennial.EtcdGrove.deleteRange_applied
#print axioms Perennial.EtcdGrove.put_applied_model
#print axioms Perennial.EtcdGrove.deleteRange_applied_model
#print axioms Perennial.EtcdGrove.txn_applied_model
#print axioms Perennial.EtcdGrove.wait_new
#print axioms Perennial.EtcdGrove.idutil_next

section serverProposeOn
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **`raftRequest` in either auth mode** (the auth component's stage 3, 2026-11-04: until then
`server_raft_request_on`, its instance at auth on), every callee linked: the proposal's result at
the header the server stamps, in the mode `E.authOn` (`appliedOkM`, `pubAfterM`, `hdrBoundM`).
The handoff it rests on is `request_handoff`. -/
theorem server_raft_request [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.raftRequest.spec (GF := GF) (hG := hG) :=
  EtcdServer.wp_raftRequest

/-- **The admin proposers with auth on** (the auth plan's E3w, `AdminOn.lean`): `AuthEnable`,
`UserAdd`, `RoleAdd`, `UserGrantRole` and (E3z) `RoleGrantPermission`, their contract `raftRequest` in the mode `on`
(`authRaftOk_on`): a success is the request applied at the committed prefix before its entry, the
auth state after it published, its step determinate there. Every callee linked. -/
theorem server_auth_enable_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdServer.AuthEnable.specOn (GF := GF) (hG := hG) :=
  EtcdServer.AuthEnable.spec_on EtcdServer.wp_AuthEnable server_raft_request

theorem server_user_add_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdServer.UserAdd.specOn (GF := GF) (hG := hG) :=
  EtcdServer.UserAdd.spec_on EtcdServer.wp_UserAdd server_raft_request

theorem server_role_add_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdServer.RoleAdd.specOn (GF := GF) (hG := hG) :=
  EtcdServer.RoleAdd.spec_on EtcdServer.wp_RoleAdd server_raft_request

theorem server_user_grant_role_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdServer.UserGrantRole.specOn (GF := GF) (hG := hG) :=
  EtcdServer.UserGrantRole.spec_on EtcdServer.wp_UserGrantRole server_raft_request

theorem server_role_grant_permission_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.RoleGrantPermission.specOn (GF := GF) (hG := hG) :=
  EtcdServer.RoleGrantPermission.spec_on EtcdServer.wp_RoleGrantPermission server_raft_request

/-- **The six further admin proposers with auth on** (#101 item 6, 2026-12-21; as `server_role_add_on`). -/
theorem server_auth_disable_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.AuthDisable.specOn (GF := GF) (hG := hG) :=
  EtcdServer.AuthDisable.spec_on EtcdServer.wp_AuthDisable server_raft_request

theorem server_user_delete_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.UserDelete.specOn (GF := GF) (hG := hG) :=
  EtcdServer.UserDelete.spec_on EtcdServer.wp_UserDelete server_raft_request

theorem server_user_revoke_role_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.UserRevokeRole.specOn (GF := GF) (hG := hG) :=
  EtcdServer.UserRevokeRole.spec_on EtcdServer.wp_UserRevokeRole server_raft_request

theorem server_role_revoke_permission_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.RoleRevokePermission.specOn (GF := GF) (hG := hG) :=
  EtcdServer.RoleRevokePermission.spec_on EtcdServer.wp_RoleRevokePermission server_raft_request

theorem server_role_delete_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.RoleDelete.specOn (GF := GF) (hG := hG) :=
  EtcdServer.RoleDelete.spec_on EtcdServer.wp_RoleDelete server_raft_request

theorem server_user_change_password_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdServer.UserChangePassword.specOn (GF := GF) (hG := hG) :=
  EtcdServer.UserChangePassword.spec_on EtcdServer.wp_UserChangePassword server_raft_request


/-- **`Authenticate` with auth on** (C1's A4, 2026-10-31): the read index, then the retry loop of
`CheckPassword`, `GenTokenPrefix` and one proposal in the mode `on` (`server_raft_request`); on
`nil` an `*AuthenticateResponse` whose token was issued to the request's user. Every callee
linked; the auth store's side is the premise `authnStoreOk`. -/
theorem server_authenticate_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdServer.Authenticate.spec (GF := GF) (hG := hG) :=
  EtcdServer.Authenticate.wp_proof server_raft_request EtcdServer.wp_Logger EtcdServer.wp_AuthStore
    zap.Logger.wp_Warn zap.Logger.wp_Info zap.wp_String zap.wp_Error errors.wp_Is

end serverProposeOn

section applyEntryOn
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **Before `apply.Apply` on a KV entry with auth on** (the auth plan's E3f, `ApplyEntryOn.lean`):
the model's state after the entry certified, and the certificates the latest-state triple asks. -/
theorem apply_kv_entry_pre_on (E : EtcdGrove.apply.AEnv GF) (γr : ReadNames)
    (A : List EntryModel) (m : EntryModel) (x : EtcdGrove.apply.ApplyKV) (st : auth.AuthState)
    (rq : EtcdGrove.apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : EtcdGrove.apply.irrDecode m.data = some rq) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hk : EtcdGrove.apply.isKVKind (EtcdGrove.apply.dispatchKind rq) = true)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some st)
    (hlen : (kvEntryOn γr.kv.c0 x.chain (st, x.log, kvLeases γr.kv A) m).2.1.length < 2 ^ 63)
    (hNxT : E.NxT = E.Nx) :
    ⊢ srvKVInvs (GF := GF) E γr -∗ kvAppliedOn γr.raft γr.kv A x st (kvLeases γr.kv A) -∗
      srvRLogLb γr.raft (A ++ [m]) ={⊤}=∗
      ⌜plainReqL γr.kv.lm rq ∧ EtcdGrove.apply.needAdminPermission rq = false ∧
        entryDetOn γr.kv.c0 (st, x.log, kvLeases γr.kv A) m ∧ x.chain = EtcdGrove.apply.alarmChain true false false⌝ ∗
      EtcdGrove.apply.certPreVW true E x.chain rq x.log
        (EtcdGrove.apply.kvOutLT (.on γa) E.lg hs (auth.authInfoM (EtcdGrove.apply.principalOf rq))
          (.quota .backend) rq x.log (kvLeases γr.kv A).ids) ∗
      kvAppliedLOn γr.raft γr.kv (A ++ [m]) (kvEntryOn γr.kv.c0 x.chain (st, x.log, kvLeases γr.kv A) m) :=
  kv_entry_pre_on E γr A m x st rq ht hd hdec hv hk γa hs hl hlen hNxT

/-- **After `apply.Apply` on a KV entry with auth on** (E3f): the apply thread's state is the
model's (`kvOn_after_kv`). -/
theorem apply_kv_after_on (c₀ : w64) (st : auth.AuthState) (lt : LeaseTable)
    (x x' : EtcdGrove.apply.ApplyKV)
    (m : EntryModel) (rq : EtcdGrove.apply.IRRModel) (out : EtcdGrove.apply.ApplyOut)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : EtcdGrove.apply.irrDecode m.data = some rq)
    (hv : uint.Z c₀ < uint.Z m.index) (hna : EtcdGrove.apply.needAdminPermission rq = false)
    (hk : EtcdGrove.apply.isKVKind (EtcdGrove.apply.dispatchKind rq) = true)
    (hp : plainReqL .revocable rq)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some st)
    (hdet : entryDetOn c₀ (st, x.log, lt) m)
    (hch : x.chain = EtcdGrove.apply.alarmChain true false false)
    (hstep : EtcdGrove.apply.applyStep rq true x x' out)
    (hout : ∀ o b, out = .dispatched o b →
      EtcdGrove.apply.kvOutL (.on γa) hs (auth.authInfoM (EtcdGrove.apply.principalOf rq))
        (.quota .backend) rq x.log o ∧ (plainCover rq ∨ EtcdGrove.apply.leaseExactL lt.ids rq x.log o)) :
    x'.chain = x.chain ∧ (st, x'.log, lt) = kvEntryOn c₀ x.chain (st, x.log, lt) m :=
  kvOn_after_kv .revocable c₀ st lt x x' m rq out ht hd hdec hv hna hk hp γa hs hl hdet hch hstep hout

end applyEntryOn

section applyStateOn
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}
-- (2026-10-30, the repair) the server package's assumptions (the applied index's invariant is stated
-- over raft's cluster since the repair)
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The applied index's deposit in the auth mode** (the auth plan's E3i, `AppliedOn.lean`): the
apply thread deposits the log after the next entry, the mode's model of the committed raft log; (#90 S7b, pg35)
with its quarter of the claim ghost at `c` and T3′'s floor at `v'` (`claimFloor`), the quarter given back. -/
theorem server_applied_predeposit_on (s : Loc) (E : EtcdGrove.apply.AEnv GF)
    (γr : ReadNames) (v v' : w64) (L₀ L : mvcc.Log) (hv : uint.Z v' = uint.Z v + 1)
    (hp : L₀ <+: L) (c : w64) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ srvAppliedOwn γr v -∗ appliedLogAt γr v L₀ -∗
      kvLogAtM γr v' L -∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗ claimFloor γr v' c ={⊤}=∗
      srvAppliedPre γr v v' L ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c :=
  applied_predepositM s E γr v v' L₀ L hv hp c

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [errors_sem : _root_.Perennial.errors.Assumptions]

/-- **`apply.Apply`'s result with auth on is not `ErrNoSpace`'s** (the auth plan's E3i,
`NoSpaceDeadOn.lean`): `applyEntryNormal`'s NOSPACE branch is dead for a covered entry at the
start's chain with auth on, the auth layer's refusal included; (auth-lease S3a2) a leased put or transaction
of the auth-on log too (`plainReqL .revocable`, the widest mode). -/
theorem server_apply_not_nospace_on (rq : EtcdGrove.apply.IRRModel) (x x' : EtcdGrove.apply.ApplyKV)
    (ar : Loc) (out : EtcdGrove.apply.ApplyOut) (hp : plainReqL .revocable rq)
    (hch : x.chain = EtcdGrove.apply.alarmChain true false false)
    (hs : EtcdGrove.apply.applyStep rq true x x' out) :
    go_etcd_io.etcd.server.v3.etcdserver.apply.applyErrVars (GF := GF) ⊢
      EtcdGrove.apply.applyResultIs rq true x.log ar out -∗
      EtcdGrove.apply.applyResultIs rq true x.log ar out ∗
      (⌜ar = null⌝ ∨ ∃ err : GoInterface,
        structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.Result go!"Err" ar ↦□ err ∗
        notNoSpaceErr err) :=
  applyResultIs_notNoSpaceOn rq x x' ar out (kvCover_of_plainReqL _ rq hp) hch hs

/-- **`apply.Apply`'s result on an admitted admin entry with auth on is not `ErrNoSpace`'s** (the
auth plan's E3j, `NoSpaceDeadAdminOn.lean`): with `apply.Apply.adminSpecL`'s postcondition (the
admin outcome and the rejection's error), the result is `nil` or its error one of the auth
package's, so `applyEntryNormal`'s NOSPACE branch is dead for admin entries too. -/
theorem server_apply_admin_not_nospace_on
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (γa : auth.AuthNames)
    (M : auth.AuthMode) (hs : List auth.AuthState) (rq : EtcdGrove.apply.IRRModel)
    (log : mvcc.Log) (ar : Loc) (k : Prop) (out : EtcdGrove.apply.ApplyOut) (hka : EtcdGrove.apply.adminKindOk rq) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      go_etcd_io.etcd.server.v3.etcdserver.apply.applyErrVars ⊢
      EtcdGrove.apply.applyResultIs rq true log ar out -∗
      EtcdGrove.apply.adminOut Own γa M hs rq true ar k out -∗ EtcdGrove.apply.adminRejErr ar out -∗
      EtcdGrove.apply.applyResultIs rq true log ar out ∗
      EtcdGrove.apply.adminOut Own γa M hs rq true ar k out ∗
      (⌜ar = null⌝ ∨ ∃ err : GoInterface,
        structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.Result go!"Err" ar ↦□ err ∗
        notNoSpaceErr err) :=
  applyResultIs_notNoSpaceAdmin Own γa M hs rq log ar k out hka

end applyStateOn

section readTxnLb
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The real store's range check no older than a reader's lower bound, as the apply package's
interface** (the auth plan's E3m, `apply/AuthCheckTxnLb.lean`), every callee linked. -/
theorem apply_auth_store_range_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (st : Loc) (R : IProp GF) (M : auth.AuthMode) (n : Nat) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ∗
      auth.authPubLbM M n ⊢
      EtcdGrove.apply.isAuthStoreRangeLb (auth.authIface st) (auth.authRd st R M) M n :=
  EtcdGrove.apply.isAuthStoreRangeLb_of_authInv auth_range_permitted_lb st R M n

/-- **A read-only transaction's `CheckTxnAuth` no older than a reader's lower bound** (the read
path's check, the auth plan's E3m): each checked read's verdict at states no older than the
reader's bound. -/
theorem apply_check_txn_auth_lb :
    EtcdGrove.apply.CheckTxnAuth.specLb (GF := GF) (hG := hG) :=
  EtcdGrove.apply.CheckTxnAuth.wp_lb_linked

end readTxnLb

#print axioms Perennial.EtcdGrove.apply_auth_store_range_lb
#print axioms Perennial.EtcdGrove.apply_check_txn_auth_lb

end EtcdGrove
end Perennial
#print axioms Perennial.EtcdGrove.server_run
#print axioms Perennial.EtcdGrove.server_start
#print axioms Perennial.EtcdGrove.server_Start
#print axioms Perennial.EtcdGrove.scheduler_fifo
#print axioms Perennial.EtcdGrove.server_raft_node_start

#print axioms Perennial.EtcdGrove.server_auth_enable_on
#print axioms Perennial.EtcdGrove.server_user_add_on
#print axioms Perennial.EtcdGrove.server_role_add_on
#print axioms Perennial.EtcdGrove.server_user_grant_role_on
#print axioms Perennial.EtcdGrove.server_role_grant_permission_on

#print axioms Perennial.EtcdGrove.apply_kv_entry_pre_on
#print axioms Perennial.EtcdGrove.apply_kv_after_on

#print axioms Perennial.EtcdGrove.server_applied_predeposit_on
#print axioms Perennial.EtcdGrove.server_apply_not_nospace_on
#print axioms Perennial.EtcdGrove.server_uber_kvl
#print axioms Perennial.EtcdGrove.server_uber_kvl_on
#print axioms Perennial.EtcdGrove.server_uber_auth_steps_on
