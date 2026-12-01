/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/NewRaft.lean (241f27e).
-/
/-
`raft.NewRaft`'s spec (raft-internal interface, notes/raft-iface.md). Builds server `i` of protocol `γ` for one generation, from its armed and recovered crash state (hraft_robust R5); starts `run`, `runFSM`, `runSnapshots` (each through `goFunc`); returns `r` with `isRaft` and no error.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.NewRaftRec

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- `NewRaft`: Builds server `i` of protocol `γ` from its stores, for one generation `rc` of the server
(hraft_robust R5, R1 §6): the generation's crash state `X` is armed (`raft_arm`: the crash invariant
`srvDurInvRaw` with the boot pin at the arm-time stores, the main goroutine's views at `X`, the `lastApplied` authority at `0` (main's half in the crash state while a discard is pending), the compaction
frontier's at `X.c`, the pending-install and pending-write records empty) and recovered (`RecOk X`: a fresh server's genesis state, `freshDur`, or a restarted one's); restores the latest snapshot
(`restoreSnapshot`, into the FSM), finishes an interrupted install's discard (fix 2), scans the log after
the snapshot for configurations (fix 1, upstream #728); starts `run`, `runFSM`, `runSnapshots` (each
through `goFunc`); returns `r` with `isRaft` (for `rc` with the generation's raft-local names) and no
error. Needs the thread bound `2 ^ 28` (its `RWMutex` thread pools). The stores' contracts are over
raft's window families (`logWin`, `stWin`, `snapWin`) of `rc`. (Stage 4) The protocol's decoding of a
configuration's voters is `DecodeConfiguration`'s (`γ.cv = cfgDec γ.srvs`; `isRaft` keeps it).
(hraft_robust rcl) With `RestoreCommittedLogs` on, the log store is a `CommitTrackingLogStore` (else
`restoreFromCommittedLogs` returns `ErrIncompatibleLogStore`), and the entries up to its written commit
index are applied before the scan (#68 R4: that commit index's provenance is the client's `rc.hk.commit.boot`,
which the caller gives for every index when the option is on). A store holding a snapshot gives
`FirstIndex` as its smallest key (`isLogStoreFirst`, for fix 2); so does one of a server whose `rc.fx` is set
(hraft_robust lo: `isRaft` keeps it, for the compactions, and then every stored key is at least `lo`).
(#68 H2b, helper fmc) The client's tie of `rc.dur.pw` (`NetHooks.tie`, kept in `srvDurInv`). (#68 H2b, R5) The client's response law `respLaw γ rc i` (`isRaft` keeps it: raft's handlers make each
answer's `done` with it at `Respond`; the trivial hooks' holds, `respLaw_trivial`). (#68 H2b, helper rx) The
client's mirror of the role at `Follower` (`rc.hk.elect.role i`, the `state` cell's initial value) and its
role law `roleLaw γ rc i` (`isRaft` keeps it: `setState` moves the mirror with it; `roleLaw_trivial`). -/
abbrev github_com.hashicorp.raft.NewRaft.spec : Prop :=
  ThreadBoundLe GF (2 ^ 28) →
  ∀ (cp : Loc) (c : Config) (fsmI logsI stableI snapsI transI : GoInterfaceOk) (rpcCh : Loc)
    (γ : GNames) (i : SID) (rc : RCtx GF) (eof : GoInterface) (X : SrvDur) (tid : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ cp ↦ c ∗ rc.hk.elect.role i stFollower ∗ rc.hk.elect.ready i ∗ rc.hk.elect.tnSt i false ∗ rc.hk.elect.pvSt i none ∗
     ⌜cfgOk c i ∧ c.PreVoteDisabled' = rc.pvd ∧ respLaw γ rc i⌝ ∗ roleLaw γ rc i ∗
     isFSM fsmI γ rc.hk i rc.fsmOwn rc.respP rc.snapP (cidxLb rc) ∗ ⌜fsmNotBatching fsmI⌝ ∗
     isLogStoreH logsI rc.ownL (logWin γ rc i) (fun op => rc.hk.img.ar i op.w) (fun op => rc.hk.img.cl i op.w) ∗
     ⌜go.typeSetContains logsI.ty MonotonicLogStore.ty = false⌝ ∗
     ⌜c.RestoreCommittedLogs' = false ∨ go.typeSetContains logsI.ty CommitTrackingLogStore.ty = true⌝ ∗
     (⌜c.RestoreCommittedLogs' = false⌝ ∨ □ ∀ k : Nat, rc.hk.commit.boot k) ∗
     isStableStoreH stableI rc.ownS (stWin γ rc i) (stWinB γ rc i) (fun op => rc.hk.img.ar i op.w) (fun op => rc.hk.img.cl i op.w) ∗
     isSnapStore snapsI rc.ownSS eof (snapWin γ rc i) ∗ snapNone rc.ownSS rc.hk.noSnap ∗
     globalAddr io.EOF ↦□ eof ∗
     isTransport transI γ rc.hk rc.snapP i rpcCh rc.pvd (cidxProvLe γ rc i) ∗ ⌜go.typeSetContains transI.ty WithPreVote.ty = true⌝ ∗
     Inv γ ∗ imgLaw γ rc.hk rc.ownSS i ∗ □ rc.hk.net.tie i rc.dur.pw ∗ □ rc.hk.net.tieC i rc.dur.ci ∗ isSrv γ i ∗
     srvDurInvRaw γ rc i ∗
     srvVP rc X.s X.tp X.dp ∗ stVS rc X.D X.A.staged ∗ termV rc X.s.term ∗ cidxV rc X.s.cidx ∗
     monoNatAuthOwn rc.dur.applied (1 : Qp).half 0 ∗
     (monoNatAuthOwn rc.dur.applied (1 : Qp).half 0 ∨ ⌜∃ d, X.dp = some d⌝) ∗
     monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗
     ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
     (ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half stFollower ∗ ghostVar rc.dur.role (1 : Qp).half.half stFollower ∗ monoNatAuthOwn rc.dur.ci 1 0 ∗ monoNatAuthOwn rc.dur.reg 1 0) ∗
     dghostVar rc.dur.boot (DFrac.own (1 : Qp).half) (some (X.A, X.lat)) ∗
     ⌜RecOk X⌝ ∗ (⌜X.lat = none ∧ rc.fx = false⌝ ∨ isLogStoreFirst logsI rc.ownL) ∗
     ⌜γ.cv = cfgDec γ.srvs ∧ ∃ ss, srvsOk γ ss ∧ γ.g = genesisOf ss⌝ ∗ rc.fsmOwn 0 ∗ rtok tid }}
    (App (App (App (App (App (App (Val (@! github_com.hashicorp.raft.NewRaft)) (Val #cp)) (Val #(GoInterface.ok fsmI))) (Val #(GoInterface.ok logsI))) (Val #(GoInterface.ok stableI))) (Val #(GoInterface.ok snapsI))) (Val #(GoInterface.ok transI)))
  {{ (r : Loc), RET (PairV #r #interface.nil);
      (∃ names : RNames, isRaft r γ { rc with names := names } i) ∗ cp ↦ c ∗ rtok tid ∗ ⌜r ≠ null⌝ }}

end spec

end Perennial
