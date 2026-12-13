/-
`(*bootstrappedRaft).newRaftNode(ss, wal, cl)` (`bootstrap.go:578`): the new cluster's raft node
and its wrapper (stage R8b-C of the raft v3.7 retarget, 2026-10-16; D12). Lean-first (no Rocq
counterpart); see `InvNodeStart.lean`.

**The paths** (restart S3 item 5, Q35 (a), 2026-11-11: one spec over the boot sum `RNBoot`; until
then the new cluster's path only). With `b.peers` non-empty -- the new cluster's path, `fresh`,
`bootstrapRaftFromCluster` -- it calls `raft.StartNode(b.config, b.peers)` (`StartNode.spec`:
raft's `Bootstrap` of the peers' conf-change entries at term 1); with none -- a restart from a WAL,
`restart`, `bootstrapRaftFromWAL` (a member joining an existing cluster is out of scope) -- it calls
`raft.RestartNode(b.config)` (`RestartNode.spec`: the node at the stored contents, its update
checking that the storage holds the durable state). Either way it then
stores the node's `Status` method value in the package global `raftStatus` under `raftStatusMu`
(a contract on the globals, `rnRaftStatusOk`), and returns `newRaftNode` of the config built
from `b` (`lg`, `heartbeat`, `raftStorage = b.storage`), the node, the WAL
(`serverstorage.NewStorage(b.lg, wal, ss)`, a contract: `isRNWal`) and the closure `isIDRemoved`
over `cl.IsIDRemoved` (a contract on the cluster: `isRNIDRemoved`).

(Restart S3 item 5: the two paragraphs below describe the `fresh` arm, whose premises and
post are now `rnBootPre`'s and `rnBootPost`'s at `fresh`; at `restart σ cs S a m A₀` they are
`RestartNode.spec`'s, at `Applied = 0` and the update's state `S`, and the wrapper's labels are the
boot's, `RNBoot.a0`/`t0`/`commit0`/`snap0`, with `cum` at `RNBoot.P`.)

**The premises** (2026-11-05, rewritten from the spec's text: the paragraphs they replace named the
storage tokens, the `InitialState` closure and the static/dynamic boot tokens of before the node
API's unified `StartNode.spec`): the configuration and the peers (`rnStartCfg`: the wrapper's
logger, `NewRawNode`'s premises on `b.config` with `b.storage` its `MemoryStorage`, `PreVote` and
`CheckQuorum` either way since 2026-10-17; the peers non-empty with their ids `ps`), a positive
heartbeat (`newRaftNode`'s, a scope restriction), the WAL read (the open WAL `h`; `NewStorage`'s
contract was a premise until wal-nostorageok, 2026-11-21: now proved, the proof's law); the
receiver and `b.config`, the logger; the storage as `StartNode` boots it (`restartStorage` at the
empty contents, the zero hard state and the empty conf state, with the frame `Q` its
`InitialState`'s continuation gives at the storage's key: the server's from `srvMem_bootStorage`);
the peers and their contexts; the cluster's allocation for this node, allocated before (raft's
`cluster_alloc`): its boot token `nodeBoot`, its id vacant (`nodeVacant`) and its durable state at
`RaftState.init` (`raftState`); and the contracts (`InvNodeStart.lean`).

**The post**: the node API's (`isNode`, `nodeDriver` at its start at the storage's key `γw.key`,
`raftState` unchanged at `RaftState.init`, `nodeConfig` at the peers' membership, the whole
running token `nodeRunning 1`), and the wrapper as `newRaftNode` leaves it (`rnBuilt`, over the
config built here: the closure meets `isRNIDRemoved`, the storage `isWalStorage`, a `*storage`
over `ss` and the WAL `wal`; `transport` nil) with the wrapper's names tied to the node's (`node`,
`id`, `nl`, `ms = b.storage`, `γs`, the WAL's `wal`, and `pre` the caller's; `key` the storage's,
which `StartNode` names). The receiver and the peers' slice come back at their fraction
(`StartNode` only reads the peers), and the frame at the key, `Q γw.key`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvNodeStart

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. (2026-10-27: over raft's node API, at the cluster's storage model,
`srvStor`.) -/
abbrev bootstrappedRaft.newRaftNode.spec : Prop :=
  ∀ (E : RNEnv GF) (γr : SrvRaft) (b ss wal cl : Loc) (sd : GoString) (dq : DFrac)
    (bv : bootstrappedRaft) (cv : Config) (lok : GoInterfaceOk) (γs : MemStorNames)
    (pre : List EntryModel) (h : WalH GF)
    (pv : List Peer) (ps : List w64) (ctxs : List (List w8)) (Q : GName → IProp GF)
    -- (restart S3 item 5, Q35 (a)) how the node boots
    (bt : RNBoot)
    -- (I-N; member-start lead 12, 2026-12-12) the boot members the generation recovered (`RNNames.k0`), a label
    (k0 : Nat)
    -- (d6 (3b) steps 1-2, 2026-12-07) the WAL durability's snapshot hook (`WalNamesK.sd`; until then
    -- `True`) and the server's own-snapshot evidence (`RNNames.sdo`)
    (sdK sdO : w64 → IProp GF)
    -- (hNS H4, 2026-12-07) a first start's lend (`RNLend`): `none` when the caller owns raft's durable state and
    -- the WAL's empty history (the solo server, and every restart); `some l` when a keep slot holds them
    -- (`rnFreshLendK`, the crash-aware server's first start)
    (ln : Option (RNLend GF)),
  letI := srvStor (GF := GF) γr
  ∀ (SV : SnapshotM → IProp GF) [∀ sv, Persistent (SV sv)],
  (∀ sv, SV sv ⊢ snapshotValid γr.cl sv) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      -- the pure premises, one conjunction (2026-11-05, the user's M1: until then the
      -- configuration's, the peers' and the WAL's were implications before the triple): a positive
      -- heartbeat (`newRaftNode`'s: the final whole-`bootOk` review's S2, a scope restriction), and
      -- (2026-10-31, `notes/axiom-review/savesnap.md`) the WAL read (`NewStorage`'s contract);
      -- (restart S3 item 5: until then also the configuration and the peers, `rnStartCfg`, now
      -- `rnBootPre`'s at `fresh`)
      -- (2026-11-09, Q8 stage 0) and the cluster untraced (`cluster_alloc`'s): `StartNode`'s premise;
      -- (wal-link L3, 2026-11-19: until then `storage.walReady wal`) the WAL the open WAL `h`'s
      "%Hraft" ∷ ⌜0 < sint.Z bv.heartbeat' ∧ wal = h.w ∧ Cluster.trace γr.cl = none⌝ ∗
      -- (P5, 2026-11-25: until then the caller's `rnDurInv` at the WAL names `ν`) the open WAL's records as
      -- the boot hands them over (`rnBootWal`): the crash-aware durability is allocated here, once the
      -- node is started (raft's durable state, which it holds, is the wrapper's only then)
      -- (hNS H4) at a lent first start, the lend (`rnFreshLendK`)
      "Hwal" ∷ rnBootWal γr cv.ID' h sdK ln bt ∗
      -- (wal-link L3) the snapshotter (`NewStorage`'s precondition)
      "#Hssi" ∷ snap.isSnapshotter ss sd ∗
      -- (premise-fixes-6) the wrapper's logger a zap logger (`newRaftNode`'s, which it logs through)
      "#Hlgz" ∷ zapLoggerOk bv.lg' ∗
      "Hb" ∷ b ↦{dq} bv ∗ "Hc" ∷ bv.config' ↦ cv ∗ "#Hlok" ∷ isLogger lok ∗
      -- the peers and their contexts
      "Hpeers" ∷ bv.peers' ↦*{dq} pv ∗ "#Hctx" ∷ peersCtx pv ctxs ∗
      -- (restart S3 item 5) the boot's premises (`rnBootPre`): at `fresh` (until then the spec's own
      -- conjuncts) the configuration and the peers, the storage as `StartNode` boots it with the
      -- frame `Q`, this node's boot token, its id vacant and its durable state at `RaftState.init`;
      -- at a restart, `RestartNode`'s; (hNS H4) at a lent first start, the vacancy armed at `l.x` in place of
      -- the vacancy and the durable state
      "Hboot" ∷ rnBootPre γr bv cv lok pv ps ctxs Q SV ln bt ∗
      -- the contracts (`InvNodeStart.lean`; 2026-11-03: `rnTickerOk E` gone, `newRaftNode`'s
      -- proof calls the ticker's spec)
      -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
      -- (wal-nostorageok, 2026-11-21: `rnNewStorageOk` gone, proved: the proof's law `rnNewStorageOk.law`)
      "#Hrs" ∷ rnRaftStatusOk ∗
      "#Hcl" ∷ rnClusterOk cl }}
    (App (App (App (Val (b @!! go.GoType.PointerType bootstrappedRaft.ty @!! go!"newRaftNode"))
      (Val #ss)) (Val #wal)) (Val #cl))
  {{ (r : Loc), RET #r;
      ∃ (n : NodeH) (γw : RNNames GF) (f : GoFunc) (st : GoInterface) (terms : GoSlice),
        ⌜γw.node = γr ∧ γw.id = cv.ID' ∧ γw.nl = n ∧ γw.pre = pre ∧ γw.ms = bv.storage' ∧
          γw.γs = γs ∧ γw.wal.h = h ∧ γw.walK.sd = sdK ∧ γw.sdo = sdO ∧ γw.ss = ss ∧ γw.a0 = bt.a0 ∧ γw.t0 = bt.t0 ∧ γw.commit0 = bt.commit0 ∧
          γw.snap0 = bt.snap0 ∧ γw.k0 = k0⌝ ∗
        -- the node API's node and (2026-10-30, the repair) its whole running token
        isNode n γr.cl srvClusterN cv.ID' ∗
        nodeRunning n γr.cl srvClusterN 1 ∗ nodeTagPin γr.cl n SV ∗
        -- (restart S3 item 5) what the start gives of the boot (`rnBootPost`, at the storage's key,
        -- the wrapper's `γw.key`: raft names it at the attach): at `fresh` (until then the spec's
        -- own conjuncts) made by `StartNode` (`nodeStartedFresh`), its driver at its start, the
        -- durable state unchanged at `RaftState.init`, the view at the peers' membership; at a
        -- restart, `RestartNode`'s
        rnBootPost γr n γw.key bv cv ps ctxs bt ∗
        -- the wrapper, over the config built here
        -- (wal-link L3, 2026-11-19: until then `isWalStorage st ∗ ⌜rnStorageOf st ss ∧ storage.walOf st = wal⌝`)
        -- the storage over the open WAL `h` and the snapshotter `ss`, with its two reader tokens (the raft
        -- loop's and the apply thread's: `NewStorage`'s contract's, `rnNewStorageOk`)
        isRNIDRemoved f ∗ isWalStorage st γw.wal.h γw.ss ∗ walStorRd st γw.wal.h ∗ walStorRd st γw.wal.h ∗
        -- (restart S3 items 5-6) its `cum` at the boot's start log `bt.P` (`[]` fresh)
        terms ↦*□ bt.seedRuns ∗ rnBuilt E γw r
          (raftNodeConfig.mk terms bv.lg' f (interface.mkOk (go.GoType.PointerType node.ty) #n.loc)
            bv.storage' st bv.heartbeat' GoInterface.nil) bt.P ∗
        -- the receiver and (2026-11-05: until then kept, as the node API's `StartNode` did until
        -- it gave it back) the peers' slice
        b ↦{dq} bv ∗ bv.peers' ↦*{dq} pv ∗
        -- (P5) the crash-aware durability (`rnDurInvK`) allocated at the boot's view (`RNBoot.view`), with
        -- the node's arm, the loop's half of the view, the stop's and the apply thread's tokens and the
        -- handed log's lower bound; the snapshot directory's durability the caller's `sdK`;
        -- (hF0e S3e, #84 7472439108: until then `rnWalViewK`, the flag hidden) the view's fresh flag the boot's
        -- (`RNBoot.isFresh`: `true` at a first start, until its first `Save`/`SaveSnap`; hNS H4: in `rnBootOwn`)
        rnDurInvK γr cv.ID' γw.walK h ∗ nodeArm n γr.cl γw.walK.x ∗
        -- (I-W; v6 §2.2 step 2 phase 2, 2026-12-12) the durability's boot-bit guard (`WalNamesK.bc`, `True` at both
        -- allocations here), which the server puts in the loop's and the apply thread's shares (`rnWalTokL`,
        -- `rnWalTokA`); the data track's narrowing mints it at the end of `NewServer` instead
        □ γw.walK.bc ∗
        token γw.wal.app ∗ walCommitLb γw.wal (bt.view γr).l ∗
        -- (hNS H4, 2026-12-07: until then the post's own conjuncts) the loop's half of the view, the stop's
        -- token and (CS-5, 2026-12-02) at a first start the durability's and raft's arm's crash tokens
        -- (`rnBootKeep`): the caller's at `ln = none`; at a lent first start the lender's, the caller getting
        -- `l.Qa γw.walK` at the arm `l.x` (`rnBootOwn`)
        rnBootOwn γr cv.ID' γw.walK bt ln ∗
        -- (2026-10-30, the repair) the storage's frame (`InitialState` ran before the node's
        -- goroutine), at the storage's key (2026-11-01, durability stage II (l): the frame depends
        -- on the key, as `restartStorage`'s, so that the storage's invariant allocated at the key
        -- comes back at the wrapper's `γw.key`)
        Q γw.key }}

end spec

end EtcdGrove
end Perennial
