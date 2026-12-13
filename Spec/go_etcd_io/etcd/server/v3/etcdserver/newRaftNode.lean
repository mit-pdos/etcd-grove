/-
`newRaftNode(cfg)` (`raft.go:123`): the raft wrapper's construction (stage R8b-C of the raft
v3.7 retarget, 2026-10-16; D12). Lean-first (no Rocq counterpart); see `InvNodeStart.lean`.

With `cfg.lg` non-nil (etcd always passes a logger: the `else` branch, `NewRaftLogger` of the
default zap config and `log.Fatalf`, is dead) and `cfg.heartbeat` positive (a scope restriction,
2026-11-03, the final whole-`bootOk` review's S2, `notes/decisions.md`: Go's `heartbeat == 0` branch,
`&time.Ticker{}`, a ticker that never fires, is not covered; a negative one makes `NewTicker` panic), it sets raft's logger
(`NewRaftLoggerZap`: a trust-boundary spec since 2026-11-24, until then a contract; `raft.SetLogger`), allocates `tickMu`, takes `time.Now()`, the
timeout detector (`contention.NewTimeoutDetector(2 * heartbeat)`: a trust-boundary spec from 2026-11-24, until then a contract; proved since contention-noax, 2026-12-04), the channels
(`readStateC` of capacity 1, `msgSnapC` of capacity `maxInFlightMsgSnap`, `applyc`, `stopped` and
`done` unbuffered) and the ticker (`time.NewTicker(heartbeat)`: since 2026-11-03 a callee of the
proof, Perennial's proved spec; until then a contract, `rnTickerOk`, in the precondition; its ticks
carry nothing, `isRNTicker`'s bag, since 2026-11-05 with no premise on `E.T`),
and returns the struct `r` as `rnBuilt` describes it: the struct value owned whole (`NewServer`
copies it into `EtcdServer.r` and sets its `transport`, `cfg`'s, nil at the one caller;
`rnFixed_split` makes every field but `transport` and `latestTickTs` read-only where it lands), `cfg`'s fields as given, the fresh `tickMu`, the
components' predicates (`rnParts`), both halves of `applyc`'s SPSC channel with `cum` at `[L₀]`
(restart S3 item 6: until then `[[]]`; `L₀` the start log the caller's tokens are at, `[]` at a
first start),
the right to close `done` and the claim on the stop's escrow (`rnStopClaim`). The wrapper's names
`γ` are the caller's (`node`, `id`, `nl`, `pre`, `ms`, `γs`, `key`, `wal`: raft's node, this
node's id and pointer, the start log, the `MemoryStorage` with its names, the storage's key and
the WAL's names; the `MemoryStorage` registry's name is the node's, `RNNames.reg`; and (restart S3
item 6) the restart point's `a0`, `t0`, `commit0`, `snap0`, labels `newRaftNode` claims nothing of)
but the four `newRaftNode` allocates (`ap`, `cum`, `done`, `sc`).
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

/-- See the file header. -/
abbrev newRaftNode.spec : Prop :=
  ∀ (E : RNEnv GF) (node : SrvRaft) (id : w64) (nl : NodeH) (pre : List EntryModel)
    (ms : Loc) (γs : MemStorNames) (key : GName) (walK : WalNamesK GF) (ss : Loc) (cv : raftNodeConfig)
    -- (restart S3 item 6, r2db §4.1, review 4: the restart point's names, labels only: `newRaftNode`
    -- allocates `cum` at `[L₀]` and claims nothing of them; until then `[]`, `W64 0`, `0`, `0`)
    (a0 : List EntryModel) (t0 : w64) (L₀ : List EntryModel) (commit0 snap0 : Nat)
    -- (I-N; member-start lead 12) the boot members the generation recovered (`RNNames.k0`), a label
    (k0 : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      -- (premises to axioms, 2026-11-24: until then the contracts `rnLoggerZapOk ∗ rnTimeoutDetectorOk`,
      -- now the callees' trust-boundary specs, which the proof takes; 2026-11-03: `rnTickerOk E` gone)
      -- (2026-11-03: until then the implication `cv.lg' ≠ null →`) a zap logger (premise-fixes-6:
      -- until then not nil); (S2: until then the
      -- implication `heartbeat ≠ 0`) a positive heartbeat (2026-11-03 to 2026-11-05, the user's
      -- S1: also `⌜E.T = iprop(True)⌝`, ticks carrying nothing, which `isRNTicker` now says)
      zapLoggerOk cv.lg' ∗ ⌜0 < sint.Z cv.heartbeat'⌝ ∗
      -- (restart S3 item 6) the start log of the wrapper's `cum` a prefix of the restart point's
      -- backend log (`[]` at a first start)
      ⌜L₀ <+: a0⌝ }}
    (App (Val (@! newRaftNode)) (Val #cv))
  {{ (r : Loc), RET #r;
      ∃ γ : RNNames GF,
        ⌜γ.node = node ∧ γ.id = id ∧ γ.nl = nl ∧ γ.pre = pre ∧ γ.ms = ms ∧ γ.γs = γs ∧
          γ.key = key ∧ γ.walK = walK ∧ γ.ss = ss ∧ γ.a0 = a0 ∧ γ.t0 = t0 ∧ γ.commit0 = commit0 ∧ γ.snap0 = snap0 ∧
          γ.k0 = k0⌝ ∗
        rnBuilt E γ r cv L₀ }}

end spec

end EtcdGrove
end Perennial
