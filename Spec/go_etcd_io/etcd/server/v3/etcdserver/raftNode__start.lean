/-
`(*raftNode).start(rh)` (raft.go): the `Ready` loop, in a new goroutine.
Lean-first (no Rocq counterpart); see `InvRaftNode.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode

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

/-- `r.start(rh)`, with the loop's ghost state at the node's delivered log `L`, the right to
close `done`, and a tick's resource as often as the ticker fires (see `decisions.md`, "The
server's raft wrapper": the ticks are unbounded). The goroutine hands each `Ready`'s committed
entries to `applyc` (`rnApP`), saves and appends its entries, sends its messages, and advances
the node; it stops (`onStop`) on `stopped`. The loop owns the ready handler's resource `R` (its
`updateCommittedIndex` closure's: the committed index's writer half, 2026-10-13, the request path's
unit 4c), and (2026-10-24, rafthttp stage 6d) what the transport's `Send` borrows (`E.S`); (2026-10-31,
#3) the `MemoryStorage`'s invariant, for a snapshot `Ready`'s `ApplySnapshot`. -/
abbrev raftNode.start.spec : Prop :=
  ∀ (E : RNEnv GF) (γ : RNNames GF) (r rh : Loc) (L : List EntryModel) (R : IProp GF),
  -- (wal-link L3, 2026-11-19: until then the premises `storage.walSaveOk` and `storage.walCloseOk`, the WAL's
  -- writes and `onStop`'s `Close` not failing, which the run's no-I/O-error semantics now gives: the WAL
  -- contract's laws; a refused oversized `Save` batch, fork fix 0009, ends in `lg.Fatal` as a failed `Sync`)
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isRaftNode E γ r ∗ isReadyHandler rh R E.γr (some γ.id) ∗ R ∗ rnLoopTok γ L ∗ rnWorkerStartTok E.keep γ r ∗ E.S ∗
      -- (2026-10-31) the loop's half of the WAL's open token (its `Save`s, `onStop`'s `Close`);
      -- (2026-11-03, R2b-1 stage 6) with the metadata and the purge's right; (G2 route (b), 2026-12-02: until
      -- then `rnWalTokL`, with the stop's claim `token γ.wal.stop`) without the stop's claim, which `onStop`
      -- takes from `stopped` (`rnStopBag`): the stopper brings it, in keep mode the member's stop request
      rnWalTokLK γ r ∗
      -- (2026-10-31, #3) the `MemoryStorage`'s invariant and its stored snapshot's index at least
      -- `0` (a snapshot `Ready`'s `ApplySnapshot`)
      (letI : MemStorReg GF := ⟨γ.reg⟩; srvAttachedMem γ.ms γ.γs γ.node.cl γ.key E.γr.cursor γ.nl γ.snap0) ∗ memSnapLb γ.γs 0 }}
    (App (Val (r @!! go.GoType.PointerType raftNode.ty @!! go!"start")) (Val #rh))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
