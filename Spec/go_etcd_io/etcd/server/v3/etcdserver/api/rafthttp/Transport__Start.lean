/-
`(*rafthttp.Transport).Start()` (`transport.go`). Lean-first; for `NewServer` since stage N0
(2026-10-16, D13), an axiom from unit N4 (2026-10-17, D14e) to rafthttp stage 6d (2026-10-24),
which restated it over the transport's state (`TransportState.lean`) and proved it over its
callees' specs (`rafthttp.Transport.Start_ok`, `TransportSpecs.lean`; linked in stage 6f).
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportState

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`t.Start()`** on a transport `t` the caller owns whole (`NewServer`'s literal, its mutex
and its snapshot receives' tracker fresh), its logger a zap logger (`zapLoggerOk`, premise fixes 6) and its stats set, for member `tv.ID` of the network `γn` (one with peer URLs),
its URLs read-only, its `TLSInfo` with no certificate (`transport.tlsEmpty`, the round trippers'
premise, 2026-11-25), its `Raft` the member's (`netRaftOk`: the calls the transport makes into it,
each borrowing an `R`), its snapshotter and the snapshot directory, a share `qs` of it (2026-12-28: its
snapshot receives write it; `Stop_live` gives it back), the network's HTTP side ready
(`netHttpOk`: the streams' registry, the other members' hosts registered with the raft protocol),
the ids `L` a remote may be started for (D43 M5c; `c.L = L`), and (J8a-6, 2026-11-01) a pool of `R`s
(`raftPool`, Perennial's thread pool), from which each of the peers' goroutines that call `Process`
borrows one with its thread token for its life (until then four `R`s for each id of `L`, for the
remotes' pipelines, and eight from each `AddPeer`): an error, or the transport live with no peer or remote yet (`trLive`: `AddPeer`, `RemovePeer` and
`RemoveAllPeers` record the peers' ids), all its lock's reader tokens (`transportTok`), the network's
transport of its member (`netTransport`: `Send` of the member's messages with a token,
`SendSnapshot`, and `Stop` with the live right, `Stop_live`; or, once frozen, `trFrozen`,
`trLive_freeze`, a `Stop` taking the freeze's stop token, `trFrozenTok`, D43 M5e, 2026-10-26:
free until then) and its `ActiveSince` and (rdslot, 2026-11-22) `ActivePeers`, each with one of
the lock's reader tokens (`isTransporter`; until then `ActiveSince` with none).

(Until stage 6d it also took the member's slot, `netSlot`, and `netProcSlots` copies of `R`,
and asserted what the transport's goroutines and handlers do; these are now proved: each peer's
goroutines borrow their `R`s from the pool (until J8a-6: eight from `AddPeer`, a remote's four from
`AddRemote`), each request the handler serves one from `Serve`, `Handler`'s.) -/
abbrev rafthttp.Transport.Start.spec : Prop :=
  ∀ (γn : NetNames GF) (t : Loc) (tv : rafthttp.Transport) (R : IProp GF) (γd : GName)
    (Rm : w64 → IProp GF) (sd : GoString) (uvs : List net.url.URL) (L : List w64) (qs : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      t ↦ tv ∗
      zapLoggerOk tv.Logger' ∗
      ⌜tv.ServerStats' ≠ null ∧ tv.LeaderStats' ≠ null ∧
        tv.mu' = zero_val _root_.Perennial.sync.RWMutex ∧
        tv.snapReceives' = zero_val rafthttp.snapshotReceives ∧ γn.dir tv.ID' ≠ [] ∧ L.Nodup ∧
        trURLsOk (netRh γn) tv.ID' uvs ∧ transport.tlsEmpty tv.TLSInfo'⌝ ∗
      tv.URLs' ↦*□ uvs ∗ □ netRaftOk γn tv.ID' γd R tv.Raft' ∗
      snap.isSnapshotter tv.Snapshotter' sd ∗
      snapDirInvH sd γd γn.N.img Rm ∗ netHttpOk γn tv.ID' ∗
      v2stats.isLeaderStats tv.LeaderStats' ∗ v2stats.lsFollowers tv.LeaderStats' 1 ∗
      v2stats.isServerStats tv.ServerStats' ∗
      raftPool R ∗ snapDirShr γd qs }}
    (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"Start")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ GoInterface.nil⌝ ∨
      ⌜err = GoInterface.nil⌝ ∗ ∃ c : TrN GF, ⌜c.lid = tv.ID' ∧ c.γd = γd ∧ c.R = R ∧ c.L = L ∧ c.q0 = qs⌝ ∗
        trLive γn t c [] ∗
        ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), transportTok γn t c) ∗
        netTransport γn c.lid (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
          (transportTok γn t c) iprop(∃ rs : trIds, trLive γn t c rs) ∗
        rafthttp.isTransporter (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
          (transportTok γn t c) ∗
        □ (∀ rs : trIds, trFrozen γn t c rs -∗
          netTransport γn c.lid (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
            (transportTok γn t c) iprop(trFrozenTok c.γr rs ∗ recvStop c.γf)) }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `spec` (p2-su-err). -/
abbrev rafthttp.Transport.Start.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (γn : NetNames GF) (t : Loc) (tv : rafthttp.Transport) (R : IProp GF) (γd : GName)
    (Rm : w64 → IProp GF) (sd : GoString) (uvs : List net.url.URL) (L : List w64) (qs : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      t ↦ tv ∗
      zapLoggerOk tv.Logger' ∗
      ⌜tv.ServerStats' ≠ null ∧ tv.LeaderStats' ≠ null ∧
        tv.mu' = zero_val _root_.Perennial.sync.RWMutex ∧
        tv.snapReceives' = zero_val rafthttp.snapshotReceives ∧ γn.dir tv.ID' ≠ [] ∧ L.Nodup ∧
        trURLsOk (netRh γn) tv.ID' uvs ∧ transport.tlsEmpty tv.TLSInfo'⌝ ∗
      tv.URLs' ↦*□ uvs ∗ □ netRaftOk γn tv.ID' γd R tv.Raft' ∗
      snap.isSnapshotter tv.Snapshotter' sd ∗
      snapDirInvH sd γd γn.N.img Rm ∗ netHttpOk γn tv.ID' ∗
      v2stats.isLeaderStats tv.LeaderStats' ∗ v2stats.lsFollowers tv.LeaderStats' 1 ∗
      v2stats.isServerStats tv.ServerStats' ∗
      raftPool R ∗ snapDirShr γd qs }}
    (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"Start")) (Val #()))
  {{ (err : GoInterface), RET #err;
      Er err ∨
      ⌜err = GoInterface.nil⌝ ∗ ∃ c : TrN GF, ⌜c.lid = tv.ID' ∧ c.γd = γd ∧ c.R = R ∧ c.L = L ∧ c.q0 = qs⌝ ∗
        trLive γn t c [] ∗
        ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), transportTok γn t c) ∗
        netTransport γn c.lid (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
          (transportTok γn t c) iprop(∃ rs : trIds, trLive γn t c rs) ∗
        rafthttp.isTransporter (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
          (transportTok γn t c) ∗
        □ (∀ rs : trIds, trFrozen γn t c rs -∗
          netTransport γn c.lid (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
            (transportTok γn t c) iprop(trFrozenTok c.γr rs ∗ recvStop c.γf)) }}

/-- `specErr` with a premise `T` of the transport's `TLSInfo` in the precondition (`transport.NewTimeoutTransport.specErrT`'s,
which `Start`'s two round trippers call; p2-mainlibs, 2026-12-28): at `fun _ => True` it is `specErr`
(`rafthttp.Transport.Start.specErr_of_specErrT`). -/
abbrev rafthttp.Transport.Start.specErrT (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp GF) : Prop :=
  ∀ (γn : NetNames GF) (t : Loc) (tv : rafthttp.Transport) (R : IProp GF) (γd : GName)
    (Rm : w64 → IProp GF) (sd : GoString) (uvs : List net.url.URL) (L : List w64) (qs : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      t ↦ tv ∗
      zapLoggerOk tv.Logger' ∗
      ⌜tv.ServerStats' ≠ null ∧ tv.LeaderStats' ≠ null ∧
        tv.mu' = zero_val _root_.Perennial.sync.RWMutex ∧
        tv.snapReceives' = zero_val rafthttp.snapshotReceives ∧ γn.dir tv.ID' ≠ [] ∧ L.Nodup ∧
        trURLsOk (netRh γn) tv.ID' uvs ∧ transport.tlsEmpty tv.TLSInfo'⌝ ∗ ⌜T tv.TLSInfo'⌝ ∗
      tv.URLs' ↦*□ uvs ∗ □ netRaftOk γn tv.ID' γd R tv.Raft' ∗
      snap.isSnapshotter tv.Snapshotter' sd ∗
      snapDirInvH sd γd γn.N.img Rm ∗ netHttpOk γn tv.ID' ∗
      v2stats.isLeaderStats tv.LeaderStats' ∗ v2stats.lsFollowers tv.LeaderStats' 1 ∗
      v2stats.isServerStats tv.ServerStats' ∗
      raftPool R ∗ snapDirShr γd qs }}
    (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"Start")) (Val #()))
  {{ (err : GoInterface), RET #err;
      Er err ∨
      ⌜err = GoInterface.nil⌝ ∗ ∃ c : TrN GF, ⌜c.lid = tv.ID' ∧ c.γd = γd ∧ c.R = R ∧ c.L = L ∧ c.q0 = qs⌝ ∗
        trLive γn t c [] ∗
        ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), transportTok γn t c) ∗
        netTransport γn c.lid (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
          (transportTok γn t c) iprop(∃ rs : trIds, trLive γn t c rs) ∗
        rafthttp.isTransporter (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
          (transportTok γn t c) ∗
        □ (∀ rs : trIds, trFrozen γn t c rs -∗
          netTransport γn c.lid (interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t)
            (transportTok γn t c) iprop(trFrozenTok c.γr rs ∗ recvStop c.γf)) }}

end spec

end EtcdGrove
end Perennial
