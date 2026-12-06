/-
`newSnapshotReaderCloser(lg, snapshot)` (`snapshot_merge.go`): the database snapshot streamed
into a pipe by a goroutine, the pipe's reader returned. Lean-first (no Rocq counterpart); D22
S-h, 2026-10-20 (`notes/decisions.md`, "D22 S-h carried out"). The vocabulary is the backend's
`InvSnapshot.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.io.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `newSnapshotReaderCloser(lg, sp)`, of a zap logger (premise-fixes-6: until then any non-nil one) and half of a snapshot open over bbolt's
committed data `D` (`snapOpenQ`, consumed: the goroutine streams it, then closes it): a reader
whose complete streams are bbolt images of `D` (`readerStreams`, the transport's `SendSnapshot`
takes it) whose `Close` returns (`io.rcCloseOk`, which `snap.NewMessage` takes; sweep repairs 1,
S1, 2026-11-08), both given for the other half (the caller reads the snapshot's `Size` first: the pipe's
hand-over, `Proof/io/Defs.lean`). The goroutine writes the snapshot into the pipe (`WriteTo`),
closes the pipe's writer with `WriteTo`'s error (so the reader's stream ends in `io.EOF` only after
a complete image), which hands it the other half, and closes the whole snapshot; it does not
panic: an open snapshot's `Close` returns nil (`backend.snapshot.Close.spec`), and only a failed
close reaches `lg.Panic`. (2026-11-06, `notes/begin-tok-plan.md`) The goroutine exits with the
`threadTok` `snapshot.Close` gives back, and the fork's fresh token is the caller's (`threadTok`).
(#88, the fix of `SaveDBFrom`'s receipt) The complete streams' txid is at most a bound `T` the snapshot's
read transaction names before the goroutine writes (`backend.snapOpenQ_le`), returned with its receipt
`⧖ T`: what the receiver's `SaveDBFrom` needs for the saved file's receipt. `T` is in the reader's
contract itself (`boltImageLe bs T` beside `boltImage bs D`), never a free-standing `∃ T, ⧖ T`. -/
abbrev newSnapshotReaderCloser.spec : Prop :=
  ∀ (lg sp : Loc) (D : backend.Data) (γ : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk lg ∗
      backend.snapOpenQ sp D γ (1 : Qp).half }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.newSnapshotReaderCloser)) (Val #lg))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.snapshot.ty) #sp)))
  {{ (rc : GoInterface), RET #rc; threadTok ∗ ∃ T : Nat, ⧖ T ∗
      (backend.snapOpenQ sp D γ (1 : Qp).half -∗
        backend.readerStreams rc (fun bs => backend.boltImage bs D ∧ backend.boltImageLe bs T) ∗
        io.rcCloseOk rc) }}

end spec

end EtcdGrove
end Perennial
