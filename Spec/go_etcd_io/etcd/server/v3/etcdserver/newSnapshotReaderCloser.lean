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
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotExact
public import Proof.io.ExactReader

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
committed data `D`, measured (`backend.measuredShare`: its image has `size` bytes and its txid is at
most `T`; consumed: the goroutine streams it, then closes it): the pipe's reader, of at most `size`
bytes, which are a bbolt image of `D` with a txid at most `T` once all are read (`io.exactReader`),
and whose `Close` returns (`io.rcCloseOk`, which `snap.NewMessage` takes; sweep repairs 1,
S1, 2026-11-08), both given for the other half, which the caller has once it has read the snapshot's
`Size` (`io.PipeExact.ends`). The goroutine writes the snapshot into the pipe (`WriteTo`),
closes the pipe's writer with `WriteTo`'s error, and closes the whole snapshot with the half the
reader gave; it does not
panic: an open snapshot's `Close` returns nil (`backend.snapshot.Close.spec`), and only a failed
close reaches `lg.Panic`. (2026-12-28) Nothing is said of what the reader's `io.EOF` means: Go's
`CloseWithError(io.EOF)` ends the stream as a clean close does, so an early `io.EOF` is not excluded by
the pipe; the message's exact-size reader turns it into `ErrShortRead` (`snap.NewMessage`;
`notes/axiom-review/pipe-close-eof.md`). (2026-11-06, `notes/begin-tok-plan.md`) The goroutine exits with the
`threadTok` `snapshot.Close` gives back, and the fork's fresh token is the caller's (`threadTok`). -/
abbrev newSnapshotReaderCloser.spec : Prop :=
  ∀ (lg sp : Loc) (D : backend.Data) (γ : GName) (T size : Nat), 0 < size →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk lg ∗
      backend.measuredShare sp D γ (1 : Qp).half T size }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.newSnapshotReaderCloser)) (Val #lg))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.snapshot.ty) #sp)))
  {{ (rc : GoInterface), RET #rc; threadTok ∗
      (backend.snapOpenLe sp D γ (1 : Qp).half T ={⊤}=∗
        io.exactReader rc size (fun bs => backend.boltImage bs D ∧ backend.boltImageLe bs T) ∗
        io.rcCloseOk rc) }}

end spec

end EtcdGrove
end Perennial
