/-
`ss.SaveDBFrom(r, id)` (`etcdserver/api/snap/db.go:39-98`; names only; rafthttp stage 7b, D42,
2026-10-24, **D22's interface**: settled by the user for the D22 owner, 2026-10-25, D42; until
stage 7 its effect was inside the snapshot handler's axiom). It copies `r` to its end into a
temporary file (`io.Copy`, which reads until a `Read` returns `io.EOF`, then fsyncs; only through `Read` for a
reader of `http.copyReadsOnly`, the premise (#88 F1; go1.27.3 on Linux): see the axiom's docstring), and links it
to the index's path (`snapDBPath sd id`, `sd` the snapshotter's directory: `isSnapshotter ss sd`;
wal-link, 2026-11-19, until then the opaque `snapDBPath ss`, `notes/snapdir-crossworld.md`), or, when a file of that index is already there, keeps
that one (D22's finding 7: both are images of the committed state at `id`). Stated over any reader
of the stream contract (`http.streamReaderOk`: the snapshot handler's body after the envelope,
`http.bodyStream`), from what has been read `r0`, the rest's complete streams images of `D`
(`boltImage`) with the certificate `□ img id D`, and the snapshot directory's invariant
(`snapDirInvG`, `Proof/.../rafthttp/Net.lean`, D22 S-i): on success the rest was read to its end
(`Φ`) and the index is saved (`snapSaved`; its ghost steps on the directory (`snapDirBody`, D6-T6
2026-11-25): at the link, the index added to the files `M` with the file, pending (its name not yet
durable, `fileAtPend`; settled too, `fileHoldsMDurS`, since (iii′)'s pending arm, 2026-12-05); at the directory's sync that follows, on both paths (the link's and a kept
file's), the index added to the saved `E`, its file durable and settled (`fileAtDurS`: (iii′), 2026-12-05, no sync
cut and its crash sizes known; until then `fileAtDur`); nothing else at a kept file;
an index that `ReleaseSnapDBs` removed meanwhile is in `E` already. An index saved before and no longer in `M` has a slot in the
directory with the claim on its name (`rafthttp/SnapSlot.lean`, 2026-12-28): held, the file is still there and is kept;
moved or gone, the link puts the file in the slot, and nothing else changes. Until then the directory had no claim on such a name, and the text
was false of a second save of an index whose file had been renamed: `notes/axiom-review/savedbfrom-relink.md`). An error
reads some of it. On success the count `n` (`io.Copy`'s) is not negative (2026-10-25, stage 7e: the
handler adds it to a counter). The trust boundary (an axiom since the handler's proof, stage 7e).
Lean-first (no Rocq counterpart).

(Restart S6a, 2026-11-13: the axiom review's M2, then the user's decision via etcd-grove-81)
**The keep is atomic.** Upstream, `db.go` checks `fileutil.Exist(fn)` and renames later, with nothing
in between, and `os.Rename` replaces an existing file, so two concurrent saves of one index could both
rename, the second replacing a file the invariant holds in `M` (or one `snapDir_take` handed out)
with another writer's data: two members' images at one index can differ (a compaction in progress),
so the ghost step "nothing at a kept file" would have been false. The fork's `2eaeb872b`
(`nonissues/etcd-snap-savedbfrom-concurrent-rename.md`) links the temporary file to the path
(`os.Link`, which never replaces a file) and treats `ErrExist` as the kept file, then removes the
temporary file: exactly one save of an index puts its file in place, and the ghost steps above are
those of the code.

(2026-12-28; coordinator-E, #102 8138960612) **The call borrows a share of the open directory**
(`snapDirShare γh q`, `rafthttp/Net.lean`) and gives it back at its return, errors included. Until then the handle alone
(`snapDirInvH`, persistent), and the text was false of Go across a graceful restart in one process: a stopped member's
receive could still be copying into `tmpX` while the next incarnation's clean removed `tmp*`, a new receive's
`os.CreateTemp` drew `tmpX` again, and the old call then linked the new one's partly written file and returned `nil`
(`notes/specs-only/ledger.md`, 2026-12-28). With the share:
* **no clean runs during the call**: a clean pins the claim, which needs every share outside the invariant
  (`snapDirG_pin`), or follows a crash, after which the pin has a fresh name `γh`. So `tmpX` is this call's file from
  its `CreateTemp` to its `os.Link` and `os.Remove`: the directory's other writers do not touch it. They are, by name:
  `SaveDBFrom` itself (`tmp*`, created with `O_EXCL`, each call removing only its own; and `<index>.snap.db`, by
  `os.Link`), `ReleaseSnapDBs` (`*.snap.db`, removals), the backend (`db`: bbolt's opens and writes, the renames of
  `OpenSnapshotBackend` and `finishDefrag` onto it, `bootstrap`'s removals of it), the defragmentation (`db.tmp.*`) and
  `fileutil.IsDirWriteable` (`.touch`); a start's clean also removes `*.snap` files, which this revision of etcd no longer
  writes, and nothing here renames a file to `*.broken` (the WAL's repair does, in its own directory). None of the
  names but `SaveDBFrom`'s own starts with `tmp`;
* **if the call's `os.Remove` fails**, the temporary file stays, an orphan: harmless, since `os.CreateTemp` creates with
  `O_EXCL` and so never returns an existing name; a later start's clean removes it;
* **nothing of the call runs after its return**: it starts no goroutine (`copyReadsOnly` rules out a reader's own
  `WriteTo`). etcd's only caller is the snapshot handler, which registers the receive (`snapshotReceives.begin`) before
  the call, so `Transport.Stop` waits for it.

(#88, 2026-12-06, coordinator-E 7453319411; `notes/specs-only/ledger.md`, the entry of 2026-12-06)
**The saved file's receipt is the caller's.** The file the ghost step puts in the directory
(`fileHoldsMDurS`) carries the time receipt of its image's txid (`bbolt.boltImageRcpt`). The stream is
any reader's and `SaveDBFrom` parses nothing, so the receipt cannot come from the bytes: the caller
gives a bound `T` of the txid of every complete image (`backend.boltImageLe t T`, beside `boltImage t D`
in the premise) and `⧖ T`. For etcd it is the sender's read transaction's receipt, carried by the
snapshot request (`snapSReq`). Until then the axiom minted it for any stream, false of Go
(`notes/axiom-review/savedbfrom-rcpt.md`, `examples/axiomcx/savedbrcpt`: a reader of a crafted image of
txid `2^61` under `ReceiptBoundLe GF (2^60)`). The change only narrows: the spec before implies this one.
A receipt carried from another machine is sound under the conditions of the non-author review of
receipts' globality (also in `snapSReq`'s docstring):
1. **One distributed adequacy**: every machine of the theorem is proved under one `GooseGlobalGS`
   (`goose_dist_*`/`dist_soundness`, or one process), so `⧖` is the one counter of the steps of all
   machines and `receiptBound GF` one number; per-machine adequacy results composed would make a
   transferred `⧖` meaningless.
2. **Only counted steps mint `⧖`**: this axiom only consumes `⧖ T`, and the saved bytes are the stream's
   (`Φ (r0 ++ t)`, so `boltImageLe t T`; read through `Read` only, `http.copyReadsOnly`); no axiom produces `⧖ T` or
   `boltImageRcpt` from data or on receipt of a message.
3. **`T` is tied to the bytes by the sender** (the one that matters most): `T` is bound together with
   the stream's `Φ` (this premise; `snapSReq`'s clause), never a free-standing `∃ T, ⧖ T` with the
   txid relation supplied elsewhere.
4. **Kept persistently**: the saved file's receipt is `fileRcpt`'s "txid ≤ c with `⧖ c`"; `⧖` is
   never converted to `⧗`.
5. **A lower bound only**: `⧖ T` says the run's step count reached `T`, not a bound on the receiver's
   own steps or on the time since its restart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.net.http.Boundary
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI snap

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `ss.SaveDBFrom(rd, id)` (see the file header). -/
abbrev snap.Snapshotter.SaveDBFrom.spec : Prop :=
  ∀ (ss : Loc) (sd : GoString) (rd : GoInterface) (Src : List w8 → IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) (r0 : List w8) (id : w64) (D : backend.Data) (γd γh : GName) (q : Qp)
    (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (T : Nat),
  (∀ t, Φ (r0 ++ t) → backend.boltImage t D ∧ backend.boltImageLe t T) →
  {{ isSnapshotter (GF := GF) ss sd ∗ snapDirInvG sd γd γh img Rm ∗ snapDirShare γh q ∗
      http.streamReaderOk rd Src Pre Φ e ∗ http.ioEOF e ∗ Src r0 ∗ □ img id D ∗ ⧖ T ∗
      ⌜http.copyReadsOnly (GF := GF) rd⌝ }}
    (App (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"SaveDBFrom")) (Val #rd)) (Val #id))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err); http.errStrOk err ∗ snapDirShare γh q ∗
      ∃ t : List w8, Src (r0 ++ t) ∗
        (⌜err = GoInterface.nil⌝ -∗ ⌜Φ (r0 ++ t) ∧ 0 ≤ sint.Z n⌝ ∗ snapSaved γd id) }}

end spec

end EtcdGrove
end Perennial
