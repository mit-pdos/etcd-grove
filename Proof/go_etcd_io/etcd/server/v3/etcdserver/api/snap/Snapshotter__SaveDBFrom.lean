/-
Trust boundary: `snap.Snapshotter.SaveDBFrom` (an axiom; see `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__SaveDBFrom.lean`). rafthttp stage 7e, 2026-10-25, D42. **D22's interface, settled by the user for the D22 owner (2026-10-25).**
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__SaveDBFrom
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/- **Trust boundary**: `(*Snapshotter).SaveDBFrom(r, id)` (`snap/db.go:39-98`) copies `r` to its end into a temporary file, fsyncs it and links it to the index's path (`os.Link`) (or keeps a file already there), the directory's ghost steps as the spec's header says. What would discharge it: `snap/db.go` translated with the file system's model (D22). (S5, 2026-11-18) The invariant's files are concrete file-extension state (`backend.fileAt`): at the link of an index the directory has never saved (`E` has it not), the ghost step takes the index's free name from the invariant (`snapFree`: the claim on it, naming no file) and puts back the file holding the image of `D` (`fileAt`, the claim with the file: what a model body does under that claim, creating the file, writing the stream's bytes, syncing; the temporary file is the body's scratch, under a `tmp*` name whose claim is the invariant's alone (`snap.snapDirOwn`, the claim on the directory's names but `db` and the canonical ones, which `snapDirInvH` holds; claim #34, 2026-11-23: until then no one's), the body's create and remove of it steps on that claim, so a body realizing the spec writes under the index's name); at a kept file nothing. So the axiom consumes the exclusive claim it fills and makes none: it cannot give a second file at a name. (F1, 2026-12-04, coordinator-E's OK on #50 7402337024) The body's steps on the `tmp*` name, the invariant's claim (`snap.snapDirOwn`), are a regular file's create (`os.CreateTemp(s.dir, "tmp")`, `db.go:42`, `O_EXCL`) and its `remove` (`db.go:55,63`); its `os.Link` to the index's name (`db.go:62`) only reads it and writes the canonical name, which is not the claim's. None makes a directory, so the claim's no-directory fact (every crash keeping its committed entries leaves no name of it but `.touch` a directory) holds after the call as before (`notes/axiom-review/snapdirown-nodir.md`). (F1 option 2, 2026-12-04, coordinator-E's OK on #50 7426054433) The claim's name-length fact (every name of it holding something, in any crash keeping its committed entries, is at most 255 bytes) holds after the call as before: the one claimed name the body creates is `os.CreateTemp`'s `tmp` and at most 10 decimal digits (`os/tempfile.go:22-24`), at most 13 bytes. The handle carries the prefix's end (`snapDirOpen`), so the body never meets the invariant pinned, and it closes the invariant at its step's history with the open arm (`notes/axiom-review/snapdir-pin.md`).

((iii′), B4-R R4, 2026-12-05; Frans's approval via etcd-grove-03 #50 7439081520, coordinator-E 7439045295; **interim**,
until this axiom is proved from `snap/db.go`'s body over the file extension: the follow-up is recorded in
`notes/specs-only/ledger.md`, the entry "the trusted diff (α)+(iii′)" of 2026-12-05) The saved arm of the directory's files is settled
(`snapFileAt`: `backend.fileAtDurS`, `bbolt.fileHoldsMDurS`), so at the directory's sync this axiom's ghost step
puts the index's file there with no sync cut (`cut = none`) and its crash sizes known (`xs = some l`, each the
size), not only durable. **Why true of Go:** the body creates its file (`os.CreateTemp`, `db.go:42`: the extension's
create starts a file's `OsMeta` with `cut = none`), writes it, and syncs it with its bytes (`fileutil.Fsync`, the
extension's `wp_osFsync`: `lo = hi = size`, `xs := some [size]`, `cut` untouched: a body would use this spec of
Go's `Sync`, the one holding the bytes, not its alternative `wp_osFsyncB`, which sets a cut), before its `os.Link` and the directory's sync, which touch names, not the file's
`OsMeta`. A kept file (`ErrExist`) is one an earlier save made so, or one a crash left (`initMeta`: no cut, the crash
sizes the size). (coordinator-E #50 7439731848) The pending arm is settled too (`backend.fileAtPend` over
`fileHoldsMDurS`): the link's step puts the file there settled (true by the same reasons, before the link), and the
kept-file path's step from the pending arm to the saved one keeps the settled facts the pending file already has. It claims no `0 < length`: an empty stream of `∅` (`boltImage [] ∅`) saves an empty file.

(#88, 2026-12-06, coordinator-E 7453319411) **The saved file's receipt.** The file the ghost step puts in the
directory carries the receipt of its image's txid (`fileHoldsMDurS`'s `boltImageRcpt`). **Why true of Go:** the
saved bytes are the stream's rest `t`, read to its end through `Read` (`http.copyReadsOnly`, the premise: F1
below), with `Φ (r0 ++ t)`, so (the premise) `boltImage t D` and
`boltImageLe t T`; with the caller's `⧖ T` that is `boltImageRcpt t` (`bbolt.boltImageRcpt_of_le`, proved): the
axiom passes on a receipt the caller has, it mints none. A kept file's receipt is the invariant's already (in its pending arm too: a
file a crash left pending carries the receipt of the save that linked it). Until
then the premise asked only `boltImage t D` and the axiom minted the receipt for any stream, false
(`notes/axiom-review/savedbfrom-rcpt.md`, `examples/axiomcx/savedbrcpt`).

(#88 F1, 2026-12-06, coordinator-E #88 7454061123; `notes/specs-only/ledger.md`) **`io.Copy` reads the
stream only through `Read`: the premise `http.copyReadsOnly rd`.** `io.Copy` (`db.go:47`) calls the
source's `WriteTo` when it has one (go1.27.3 `io/io.go:410`), and the destination `*os.File`'s `ReadFrom`
(`:414`) unwraps an `*io.LimitedReader` and splices from a source with `SyscallConn`
(`os/zero_copy_posix.go:26`, `os/zero_copy_linux.go:68,124-129`), in place of `Read`, which
`http.streamReaderOk` alone specifies. Until then such a reader refuted the triple (a panicking method, a
negative count, or bytes other than the stream's saved, which brought back the minted receipt):
`notes/axiom-review/savedbfrom-tform.md`, `savedbfrom-copyreads.md`, `examples/axiomcx/savedbwriteto`,
`examples/axiomcx/savedbcopyreads`. etcd's caller meets it: the server's request body, once it has yielded
a byte, is `copyReadsOnly` (`http.bodyStream`; `examples/axiomcx/srvbodytypes`). -/
/-- `snap.Snapshotter.SaveDBFrom.spec` from its trust-boundary axiom `snap.Snapshotter.SaveDBFrom.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N4, 2026-12-15; until then this was the axiom, documented
above). -/
theorem snap.Snapshotter.SaveDBFrom.wp_proof [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions] :
    snap.Snapshotter.SaveDBFrom.spec (GF := GF) (hG := hG) := by
  intro ss sd rd Src Pre Φp e r0 id D γd γh q img Rm T Himg
  wp_start as Hpre
  wp_apply (snap.Snapshotter.SaveDBFrom.implOk ss sd rd Src Pre Φp e r0 id D γd γh q img Rm T Himg) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
