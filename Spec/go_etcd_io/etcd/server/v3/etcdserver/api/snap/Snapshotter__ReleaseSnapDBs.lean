/-
`ss.ReleaseSnapDBs(sn)` (`server/etcdserver/api/snap/snapshotter.go:45-72` at the etcd pin; names
only; wal-link L2, 2026-11-17): the snapshot directory's `.snap.db` files below the snapshot's index
removed. The trust boundary (an axiom, `Proof/.../snap/Snapshotter__ReleaseSnapDBs.lean`); why it is
true of the Go code in the docstring below. Reviewed twice (`notes/axiom-review/releasesnapdbs.md`:
the first text refuted, this one surviving the second round). Lean-first (no Rocq counterpart);
`storage.storage.Release`'s callee.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.raft.v3.InvPb
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI snap go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`ss.ReleaseSnapDBs(sn)`**: `sn`'s metadata read at index `i = md.Index` (a nil `Metadata`
reads `0`), the snapshot directory's invariant at any removal facts and holds `Rm` (`SnapRel`), with `Rm j` for every
`j < i`: `nil`, or an error when the directory cannot be opened or listed (`¬ dirReadOk ss`; the clause stays only until
the function is proved over the file model, where the premise that no I/O fails does its work and `dirReadOk` goes).

What Go does: it opens and lists `ss`'s directory (the only errors), and removes each entry whose
name ends in `.snap.db` and whose prefix parses as a base-16 `uint64` below `i`
(`strconv.ParseUint(prefix, 16, 64)`), canonical or not, an empty directory of such a name included;
a failed removal (a non-empty directory, I/O) is logged and skipped, not returned
(`examples/axiomcx/releasesnapdbs`, `TestAttackNames`). Why the statement is true of it:
* A canonical name is `snapDBPath sd j` (`sd` the snapshotter's `dir`, `isSnapshotter ss sd`;
  wal-link, 2026-11-19, until then the opaque `snapDBPath ss`, `notes/snapdir-crossworld.md`). Such a file is in the invariant's `M`, or
  its index is saved and out of `M`, and then the invariant has a slot for it (`rafthttp/SnapSlot.lean`, 2026-12-28; until then a
  release between a take and its rename removed the taken file, and the text was false:
  `notes/axiom-review/releasesnapdbs-held.md`). *Held* or *moved* (from the take until the rename is durable), the slot has the
  taker's hold, which contradicts `Rm j` (`SnapRel.hold_rm`): this function's premise `Rm j` cannot be met, so no caller runs
  it at an index above `j` in that window. *Gone* (removed, or renamed durably), the slot has the whole claim on the name; a
  file is there only if a later save linked it, and its removal is a step on that claim. So Go
  removes only files in `M` or of gone slots, below `i`. At each removal from `M` the file leaves it, its name's claim goes
  into a gone slot with its removal fact
  `Rm j` (given), and its index joins the saved `E` if it was pending (linked by a `SaveDBFrom` not
  yet past its directory sync, D6-T6 2026-11-25: the name may reappear after a crash, an orphan
  later releases remove; `nonissues/etcd-snapdb-removed-before-dirsync.md`); a file whose removal failed leaves `M` too (forgetting its `fileHolds` is sound; a
  later `SaveDBFrom` of `j` keeps the file, `j` saved already). A file linked by a concurrent
  `SaveDBFrom` after the listing is not removed and joins `M`.
* A non-canonical name (`5.snap.db`, 19 digits, uppercase hex) and an empty directory of such a
  name: the claim on every such name of the directory is the invariant's (`snap.snapDirOwn`, the
  claim on all the names but `db` and the canonical ones, which `snapDirInvH` holds for good; claim
  #34, 2026-11-23: until then an environment clause of the opaque `snapDirOwn`), and the claims of a
  directory are disjoint, so no one else holds a claim on such a name, and no proof's resource
  records a file there or a path through it. A removal is a step on the invariant's claim, which
  the body updates (its history is existential). (F1, 2026-12-04, coordinator-E's OK on #50 7402337024) A
  removal (`os.Remove(filepath.Join(s.dir, filename))`, `snapshotter.go:65`) only leaves a name absent, so the
  claim's no-directory fact (every crash keeping its committed entries leaves no name of it but `.touch` a
  directory) holds after the call as before; with it, the empty-directory case does not arise. A removal also keeps the claim's
  name-length fact, and the handle's `snapDirOpen` means the invariant is never pinned during the call
  (F1 option 2, `notes/axiom-review/snapdir-pin.md`; 2026-12-28: by the share, below). The file system has no fd-relative operation
  (`openat`, `os.Root`) by which a handle on a removed directory could be written.
* Nothing else is touched: `tmp*` files (a concurrent `SaveDBFrom`'s, under the invariant's claim),
  `*.snap`, the backend's `db` (`OpenSnapshotBackend`'s rename target) do not end in `.snap.db`.
* **The share comes back** (2026-12-28; coordinator-E, #102 8138960612): the caller lends `snapDirShare γh q`, a share of
  the directory's open pin, for the call. While it is out no restart's clean runs (`snapPin`, `snapPinG`: a pinned claim
  disagrees with a share), and the function lists and removes in the calling goroutine, so nothing of it runs after its
  return, errors included. In etcd it runs only in the apply jobs (`applySnapshot`, `snapshot`), which `sched.Stop()`
  finishes before the server stops.
The post does not say that the files below `i` are gone (a removal may fail silently): the caller
gets nothing but the invariant kept. -/
abbrev snap.Snapshotter.ReleaseSnapDBs.spec : Prop :=
  ∀ (ss sn mp : Loc) (sd : GoString) (dq dq' : DFrac) (md : SnapshotMetadataM) (γd γh : GName) (q : Qp)
    (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter ss sd ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
      snapDirInvG sd γd γh img Rm ∗ snapDirShare γh q ∗
      □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ Rm j) }}
    (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"ReleaseSnapDBs")) (Val #sn))
  {{ (err : GoInterface), RET #err;
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗ snapDirShare γh q ∗
      ⌜err = GoInterface.nil ∨ ¬ dirReadOk ss⌝ }}

end spec

end EtcdGrove
end Perennial
