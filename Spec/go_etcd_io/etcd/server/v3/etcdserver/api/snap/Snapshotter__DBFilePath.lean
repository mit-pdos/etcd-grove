/-
`snap.Snapshotter.DBFilePath(id)` (`etcdserver/api/snap/db.go`; with its body since 2026-12-10): the path of the
database snapshot of index `id` if the file exists, else an error (the snapshot directory
unreadable, or no such file: `ErrNoDBSnapshot`, with a warning). The trust boundary from D22 S-f (
2026-10-19) until smallax (2026-12-10, #92), proved in `Proof/.../snap/Snapshotter__DBFilePath.lean`. Lean-first (no Rocq
counterpart); the vocabulary is `Proof/.../snap/Defs.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Spec.fmt.ErrorOk
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI snap

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- `ss.DBFilePath(id)`, `ss` a snapshotter of the directory `sd`, the name of index `id`'s file
held (naming the file `i`): `snapDBPath sd id` (`dbFilePath(id)`, a join with `s.dir`) and nil, or
an error `fmt` can format, the directory's read having failed (`¬ dirReadOk ss`: D22 receiver
epochs, S8d, 2026-10-24; with the file there, `ErrNoDBSnapshot` is not returned). (wal-link,
2026-11-19, approved by the user via etcd-grove-03: over the directory `sd` of the snapshotter's
`dir` field, `isSnapshotter ss sd`; until then over the opaque `snapDBPath ss`,
`notes/snapdir-crossworld.md`.) The error is
`fmtErrorOk` (fmt soundness 2, 2026-11-18: until then `fmt.argOk`, which no longer says it has
`Error() string`, what `Errorf`'s `%w` of it needs).

((α), B4-R R4, 2026-12-05; approved by Frans via etcd-grove-03 #50 7439081520, coordinator-E 7439080696;
generalized in place) Over the name's claim only, at any fraction `q` (`backend.nameAtFQH`: the claim on
`snapDBPath sd id`'s name `b` in its directory `j`, at the history `h`, naming the file `i`), given back
unchanged; until then over the whole `backend.fileAt` (the claim with the file's content). `DBFilePath` reads
the directory and stats the name, and never opens the file, so the file's content and metadata stay with the
caller (a durable or settled file, `backend.fileAtDurS`, keeps its crash facts across the call).

(smallax, 2026-12-10, #92; `notes/specs-only/ledger.md`) Proved over `snap/db.go`'s body (until then a trust-boundary
axiom), with `snap`'s package initialization in the precondition (`isPkgInit`): the body calls `fileutil.ReadDir`,
`filepath.Join` and `fmt.Sprintf`, whose specs take their packages' initialization, which `snap`'s gives. -/
abbrev snap.Snapshotter.DBFilePath.spec : Prop :=
  ∀ (ss : Loc) (sd : GoString) (id : w64) (q : Qp) (j : Fs.Ino) (b : GoString) (h : Fs.NamesH) (i : Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter (GF := GF) ss sd ∗ backend.onFs (backend.nameAtFQH (snapDBPath sd id) q j b h i) }}
    (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"DBFilePath")) (Val #id))
  {{ (p : GoString) (err : GoInterface), RET (PairV #p #err);
      backend.onFs (backend.nameAtFQH (snapDBPath sd id) q j b h i) ∗
      (⌜err = GoInterface.nil ∧ p = snapDBPath sd id⌝ ∨
        (⌜err ≠ GoInterface.nil ∧ ¬ dirReadOk ss⌝ ∗ fmtErrorOk err)) }}

end spec

end EtcdGrove
end Perennial
