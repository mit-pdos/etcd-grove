/-
`snap.Snapshotter.DBFilePath(id)` (`etcdserver/api/snap/db.go`): the path of the
database snapshot of index `id` if the file exists, else an error (the snapshot directory
unreadable, or no such file: `ErrNoDBSnapshot`, with a warning). Until KC-12 (2026-12-02) the trust
boundary (D22 S-f, 2026-10-19; an axiom); now proved with its body in
`Proof/.../snap/Snapshotter__DBFilePath.lean`. Lean-first (no Rocq counterpart); the vocabulary is
`Proof/.../snap/Defs.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Spec.fmt.ErrorOk
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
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

/-- `ss.DBFilePath(id)`, `ss` a snapshotter of the directory `sd`, the file of index `id` held
(holding `D`): `snapDBPath sd id` (`dbFilePath(id)`, a join with `s.dir`) and nil, or
an error `fmt` can format, the directory's read having failed (`¬ dirReadOk ss`: D22 receiver
epochs, S8d, 2026-10-24; with the file there, `ErrNoDBSnapshot` is not returned). (wal-link,
2026-11-19, approved by the user via etcd-grove-03: over the directory `sd` of the snapshotter's
`dir` field, `isSnapshotter ss sd`; until then over the opaque `snapDBPath ss`,
`notes/snapdir-crossworld.md`.) The error is
`fmtErrorOk` (fmt soundness 2, 2026-11-18: until then `fmt.argOk`, which no longer says it has
`Error() string`, what `Errorf`'s `%w` of it needs). (KC-12, 2026-12-02, `notes/specs-only/ledger.md`)
The package's initialization, `isPkgInit` of `snap`, as `SpecPlan`'s: the body calls `fileutil`, `fmt`
and `filepath`. (The proof never takes the error arm: under the file extension's `FsNoErrAll` the
directory read does not fail; `dirReadOk` stays opaque, `ReleaseSnapDBs`'s axiom names it.) -/
abbrev snap.Snapshotter.DBFilePath.spec : Prop :=
  ∀ (ss : Loc) (sd : GoString) (id : w64) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter (GF := GF) ss sd ∗ backend.fileAt (snapDBPath sd id) D }}
    (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"DBFilePath")) (Val #id))
  {{ (p : GoString) (err : GoInterface), RET (PairV #p #err);
      backend.fileAt (snapDBPath sd id) D ∗
      (⌜err = GoInterface.nil ∧ p = snapDBPath sd id⌝ ∨
        (⌜err ≠ GoInterface.nil ∧ ¬ dirReadOk ss⌝ ∗ fmtErrorOk err)) }}

end spec

end EtcdGrove
end Perennial
