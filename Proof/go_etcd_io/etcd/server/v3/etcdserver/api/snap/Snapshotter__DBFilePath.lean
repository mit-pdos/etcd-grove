/-
Trust boundary: `snap.Snapshotter.DBFilePath` (an axiom; see
`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__DBFilePath.lean`). D22 S-f,
2026-10-19; `notes/decisions.md`, "D22 S-f carried out".
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__DBFilePath
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/- **Trust boundary** (D22 S-f): `DBFilePath(id)` reads the snapshotter's directory
(`fileutil.ReadDir`) and returns `dbFilePath(id)` (`filepath.Join(dir, "%016x.snap.db")`) if that
file exists (`fileutil.Exist`), else `ErrNoDBSnapshot` (an `errors.New` error, after a warning on
the snapshotter's logger), or the directory read's `*os.PathError`; it writes nothing. What would
discharge it: translating `snap/db.go` with its body over specs of `fileutil.ReadDir`,
`fileutil.Exist` and `filepath.Join` (a file-system model). (S5, 2026-11-18) Over the concrete `backend.fileAt` (the claim on the name with the file), which
it gives back unchanged: it reads the directory, creating nothing.

((α), B4-R R4, 2026-12-05; approved by Frans via etcd-grove-03 #50 7439081520, coordinator-E 7439080696) Over the
name's claim only (`backend.nameAtFQH`, at any fraction `q`), given back unchanged, in place of the whole
`backend.fileAt`. **The ground:** `DBFilePath` (`snap/db.go`) reads the directory (`fileutil.ReadDir(s.dir)`:
`os.Open` of the directory, `Readdirnames`, a sort) and stats the name (`fileutil.Exist(fn)`: `os.Stat`, which
follows the path to the entry and reads its inode's attributes); it never opens, reads or writes the file, and
writes nothing. So the file's content and metadata (`fileHoldsM*`, durable or settled, its sync bookkeeping) are
untouched and stay with the caller, framed; the name's claim, at whatever fraction the caller has, is what lets it
find the file there (`h.cur !! b = some (.file i)`: the success case). An error is the directory read's
(`¬ dirReadOk ss`), as before. -/
/-- `snap.Snapshotter.DBFilePath.spec` from its trust-boundary axiom `snap.Snapshotter.DBFilePath.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N4, 2026-12-15; until then this was the axiom, documented
above). -/
theorem snap.Snapshotter.DBFilePath.wp_proof [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
    [_root_.Perennial.io.fs.Assumptions] :
    snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG) := by
  intro ss sd id q j b h i
  wp_start as Hpre
  wp_apply (snap.Snapshotter.DBFilePath.implOk ss sd id q j b h i) $$ [$Hpre]
  iintro %p %err ⟨Hfs, Hor⟩
  iapply HΦ
  iframe Hfs
  icases Hor with (%Hok | ⟨%Herr, ⟨%pe, %Hty⟩, #Hfmt⟩)
  · ileft; ipureintro; exact Hok
  · iright
    isplitr
    · ipureintro; exact Herr
    · iexact Hfmt

end proof

end EtcdGrove
end Perennial
