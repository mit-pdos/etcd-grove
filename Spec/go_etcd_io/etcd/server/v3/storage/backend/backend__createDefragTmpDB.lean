/-
`b.createDefragTmpDB()` (`backend.go:515`; #92 landing 2a, `notes/defrag-proof/plan.md`): creates the
defragmentation's temporary database. It takes the live database's directory (`filepath.Dir(b.db.Path())`),
creates a fresh file there (`os.CreateTemp(dir, "db.tmp.*")`), copies the backend's options (`*b.bopts`)
with an `OpenFile` returning that file, `Mlock` off and `NoSync` on, and opens it (`bolt.Open(tdbp, 0o600,
&options)`). If `Open` fails it closes the file, removes it (logging, zap's `Logger.Error`, a failed
removal) and returns the error.

Proved (`Proof/.../backend/backend__createDefragTmpDB.lean`, #92 landing 2a-bis: over `os.CreateTemp.spec` and
bbolt's `Open.spec` at the holder `file`). At the file extension's instances with `FsNoErrAll` (as `finishDefrag`'s):
`Open`'s error is then refuted (the name holds the file, the path fits). Its callers (`defragBlocking`,
`defragNonBlocking`, then `finishDefrag` and `cleanupTmpDB` with its result) use it.

Pre:
- `b.db` at a share `q` (the defragmentation's: `safeRangeDeleteMu`'s write side, or `b.mu`'s guard),
  given back; the live database's path through a **parameter triple** for the one `db.Path()`, which
  returns `child d bn0` under the caller's `Rp` (the caller discharges it with bbolt's `DB.Path.spec`, or, outside
  the batch lock, with `dfGen_path`, `DefragClo.lean`: gap 6);
- the options: `b.bopts`'s field, persistent (the backend never writes it after `newBackend`; `isBackend`
  holds no points-to of it yet: the caller provides it), and the options themselves at `dqo`
  (`optsAtNoErr`: what `Open` asks, the copy changing only `OpenFile`, `Mlock`, `NoSync`), given back,
  with `OptsM.ok`'s conditions but the `OpenFile` one (the copy's is the closure) and a logger bbolt may
  call;
- the backend's logger (`lg`'s field and `zapLoggerOk`);
- the directory `d`'s shared path and a share `qc` of its call permission (`os.CreateTemp`'s and `os.Remove`'s
  calls; 2a-bis B5: any share), given back;
- **the claim on the directory's free temporary names** `tmpIdle m j h` (`DefragTmp.lean`; untrusted:
  an honest claim the caller provides, which row 6 carves out of the snapshot directory's claim).
Post, on `nil`: the temporary database open, plain (no crash record), empty, at the caller's namespace
`Nt` and level `lt`: `isBolt tmpdb γt`, its inode `i` (`boltIno`), the closer token, the whole writer
right, unsynced, and all of the committed data, empty; its path `tdbp = child d bn`, `bn` a temporary name
(and a valid name), the path fitting (`PathFits`, 2a-bis B5), with the whole claim on `bn` naming the file `i`; the
claim on the other free names given back (`tmpNames j [bn] 1 _`, at some history: `os.CreateTemp`'s failed attempts
may have created files at other temporary names). The claim covers every temporary
name (`os.CreateTemp`'s spec needs it; ledger 2026-12-18): a caller merges `bn`'s back once the file is gone.
On an error: the claim on the free names back, at some history (a file created and its removal failed
stays). Either way no name of the claim becomes a directory in any crash (`os.namesNoDir`, `os.CreateTemp`'s; row 6c,
2026-12-19). Lean-first (no Rocq counterpart).
-/
module

public import Proof.errors.StorageError

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpCell
public import Spec.go_etcd_io.bbolt.Api
public import Spec.go_etcd_io.bbolt.Options
public import Spec.go_etcd_io.bbolt.Logger
public import Spec.os.OpenFileS
public import Spec.os.CreateTemp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Fs go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The options `createDefragTmpDB` copies**: `OptsM.ok`'s conditions but the default `OpenFile`
(the copy's is its own closure): read-write, the default page size, `MmapFlags` that OsFs maps, a pointer
logger. (`Mlock` is set off in the copy.) -/
def defragOptsOk (o : bbolt.OptsM) : Prop :=
  o.readOnly = false ∧ o.pageSize = W64 0 ∧
    (o.mmapFlags.toNat = 0 ∨ o.mmapFlags.toNat = bbolt.mapPopulate) ∧ bbolt.loggerPtrOk o.logger

/-- `b.createDefragTmpDB()`: see the file header. -/
abbrev backend.backend.createDefragTmpDB.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)]
    (b db lg bo : Loc) (q : Qp) (Rp : IProp GF) (dqo : DFrac) (o : bbolt.OptsM)
    (d bn0 : GoString) (j : Ino) (R : Roots) (qd qc : Qp) (h : NamesH) (m : Option GName)
    (Nt : Namespace) (lt : Nat),
  NameOk bn0 → defragOptsOk o → (↑Nt : CoPset) ## ↑osN →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      bF go!"db" b ↦{DFrac.own q} db ∗ Rp ∗
      {{ Rp }} (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Path")) (Val #()))
        {{ RET #(child d bn0); Rp }} ∗
      bF go!"bopts" b ↦□ bo ∗ bbolt.optsAtNoErr bo dqo o ∗
      (⌜o.logger = GoInterface.nil⌝ ∨ bbolt.boltLogger o.logger) ∗
      bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗
      osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      tmpIdle m j h }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"createDefragTmpDB")) (Val #()))
  {{ (tmpdb : Loc) (tdbp : GoString) (err : GoInterface), RET (PairV (PairV #tmpdb #tdbp) #err);
      bF go!"db" b ↦{DFrac.own q} db ∗ Rp ∗ bbolt.optsAtNoErr bo dqo o ∗
      osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (bn : GoString) (γt : bbolt.BoltName) (i : Ino) (ν : Nat) (hb h2 : NamesH),
          ⌜tdbp = child d bn ∧ defragTmpName bn ∧ NameOk bn ∧ PathFits (child d bn) ∧ hb.cur !! bn = some (.file i) ∧
            γt.ns = Nt ∧ γt.lvl = lt⌝ ∗
          bbolt.isBolt tmpdb γt ∗ bbolt.boltIno γt i ∗ bbolt.boltCloser γt ∗ bbolt.boltWr γt 1 false ∗
          bbolt.boltStateV γt 1 ∅ ν ∗
          osNames j (.only [bn]) (DFrac.own (tmpQ m)) hb ∗
          tmpRest m j bn hb h2 ∗
          ⌜m = none → ∀ n, os.namesNoDir j ((NameSet.only defragTmpList).diff []) h n →
            os.namesNoDir j (.only [bn]) hb n ∧ os.namesNoDir j ((NameSet.only defragTmpList).diff [bn]) h2 n⌝) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗ ∃ h' : NamesH, tmpIdle m j h' ∗
          ⌜m = none → ∀ n, os.namesNoDir j ((NameSet.only defragTmpList).diff []) h n →
            os.namesNoDir j ((NameSet.only defragTmpList).diff []) h' n⌝)) }}

end spec

end EtcdGrove
end Perennial
