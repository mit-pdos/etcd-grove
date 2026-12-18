/-
`b.cleanupTmpDB(tmpdb, tdbp)` (`backend.go:556`, landing 2a, `notes/defrag-proof/plan.md`): closes the
defragmentation's temporary database and removes its file, logging (zap's `Logger.Error`) a failure of
either. Called on every failed or aborted defragmentation (`defragBlocking`, `defragNonBlocking`,
`finishDefrag`).

The temporary database open: its handle, its inode and the closer token (`DB.Close.spec` at the holder
`tok`, which says nothing of the file: it is removed next). Its file at `tdbp = d/bn`: the directory `d`'s
shared path, the whole claim on the name `bn` (holding no directory: `createDefragTmpDB`'s file, or nothing)
and the whole call permission (`os.RemoveAll.specSubS` with no claims below). The logger: the backend's
`lg` field and its logger. Post: the path and the call permission back, the claim on `bn` with some of the
entries it held (the file still there or gone). Not covered: a temporary database already closed
(`finishDefrag`'s calls after `tmpdb.Close()`, `backend.go:587,593`), which needs bbolt's `DB.Close` on a
closed database (SpecPlan's `dbClosed`; not in the main tree's `DB.Close.spec`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Spec.go_etcd_io.bbolt.Api
public import Spec.os.RemoveAll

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

/-- `b.cleanupTmpDB(tmpdb, d/bn)`: see the file header. -/
abbrev backend.backend.cleanupTmpDB.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (b lg tmpdb : Loc) (γt : bbolt.BoltName) (i : Ino) (d bn : GoString) (j : Ino) (R : Roots) (qd : Qp)
    (h : NamesH),
  NameOk bn → (∀ J, h.cur !! bn ≠ some (.dir J)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗
      bbolt.isBolt tmpdb γt ∗ bbolt.boltIno γt i ∗ bbolt.boltCloser γt ∗
      osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osNames j (.only [bn]) (DFrac.own 1) h ∗ osCallPerm (callKey R d) 1 }}
    (App (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"cleanupTmpDB")) (Val #tmpdb))
      (Val #(child d bn)))
  {{ RET #(); osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
      ∃ h' : NamesH, osNames j (.only [bn]) (DFrac.own 1) h' ∗ ⌜EntsSub h'.cur h.cur⌝ }}

end spec

end EtcdGrove
end Perennial
