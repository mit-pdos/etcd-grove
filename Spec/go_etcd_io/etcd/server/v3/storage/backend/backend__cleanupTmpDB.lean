/-
`b.cleanupTmpDB(tmpdb, tdbp)` (`backend.go:556`, landing 2a, `notes/defrag-proof/plan.md`): closes the
defragmentation's temporary database and removes its file, logging (zap's `Logger.Error`) a failure of
either. Called on every failed or aborted defragmentation (`defragBlocking`, `defragNonBlocking`,
`finishDefrag`).

The temporary database open, with the closer token (`DB.Close.spec` at the holder `tok`, which says
nothing of the file: it is removed next), or closed already (`dbClosed`, from an earlier `Close`:
`DB.Close.spec` at `closed`, 2026-12-18); its handle and its inode either way. Its file at `tdbp = d/bn`: the directory `d`'s
shared path, the active ticket and claim on the name `bn` (holding no directory: `createDefragTmpDB`'s file, or nothing)
and a share `qc` of the call permission (`os.RemoveAll.specFileWith`: the name holds no directory; any share since
2a-bis, ledger 2026-12-18). The logger: the backend's
`lg` field and its logger. Post: the path and the call permission back, the claim on `bn` with some of the
entries it held (the file still there or gone). The closed case covers `finishDefrag`'s calls after
`tmpdb.Close()` (`backend.go:587,593`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Spec.go_etcd_io.bbolt.Api
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpCell
public import Spec.os.RemoveAll
public import Spec.os.RemoveAllFileS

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
    (b lg tmpdb : Loc) (γt : bbolt.BoltName) (i : Ino) (d bn : GoString) (j : Ino) (R : Roots) (qd qc : Qp)
    (h : NamesH) (m : Option GName) (h2 : NamesH),
  NameOk bn → (∀ J, h.cur !! bn ≠ some (.dir J)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗
      bbolt.isBolt tmpdb γt ∗ bbolt.boltIno γt i ∗ (bbolt.boltCloser γt ∨ bbolt.dbClosed γt) ∗
      osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osNames j (.only [bn]) (.own (tmpQ m)) h ∗ tmpRest m j bn h h2 ∗ osCallPerm (callKey R d) qc }}
    (App (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"cleanupTmpDB")) (Val #tmpdb))
      (Val #(child d bn)))
  {{ RET #(); osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      ∃ h' : NamesH, osNames j (.only [bn]) (.own (tmpQ m)) h' ∗ tmpRest m j bn h' h2 ∗ ⌜EntsSub h'.cur h.cur⌝ }}

end spec

end EtcdGrove
end Perennial
