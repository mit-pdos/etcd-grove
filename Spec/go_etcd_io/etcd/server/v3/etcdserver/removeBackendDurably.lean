/-
`removeBackendDurably(cfg)` (`bootstrap.go:288-306`, the fork's): `os.Remove(cfg.BackendPath())`; an error that `Is`
`os.ErrNotExist` (any `ENOENT`) returns `nil`, another is returned; then `fileutil.OpenDir(filepath.Dir(bepath))`,
`fileutil.Fsync`, a log line and `Close`'s error. `bootstrap` calls it on a first start's leftovers, before it
`Discard`s an unsaved WAL (`bootstrap.go:93-101`). (hNS H7, N3: `notes/n3/h7-specs.md` §N3 rev. 5, with rev. 6's
premise `Fs.DirFits cfg.DataDir'`, coordinator-E #84 7505836826 item 6; ledger "hNS H7 N3", "N3/N8 rev. 6".) Proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/removeBackendDurably.lean`. Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import Spec.os.RemoveN
public import Spec.go_uber_org.zap.Defs
public import GooseLang.Ext.Fs.PathFitsLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

/-- The paths whose I/O `removeBackendDurably` does: the backend file and its directory. -/
def backendPathsOf [GooseExts] (dd : GoString) : GoString → Prop :=
  fun p => p = config.backendPathOf dd ∨ p = config.snapDirOf dd

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`removeBackendDurably(cfg)`** (bootstrap.go:288-306): the name `db` of the snapshot directory `J` removed and the
removal made durable by the directory's fsync, over the claim `(J, N)` (`N ∋ db`) of which code holds `q`, the rest
lent for the unlink. If `db` names nothing, nothing changes. If it names the file `i`, the unlink's outcome is
`os.Remove`'s (`rmFileOutN`). Under no I/O error on the backend path and the directory (`FsNoErrOn`), no error, and
a done unlink is committed (`osCommitLb n`, its index below `n`), so no later crash finds `db`. Without that, any
outcome Go allows: an error, or `nil` after a failed unlink that reported `ENOENT`. An error is one `fmt` formats.
The data directory fits (`Fs.DirFits`): `BackendPath()`'s length bound and the backend path's `PathFits`.
The file extension's instances are bound in the spec (as `storage.syncDir.spec`'s).
(hNS H7, N3, rev. 2, coordinator-E #84 7503842210; rev. 6's premise, #84 7505836826 item 6.) -/
abbrev removeBackendDurably.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (R : Roots) (J : Ino) (N : NameSet) (dq : DFrac)
    (qc q r : Qp) (h : NamesH) (Q : Option (Nat × Nat) → IProp GF),
  N.Mem go!"db" → q + r = 1 → Fs.DirFits cfg.DataDir' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      osInv ∗ osSharedInv R ∗ osPathS R (config.snapDirOf cfg.DataDir') dq J ∗
      osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) qc ∗ osNames J N (DFrac.own q) h ∗
      (⌜h.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜h.cur !! go!"db" = some (.file i)⌝ ∗
        osAUnc (osNames J N (DFrac.own r) h) (rmFileOutN J N go!"db" i h (DFrac.own r)) Q) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably)) (Val #cfg))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R (config.snapDirOf cfg.DataDir') dq J ∗
      osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) qc ∗
      ⌜err = interface.nil ∨ ¬ FsNoErrOn (backendPathsOf cfg.DataDir')⌝ ∗
      ((⌜h.cur !! go!"db" = none⌝ ∗ osNames J N (DFrac.own q) h) ∨
       ∃ (i : Ino) (o : Option (Nat × Nat)), ⌜h.cur !! go!"db" = some (.file i)⌝ ∗ Q o ∗
         rmFileOutN J N go!"db" i h (DFrac.own q) o ∗
         (⌜FsNoErrOn (backendPathsOf cfg.DataDir')⌝ -∗ ∃ n : Nat, osCommitLb n ∗ ⌜∃ x s, o = some (x, s) ∧ x < n⌝)) }}

end spec

end EtcdGrove
end Perennial
