/-
`os.Rename(oldpath, newpath)` (D22 S-f, 2026-10-19): the database file at `oldpath` moved to
`newpath`, replacing what was there, the only files the verified server renames
(`storage.OpenSnapshotBackend`'s received snapshot onto the backend's path). Over the backend's file
predicates in the tree's shared mode (`backend.fileAt`, `backend.bPath`, `backend.fileFree`,
`Proof/go_etcd_io/etcd/server/v3/storage/backend/InvBbolt.lean`); proved in `Proof/os/Rename.lean`
from the model (S5, 2026-11-18; until then an axiom over the abstract `srvFileHolds`, `pathOwn`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStepGive
public import Spec.fmt.Errorf
public import Code.os

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `os.Rename(src, dst)` of the file at `src` holding `D` onto `dst`, the name of an open
database's file (S5, 2026-11-18): `nil`, the file at `dst`. Over the tree's
shared mode (`fileAt`, `bPath`, `fileFree`: the claims on the two names), from the model
(`Proof/os/Rename.lean`'s `rename_fileNE`, a lemma, not a spec): no error, the semantics having no I/O error where a success exists
(`theFs`'s `FsNoErrAll`). The file at `dst` it replaces is the open database's, which keeps its
inode (`bClosed` after its `Close`). Until S5 an axiom over the abstract `srvFileHolds` and
`pathOwn`, with an error case `¬ renameOk src dst`. (wal-link, 2026-11-19, decided by etcd-grove-03,
option B1) The two names in one directory (`parentOf src = parentOf dst`): the model's rename needs
both in one root's tree (`SameRootR`, the per-root call model), which a spine of their common
directory gives (`osPathS_sameRoot`); the server's rename is in the snapshot directory
(`snap.snapDBPath`, `config.backendPathOf`). (pin e94f33b50, 2026-11-25) The rename's log entry
(`renamed src dst`: the log past it), for the directory sync after it to commit. (B4-R R4 point 3, Q3,
2026-12-05, decided by etcd-grove-03, ledger) The rename's commit lent to the caller: its update `renStep src dst γ
Qr` (`backend/RenStep.lean`), an `osAUnc` over fractions of the two claims, given the inode-level values the rename
finds, runs at the step that logs the rename, and its `Qr is` comes back with the file at the renamed inode `is`
(`fileAtI`); the plain caller passes `renStep_plain`. Until then the claims were held whole across the call.
((F), 2026-12-05, etcd-grove-03 #50 7437431476) Code holds the claims at fractions `c1`, `c2` (`fileAtQ`, `bPathQ`) and
gets them back at the same fractions; the caller's update adds its shares `s1`, `s2` (`fracRest`: `c + s = 1`, or
`c = 1` with no share: the plain caller), so that a caller whose row keeps a fraction of each claim across the call
(the restart's keep slot) can read the names at a crash. The two names distinct (`src ≠ dst`: the claims' validity
no longer separates them). ((a), 2026-12-05, etcd-grove-03 #50 7440876005; ledger) Generalized in place over the
moved file's predicate `F` (`fileAtQ src c1 F`; until then the plain `bbolt.fileHoldsM i D`): `os.Rename` passes the
file part to the caller's update at the commit (`renStep … F Qr`), and the renamed name comes back with what the update
leaves (`fileAtI dst c2 is Qr`); the plain caller passes the file through (`renStep_plain`, `Qr := F`). ((J1),
2026-12-05, etcd-grove-03 #50 7442029890; ledger) Generalized in place with the destination's directory `J` named: code's
claim on `dst` is in the directory `J` (`bPathQ γ dst c2 J`), the caller's update receives its lent claim at `J`
(`renStep … J F Qr`) and the renamed name comes back at `J` (`fileAtI dst c2 is J Qr`), so that a caller whose row keeps
a share of the claim in a directory it knows can join the two; a plain caller takes `J` from `bPath_bPathQ`.
(2026-12-28) Generalized in place: the source's claim is the caller's once the rename took effect (`renStepG … c1 …`),
and the post no longer says that code holds `src` free. In Go another call may link a file at `src` before this one
returns (a snapshot saved again while its first file is moved, `storage.OpenSnapshotBackend`), so code cannot keep it for
every caller. One that does keep the emptied name (the defragmentation) passes `renStep_give`, and gets
`fileFreeQ src c1` with `Qr is`. -/
abbrev os.Rename.spec : Prop :=
  ∀ (src dst : GoString) (F : Fs.Ino → IProp GF) (γ : VDB) (c1 c2 : Qp) (s1 s2 : Option Qp) (J : Fs.Ino)
    (Qr : Fs.Ino → IProp GF),
  parentOf src = parentOf dst → src ≠ dst → fracRest c1 s1 → fracRest c2 s2 →
  {{ fileAtQ (GF := GF) src c1 F ∗ bPathQ γ dst c2 J ∗ renStepG src dst γ c1 s1 s2 J F Qr }}
    (App (App (Val (@! _root_.Perennial.os.Rename)) (Val #src)) (Val #dst))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ ∃ is : Fs.Ino, fileAtI dst c2 is J Qr ∗
      renamed src dst }}

end spec

end EtcdGrove
end Perennial
