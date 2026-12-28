/-
`storage.OpenSnapshotBackend(cfg, ss, snapshot, hooks)` (`server/storage/backend.go`): the
database snapshot of `snapshot`'s index, which the transport saved in the snapshotter's
directory, renamed onto the backend's path (`cfg.BackendPath()`) and opened (`OpenBackend`). D22
S-f, 2026-10-19 (translated with its body; `notes/decisions.md`, "D22 S-f carried out").
Lean-first (no Rocq counterpart); `applySnapshot`'s callee (D22 S-j).

The pre: the snapshotter (`isSnapshotter`), the snapshot's `Metadata` field and its metadata
`md` (read, given back), the file at `snapDBPath sd md.Index` (`sd` the snapshotter's directory) holding `D` (`fileAt`, S5: the claim on
its name with the file), taken from D22 S-i's snapshot directory with the taker's `R'` (`snapHeld`,
sealed: wal-link L2, T1, 2026-11-17; until then the file's `fileHolds` itself, which a client could keep
across a `Release` that removes the file, `notes/axiom-review/releasesnapdbs.md`), the backend's path
the program's (`bPath γo`, the claim on its name, the old backend's) and `openPre` (`InvOpen.lean`, with `openMmapOk cfg` since 2026-10-29) for the hooks `hooks` as a
`backend.Hooks`. The post: on success the backend over `D` (`newPostK`, whose `backend.fkCl γ P D`
gives the no-compaction token if `D` records none, `mvcc.bkNoCmp_of_fkCl`, and the bit `backend.fkV`
at `true` if `D`'s compaction keys are well formed, `mvcc.fkCl_wf`; until
the backend-compaction stage, 2026-10-29, a separate wand `⌜noCmpData D⌝ -∗ bkNoCmp γ`) and the
snapshot's entry the program's, and the taker's `R'` back (the file has left the directory's path);
on an error (the file not found, the rename failed), with `nil` for the backend, the token and the
path back.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Perennial.ProgramLogic.Bounds
public import Proof.go_etcd_io.raft.v3.InvPb
public import Proof.go_etcd_io.raft.v3.PbContentOwn
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Image
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStepGive

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `OpenSnapshotBackend(cfg, ss, snapshot, hooks)`: the snapshot's database file renamed onto the
backend's path and opened (2026-10-31: the program keeping its right to the backend's path,
`os.Rename`'s restated post; until then the snapshot file's), or an error with nothing moved, the environment having failed the
snapshot directory's read or the rename (D22 receiver epochs, S8d, 2026-10-24). (D22 receiver epochs, S8a, 2026-10-24:
the creator's `K` for the fresh backend's payment rights, `OpenBackend`'s.) (2026-11-06,
`notes/begin-tok-plan.md`) Under `[ThreadBoundLe GF (2 ^ 29)]`, `OpenBackend`'s. (S5, 2026-11-18) The
backend path's entry is the claim on its name, naming the old backend `γo`'s file (`bPath`, until then
the opaque `pathOwn`); on success the new backend's claim (`OpenBackend`'s), on an error the old one
back. (wal-link, 2026-11-19, option B1; then approved by the user via etcd-grove-03, the directory
per execution) The snapshotter's directory is the data directory's (`isSnapshotter ss (snapDirOf
cfg.DataDir)`, `bootOk`'s; until then the opaque `snapDBPath ss` and an equation,
`notes/snapdir-crossworld.md`): the snapshot's file and the backend's are then names of one
directory, which `os.Rename` needs. (bkarea, 2026-11-22) For a data directory shorter than `2^60`
bytes, which `cfg.BackendPath()`'s proof needs (`filepath.Join`'s premise; `applySnapshot`'s callers
have it from the data directory that fits, `srvSnapRO`). (pin e94f33b50, 2026-11-25) The fork syncs the
snapshot directory after the rename (`syncDir`, with no error under `theFs`'s `FsNoErrAll`: the error
case is unchanged): on success the rename is durable (`renamedDur`). (bootstrap restart S4-A, 2026-12-02) The
metadata is held at its wire content `o` (`smOptCC`), whose model is `md`, for `RecoverSnapshotBackend`'s
(whose snapshot's conf state may carry unknown fields); until then `smOpt mp dq' md`. (B4-R R4 point 3, Q3,
2026-12-05, decided by etcd-grove-03, ledger) Generalized in place for a caller whose crash promise covers the two
names (the restart's keep slot): the rename's commit runs the caller's update `renStep src dst γo Qr` (`os.Rename.spec`'s),
and the new backend opens in any mode `bm` (`OpenBackend.spec`'s), its file input `newFileM` made by the caller's
continuation from `Qr is`, the file at the renamed inode `is` and the durable rename; the post's open part is
`newPostKM … bm.tagOf` and `openOutM … bm`. The plain caller's statement is `OpenSnapshotBackend.spec_plain`
(`OpenSnapshotBackendPlain.lean`, derived): today's. (B4-R R4 point 3, (F), 2026-12-05, decided by etcd-grove-03
#50 7437431476, ledger) The backend path's claim at code's fraction `c2` (`bPathQ`, back at `c2` on an error), the
caller's update adding its row's share `s2` (`fracRest c2 s2`), and the continuation over the renamed file at `c2`;
the snapshot file's claim stays whole in code (`snapHeld`, `renStep … none s2`): `DBFilePath`'s axiom takes the file
whole (`fileAt`). The plain caller is at `1 none`. ((a), 2026-12-05, etcd-grove-03 #50 7440876005, ledger) The
update receives the snapshot file as `snapHeld` keeps it (`renStep … (fun i => onFs (bbolt.fileHoldsMDurS i D)) Qr`:
settled, `os.Rename.spec`'s file predicate), and the continuation the renamed name with what the update leaves
(`fileAtI (backendPathOf …) c2 is Qr`); until then the file stayed with code (`Qr is -∗ fileAtI … c2 is D -∗ …`). ((J1),
2026-12-05, etcd-grove-03 #50 7442029890, ledger) Generalized in place with the backend path's directory `J` named
(`os.Rename.spec`'s): code's claim `bPathQ γo (backendPathOf …) c2 J` (back at `J` on an error), the update at `J`
(`renStep … J …`), the continuation over the renamed name at `J` (`fileAtI … c2 is J Qr`). ((O2′), 2026-12-05, provisional OK coordinator-E #50 7446561541, ledger) The
continuation's renamed name comes back durable (`fileAtID`: also `nameCrash h J b (durNamed is)` at code's own history
`h` of the claim), the directory synced past every entry of `h` (`syncDir` at `max (x + 1) h.next`), for the restart's
`renamed → open1` row. This matches Go: the rename is durable only after the directory's fsync, which `OpenSnapshotBackend` does
(`server/storage/backend.go:75`, `syncDir(filepath.Dir(cfg.BackendPath()))` right after the `os.Rename` of line 71;
`syncDir`, lines 128-133, `fileutil.Fsync` of the directory; the etcd pin `d60ae0595`). ((M1), 2026-12-05, decided by
coordinator-E #50 7447471832, ledger) The mode a family over the renamed inode (`bm : Fs.Ino → BMode`): a crash-mode
open's mode names its file's inode, which is the renamed `is` that the caller learns only from the rename inside the
call (`snapHeld` hides the snapshot file's inode); the open's pre at every mode of the family (`∀ is, openPre … (bm is)`),
the continuation's file input at `bm is`, and the success post at the renamed inode (`∃ is, newPostKM … (bm is).tagOf ∗
… ∗ openOutM … (bm is)`). The plain caller's family is constant (`fun _ => .plain`). (M′, #92 H7-restcrash
2026-12-09, design (B) approved by the coordinator via the H7 lead, ledger "M′") **(F) at the source**: the snapshot
file's name claim at code's fraction `c1` (`snapHeldQ … c1 F R'`, sealed: the claim, the name's durable crash
promise, and `F i`, what the caller lends of the file), the caller's update adding its row's share `s1`
(`fracRest c1 s1`, `renStep … s1 s2 J F Qr`), the error arm giving `snapHeldQ … c1 F R'` back; until then the file
was taken whole before the call (`snapHeld`, `renStep … none s2`), so a caller had to record the snapshot file as
removed before the rename was durable. A caller whose crash law keeps the snapshot's file and the rest of the claim
(the robust revival's lend, `F := True`) resolves a crash inside the call from the crashed tree. That resolution
rests on one environment assumption beyond the man pages: a crash keeps or loses the rename as a whole, never the
source gone with `db` still the old backend (the stock-ext4 configuration's journal-order assumption,
`examples/osfs/semantics/env_journal_order.go`: a rename is one logged metadata operation, kept or lost whole by a
crash; rename(2) promises atomicity to concurrent observers only, and fsync(2)'s NOTES only that the entry is not
durable before the directory's fsync; `nonissues/etcd-rename-crash-atomic-journal-order.md`: what Go relies on). The
plain caller is at `1 none` with the settled durable file (`snapHeldQ_one`: `snapHeld`; `spec_plain`'s statement
unchanged). ((a‴), #92 H7-lend 2026-12-09, ledger "`renStep`'s source directory") The snapshot file's directory `js`
named (`snapHeldQ … c1 js F R'`) and the caller's update given `js = J` (`⌜js = J⌝ -∗ renStep …`): the call proves it
(the two paths' common parent, `wp_osSharedAgree`, `osPathS_agree`), so that a caller keeping a share of the source's
claim at `js` (the robust revival's lend) can join it at the update; until then the directory was `snapHeldQ`'s own
existential. (2026-12-28) The snapshot file's claim is the
caller's once the rename took effect (`renStepG`, `os.Rename.spec`'s), and the continuation, run with the rename durable, is
a crash-token update that may also leave the caller a resource `Rp is`, given back on success: the snapshot directory's
slot of the moved file ends there, and the taker's hold comes back (`takenMoved_gone`). -/
abbrev storage.OpenSnapshotBackend.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γo : VDB)
    (R' : IProp GF) (c1 : Qp) (s1 : Option Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (c2 : Qp) (s2 : Option Qp) (J : Fs.Ino)
    (bm : Fs.Ino → BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr Rp : Fs.Ino → IProp GF)
    -- (data-r5 lead 14, ledger (7); I-B, I-L) the batch lock's view-indexed resource `Pr` and the hooks' certificate `Hk`,
    -- functions of the backend's names (`OpenBackend.spec`'s, backend-il item (i); `openPreR_of_openPre` at the trivial ones)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  -- (bkarea, 2026-11-22) a data directory shorter than `2^60` bytes (`BackendPath`'s, proved:
  -- `filepath.Join`'s premise)
  cfg.DataDir'.length < 2 ^ 60 →
  -- (bootstrap restart S4-A, 2026-12-02) the metadata at its wire content `o`, whose model is `md`
  (o.map SnapMetaC.model).getD metaZero = md →
  -- (M′) code's fraction `c1` of the snapshot file's name claim, the caller's share `s1`
  fracRest c1 s1 →
  -- (B4-R R4 point 3, (F)) code's fraction `c2` of the backend path's claim, the caller's row share `s2`
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γo (config.backendPathOf cfg.DataDir') c2 J ∗
      -- ((M1)) the open's pre at every mode of the family (the caller's at the renamed inode)
      (∀ is : Fs.Ino, openPreR cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P D W Pk K (bm is) Pr Hk) ∗
      -- (B4-R R4 point 3) the caller's update at the rename's commit (M′ (a‴): once the snapshot file's directory `js`
      -- is known to be the backend path's `J`), and the new open's file input after it
      (⌜js = J⌝ -∗ renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γo
        c1 s1 s2 J F Qr) ∗
      (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
        renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
        |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend)) (Val #cfg))
      (Val #ss)) (Val #sn)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
          ⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b⌝ ∗
          newPostKM γ P W Pk K b D ((bm is).at i0).tagOf Pr Hk ∗
          hooksAt b (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
          -- (B4-R R4 point 3) the open's mode's output (plain: the claim on the name and `dbOpts`; until then
          -- `bPath γ.db` alone)
          openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk ∗ R' ∗ Rp is ∗
          -- (2026-11-04, R2b-3c part 2) the backend's file is the backend path (`OpenBackend`'s)
          bFile γ (config.backendPathOf cfg.DataDir') ∗
          -- (pin e94f33b50, 2026-11-25) the rename onto the backend path is durable (the directory
          -- synced after it, `syncDir`): for the member's crash law (C-I1, T7)
          renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
            (config.backendPathOf cfg.DataDir')) ∨
       (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧
          ¬ (snap.dirReadOk ss ∧
            renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir'))⌝ ∗
          snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γo (config.backendPathOf cfg.DataDir') c2 J)) }}

/-- (I-B, W06) `storage.OpenSnapshotBackend.spec` preserving idle `rbOwnIn` (`newPostKMIn`). -/
abbrev storage.OpenSnapshotBackend.specIn : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γo : VDB)
    (R' : IProp GF) (c1 : Qp) (s1 : Option Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (c2 : Qp) (s2 : Option Qp) (J : Fs.Ino)
    (bm : Fs.Ino → BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr Rp : Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  (o.map SnapMetaC.model).getD metaZero = md →
  fracRest c1 s1 →
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γo (config.backendPathOf cfg.DataDir') c2 J ∗
      (∀ is : Fs.Ino, openPreR cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P D W Pk K (bm is) Pr Hk) ∗
      (⌜js = J⌝ -∗ renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γo
        c1 s1 s2 J F Qr) ∗
      (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
        renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
        |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend)) (Val #cfg))
      (Val #ss)) (Val #sn)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
          ⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b⌝ ∗
          newPostKMIn γ P W Pk K b D ((bm is).at i0).tagOf Pr Hk ∗
          hooksAt b (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
          openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk ∗ R' ∗ Rp is ∗
          bFile γ (config.backendPathOf cfg.DataDir') ∗
          renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
            (config.backendPathOf cfg.DataDir')) ∨
       (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧
          ¬ (snap.dirReadOk ss ∧
            renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir'))⌝ ∗
          snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γo (config.backendPathOf cfg.DataDir') c2 J)) }}

end spec

end EtcdGrove
end Perennial
