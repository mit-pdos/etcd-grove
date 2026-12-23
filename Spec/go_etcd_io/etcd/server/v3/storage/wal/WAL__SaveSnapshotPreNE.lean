/- Lean-first (no Rocq counterpart).

`w.SaveSnapshot(sp)` on `Create`'s `w` before the rename, its errors witnessed (2026-12-11, `wal.Create.specNE`'s;
`notes/specs-only/ledger.md`): `WAL.SaveSnapshot.spec`'s state `pre` (proved as `WAL.SaveSnapshot.wp_proofPre`) over a
writer called only with bytes (`io.writerStreamPNE`, as `WAL.sync.specPreL`'s), the fdatasync's failure keeping its
witness `¬ FsNoErrIno` (`walPreSyncOk`'s): an error is the writer's broken state `B` (whose witness the client's
stream carries, `os.File.writerStreamINE`) or the fdatasync's, with the witness.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__SaveSnapshot
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__cutPre

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNE (Mr : WalMarshal) : Prop :=
  ∀ (w lg : Loc) (dir : GoString) (mds : GoSlice) (md : List w8) (e lt f : Loc) (snapi enti : w64)
    (W : List w8 → IProp GF) (B : List w8 → List w8 → IProp GF) (S : List w8 → IProp GF)
    (lim : Nat) (out pend : List w8) (c : w32) (sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool),
  sm.Index' = W64 0 ∨ cs = true → (out ++ pend ++ snapFrame Mr c sm al).length ≤ lim → lim < 2 ^ 47 →
  walPreSyncOk f W S → walPreSeekOk f W lim →
  ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ lim) W B -∗
  {{ globalAddr go_etcd_io.etcd.server.v3.storage.wal.SegmentSizeBytes ↦□ (W64 64000000) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ (null : Loc) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
      encEnv ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗
      walPreIn w lg dir mds md e lt f snapi enti ∗ ownEncoder e (wal.fileWi f) c pend ∗
      W out ∗ walSnapAt Mr sp sm al cs }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
      go!"SaveSnapshot")) (Val #sp))
  {{ (err : GoInterface), RET #err;
      ∃ (snapi' enti' : w64), walPreIn w lg dir mds md e lt f snapi' enti' ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ (null : Loc) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
      ⌜(snapi' = snapi ∨ snapi' = sm.Index') ∧ (enti' = enti ∨ enti' = sm.Index')⌝ ∗
      ((⌜err = GoInterface.nil⌝ ∗
          ownEncoder e (wal.fileWi f) (hash.crc32.crc32c c (Mr.encSnap sm al)) [] ∗
          S (out ++ pend ++ snapFrame Mr c sm al)) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ ∃ (c' : w32) (pend' : List w8),
          ownEncoder e (wal.fileWi f) c' pend' ∗
          ((∃ a b : List w8, B a b) ∨ (⌜¬ Fs.FsNoErrIno⌝ ∗ ∃ o : List w8, W o)))) }}


/-- **`specPreNE` over any snapshot predicate `Sv`**, which the call gives back (2026-12-12, pbfrac; as
`SaveSnapshot.specS`). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNES (Mr : WalMarshal)
    (Sv : Loc → SnapshotMetadataM → Bool → Bool → IProp GF) : Prop :=
  ∀ (w lg : Loc) (dir : GoString) (mds : GoSlice) (md : List w8) (e lt f : Loc) (snapi enti : w64)
    (W : List w8 → IProp GF) (B : List w8 → List w8 → IProp GF) (S : List w8 → IProp GF)
    (lim : Nat) (out pend : List w8) (c : w32) (sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool),
  sm.Index' = W64 0 ∨ cs = true → (out ++ pend ++ snapFrame Mr c sm al).length ≤ lim → lim < 2 ^ 47 →
  walPreSyncOk f W S → walPreSeekOk f W lim →
  ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ lim) W B -∗
  {{ globalAddr go_etcd_io.etcd.server.v3.storage.wal.SegmentSizeBytes ↦□ (W64 64000000) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ (null : Loc) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
      encEnv ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗
      walPreIn w lg dir mds md e lt f snapi enti ∗ ownEncoder e (wal.fileWi f) c pend ∗
      W out ∗ Sv sp sm al cs }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
      go!"SaveSnapshot")) (Val #sp))
  {{ (err : GoInterface), RET #err; Sv sp sm al cs ∗
      ∃ (snapi' enti' : w64), walPreIn w lg dir mds md e lt f snapi' enti' ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ (null : Loc) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
      ⌜(snapi' = snapi ∨ snapi' = sm.Index') ∧ (enti' = enti ∨ enti' = sm.Index')⌝ ∗
      ((⌜err = GoInterface.nil⌝ ∗
          ownEncoder e (wal.fileWi f) (hash.crc32.crc32c c (Mr.encSnap sm al)) [] ∗
          S (out ++ pend ++ snapFrame Mr c sm al)) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ ∃ (c' : w32) (pend' : List w8),
          ownEncoder e (wal.fileWi f) c' pend' ∗
          ((∃ a b : List w8, B a b) ∨ (⌜¬ Fs.FsNoErrIno⌝ ∗ ∃ o : List w8, W o)))) }}


/-- **On an owned snapshot** (`walSnapOwnAt`, given back owned; 2026-12-12, pbfrac). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNEOwned (Mr : WalMarshal) : Prop :=
  go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNES (GF := GF) (hG := hG) Mr (walSnapOwnAt Mr)

/-- **On an owned snapshot, its conf state pointer pinned at `pc`** (`walSnapOwnAtP Mr pc`; 2026-12-12, pinsnap,
ledger 2026-12-12 G8): `specPreNEOwned` is its existential form. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNEOwnedAt (Mr : WalMarshal) : Prop :=
  ∀ pc : Loc,
  go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specPreNES (GF := GF) (hG := hG) Mr (walSnapOwnAtP Mr pc)
end spec

end EtcdGrove
end Perennial
