/-
`(*wal.WAL).cut` over `fsExt` (W2 of `notes/wal-fsext-plan.md`). One spec (wal-fsfix2, 2026-11-20: the
former `cut.spec` and `cut.specNoErr` merged, as `Save.spec` in wal-link L1a), parameterised by the files
with no I/O error (`Sio`, `FsStepSat (NoIoErr Sio)`) and the lock and map premise at `Sio`
(`FsStepSat (NoMapLockErr Sio)`): the error arm only when `Sio` does not cover every inode (`walCov`).
Proved in `Proof/go_etcd_io/etcd/server/v3/storage/wal/WAL__cut.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleShared
public import GooseLang.Ext.Fs.FilteredSem

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable {Sio : IoSet} [FsStepSat (NoIoErr Sio)] [FsStepSat (NoMapLockErr Sio)]

/-- **`w.cut()`** (S/wal.go:875-965) of a handle with every record encoded (`rest = 0`): the tail
truncated at the encoder's offset and synced, a new segment named after the history's last index
started at the history's length (`cuts ++ [|H|]`), its headers (`Crc`, the metadata,
`State(w.state)`) encoded and synced, the directory fsynced; the history synced (`walSyncedLb
|H|`). The new handle's tail is the new segment (inode, ghost names and encoder offset fresh), its
stream (the headers) ending below `2 ^ 43` (the room a no-error spec needs, `walFreshRoom`; unit
`noioerr`).
*Error*, when `Sio` misses an inode (`¬ walCov Sio`): the handle lost. When `Sio` covers every inode, the
WAL directory fits (`DirFits dir`) and `Sio` covers its children's paths (the paths `cut` opens, renames and
locks: `N.tmp` and the new segment's name; `WalA.fits`/`covP`), and the one error left is the first flush's
`EFBIG`, the old tail's stream ending past `maxBytes`: the handle **stuck** (`walHandleSk`, unit
`wal-stuck`, `notes/wal-units/stuck.md`; the last arm). The bound on the pipeline's count (`h.pc`, the files the handle's pipeline
has handed over since this `Open`/`Create`, `walPipeH`): its `count` is a Go `int`, and its
`count % 2` (the next file's name) is a signed remainder (`Pipe.lean`); the caller supplies it
(W6: per-lifetime receipts, `notes/bounds-plan.md`). The cuts below `|H|` and `|H|` a cut position
(`walCutPos`: after a `Save` that wrote a record; and past the start, `0 < |H|`, which `walCutPos`
alone allows: the invariant's `WalAbsD.cutPos`, `ReadAll`'s): the new segment starts a new cut (`cutLay_abs`).
`w.state` the history's last hard state: the new segment's headers hold it (`cutHdrDs`). The cuts
increasing (the headers' state is `walLastHS` of the segments' concatenation, `segsOf_flatten`);
the metadata and the state's encoding below `2^42` bytes (the headers' frames below ext4's maximum
offset, `Seek`'s bound, and each record below the encoder's `2^47`, `encoder.encode.specG`). The old
tail's resize window may be open (`TailMetaW`: `Save` cuts after writing past the preallocated size, W6 log,
thirteenth session). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.cut.spec (P : WalPbIn GF) (Mr : WalMarshal) : Prop :=
  ∀ (R : Roots) (jr : Ino) (r : GoString) (w : Loc) (dir : GoString) (h : WalHS),
  h.rest = 0 → h.st = walLastHS (h.H.map WalOpG.toM) → h.pc + 2 < 2 ^ 63 →
  (∀ b ∈ h.cuts, b < h.H.length) → h.cuts.Pairwise (· < ·) →
  walCutPos (h.H.map WalOpG.toM) h.H.length → 0 < h.H.length →
  h.md.length + (Mr.encState h.st).length < 2 ^ 42 →
  (walCov Sio → DirFits dir ∧ ∀ b, Sio.path (child dir b)) →
  {{ WalFs.walAreaOk walCodec Mr R jr r ∗ walHandleIn P Mr w dir h TailMetaW ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"cut")) (Val #()))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ ∃ h' : WalHS, walHandleIn P Mr w dir h' ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
          ⌜h'.H = h.H ∧ h'.md = h.md ∧ h'.cuts = h.cuts ++ [h.H.length] ∧ h'.rest = 0 ∧ h'.st = h.st ∧
            h'.enti = h.enti ∧ h'.snapi = h.snapi ∧ h'.pc = h.pc + 1 ∧ h'.inc = h.inc ∧
            h'.o0 + h'.out.length + h'.pend.length ≤ 2 ^ 43⌝ ∗ WalFs.walSyncedLb dir h.inc h.H.length) ∨
      ⌜err ≠ GoInterface.nil ∧ ¬ walCov Sio⌝ ∨
      (⌜err ≠ GoInterface.nil ∧ walCov Sio ∧ maxBytes < h.o0 + h.out.length + h.pend.length⌝ ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
        ∃ out' : List w8, walHandleSk P Mr w dir { h with out := out', pend := [] }) }}

end spec

end EtcdGrove
end Perennial
