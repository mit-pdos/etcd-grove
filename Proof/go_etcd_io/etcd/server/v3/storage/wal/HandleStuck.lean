/- Lean-first (no Rocq counterpart).

# The stuck handle (unit `wal-stuck`, step 1; `notes/wal-units/stuck.md`)

Under coverage (`walCov`: `NoIoErr` over every inode) the only error a write of the WAL's tail can meet is
`EFBIG` at ext4's `s_maxbytes` (`fsExt`'s `maxBytes`), and it is reachable: the reopened tail can be
arbitrarily long (a crash between `SaveSnapshot`'s sync and its cut, repeated across restarts;
`notes/wal-units/noioerr.md`, "Decision (2026-12-04 ...)"). A write that fails there leaves the tail **full**
(`walTailSk`, `TailWriterWS.lean`), and no later write lands anything. The handle is then **stuck**, not lost:
another thread sharing it (`walShInv`) still finds every field the methods read.

`walHandleSk` is `walHandleIn` (`Handle.lean`) but for three conjuncts a failed write breaks:
* the tail: full (`walTailSk`) instead of `walTailW … h.sz h.out TailMetaW`;
* the encoder: any CRC (it took the failed record before the write), its page writer's buffer `h.pend`, which
  `WalHS.Stuck` says is empty (`PageWriter.flush` empties it whatever `Write` returns);
* the pure block: `WalHS.Stuck` (the tail's bytes a prefix of the history's stream) in place of
  `WalHS.Split`, the index facts and the `enti`/`snapi` bound, which only a successful `cut` uses.
`w.state` keeps `walHandleIn`'s form, over the state's own `h.st` (any hard state: `encodeState` sets it
before its encode). A copy, as `walHandleC` (`CloseHandle.lean`), not a parameterisation of `walHandleIn`,
which many modules unfold. `walStuckWF` is the sealed stuck handle at an incarnation, `walOpenWFI`'s
counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailWriterWS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section handle
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- **A stuck handle's pure facts** (see the file header): nothing pending, what the tail holds past `o0` a
prefix of the history's stream. -/
def WalHS.Stuck (Mr : WalMarshal) (h : WalHS) : Prop :=
  h.pend = [] ∧ h.out <+: (tailStream Mr h.H h.md h.cuts).drop h.o0

/-- **The handle after `EFBIG`** (see the file header): `walHandleIn`'s conjuncts (at its defaults: the WAL
named, no registration pending), the tail full, the encoder at any CRC, `WalHS.Stuck`. -/
def walHandleSk (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (h : WalHS) : IProp GF :=
  letI := walAllG (W := W)
  iprop(∃ (lg df sp e fp lt f : Loc) (mds locks : GoSlice) (lfs : List Loc) (fd dfd : w64)
      (name dnm : GoString) (j : Ino) (rc : GoFunc) (c : w32),
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"lg" w ↦ lg ∗ zapLoggerOk lg ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dir" w ↦ dir ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dirFile" w ↦ df ∗
    os.ownFile df dfd dnm (DFrac.own 1) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"metadata" w ↦ mds ∗
    recBytes mds (some h.md) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ sp ∗
    walStIn P Mr sp h.st h.stNil ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"decoder" w ↦ GoInterface.nil ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"readClose" w ↦ rc ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"unsafeNoSync" w ↦ false ∗
    sync.isMutex (structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"mu" w)
      (BI.pure True : IProp GF) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦ h.enti ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"snapi" w ↦ h.snapi ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ e ∗ ⌜e ≠ null⌝ ∗
    ownEncoder e (wal.fileWi f) c h.pend ∗
    walTailSk (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.out ∗
    walDirH (W := W) dir h.inc j dfd h.ino name h.pc lfs.dropLast h.cuts h.qp
      (fun _ _ => walNamed (W := W) dir h.inc) none ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"locks" w ↦ locks ∗
    locks ↦* lfs ∗ ownSliceCap Loc locks (DFrac.own 1) ∗ ⌜lfs.getLast? = some lt⌝ ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"snapBefore" w ↦□ (null : Loc) ∗
    fileutil.lockedFile lt f ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ fp ∗
      walPipeH fp dir j h.pc (fun _ dq => True ∧ dq = DFrac.own h.qp) ∗
    encEnv ∗ walCrcTable ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
    walOpenWI (W := W) w dir h.inc ∗
    ⌜WalHS.Stuck Mr h ∧ 0 ≤ fd.toInt⌝)

/-- **A stuck handle at the incarnation `i`** (sealed; `walOpenWFI`'s counterpart): the metadata below `2 ^ 41`
bytes and the receipts, as `walOpenWFI`'s. -/
@[no_expose] def walStuckWF (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (i : Nat) :
    IProp GF :=
  iprop(∃ h : WalHS, walHandleSk (W := W) P Mr w dir h ∗ ⌜h.md.length < 2 ^ 41⌝ ∗ ⌜h.inc = i⌝ ∗
    walRcp P Mr w h.pc)

/-- `walStuckWF` unfolded (for the package's proofs). -/
theorem walStuckWF_iff (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (i : Nat) :
    walStuckWF (W := W) P Mr w dir i ⊣⊢
      ∃ h : WalHS, walHandleSk (W := W) P Mr w dir h ∗ ⌜h.md.length < 2 ^ 41⌝ ∗ ⌜h.inc = i⌝ ∗
        walRcp P Mr w h.pc :=
  .rfl

end handle

end WalFs
end EtcdGrove
end Perennial

end
