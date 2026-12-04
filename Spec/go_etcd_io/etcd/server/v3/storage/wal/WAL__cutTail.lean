/-
`cut`'s first two steps on the old tail (W2 of `notes/wal-fsext-plan.md`, "W2 implementation log",
seventh session), hypotheses of `WAL.cut.wp_proof` until proved:
* `os.File.Truncate.specWalTail`: `f.Truncate(o0 + |out|)` of the crash-tracked tail at its write
  position: `os.File.Truncate.specAu` with the supply of updates built from `walInv` (the in-flight
  `SegFl` of `walTailsRes`, `CrashOk` across the resize; branch `wal-zte`). The tail's size becomes
  its write position (`walTailW` at `sz := o0 + |out|`), its resize window open until `cut`'s fdatasync
  (`TailMetaT`: a crash may leave the old size, `wal-tc3`; and the truncate's zeros are a known resize's,
  `OsMeta.rz`, so `NoRzW` fails until the fdatasync, W1-I). The tail may be in a window before too (a
  `Save`'s writes past the preallocated size, W6 log, thirteenth session: `TailMetaW`). An error only when the file
  system can fail on an inode or the position is past `maxBytes` (`specAu`'s witness, wal-fsfix2).
* `WAL.sync.specCut`: `w.sync()` of a handle whose tail was so truncated (its window open,
  `walHandleIn … TailMetaT`; the post's handle exact again: the fdatasync closes it), nothing pending
  (`cut` flushes before it truncates): the tail sized to its stream, synced. `WAL.sync.spec` at a handle
  with `sz = o0 + |out|`, over `TailMetaT` (W1-I: its own route, `WAL__syncCut.lean`). Parameterised by the files with no I/O error (`Sio`, as
  `cut.spec`): an error only when `Sio` misses an inode (`¬ walCov Sio`). (Until unit `wal-stuck` it took the
  pending bytes ending at most at `maxBytes` when `Sio` covers every inode: implied, nothing pending and the
  tail's size at most `maxBytes`.)
*Error*: the handle lost (as `sync.spec`'s). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Handle
public import GooseLang.Ext.Fs.FsNoErr
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleShared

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
variable {Sio : IoSet} [FsStepSat (NoIoErr Sio)]

/-- The handle after `cut`'s `sync`: everything flushed, the tail sized to its stream. -/
def cutSynced (h : WalHS) : WalHS :=
  { h with out := h.out ++ h.pend, pend := [], sz := h.o0 + h.out.length + h.pend.length }

/-- **The WAL tail's truncate at its write position** (see the file header), the stream's end (W1-K: the
truncate's zeros lie past the stream). -/
abbrev os.File.Truncate.specWalTail (Mr : WalMarshal) : Prop :=
  ∀ (R : Roots) (jr : Ino) (r : GoString) (f : Loc) (fd : w64) (name dir : GoString) (γ : GName)
    (i : Ino) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (o0 sz : Nat)
    (out : List w8),
  o0 + out.length ≤ sz → o0 + out.length = (tailStream Mr H md cuts).length →
  {{ WalFs.walAreaOk walCodec Mr R jr r ∗ walTailW (W := W) f fd name dir γ i H md cuts o0 sz out TailMetaW }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Truncate"))
      (Val #(W64 (o0 + out.length))))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ walTailW f fd name dir γ i H md cuts o0 (o0 + out.length) out
          TailMetaT) ∨
      ⌜err ≠ GoInterface.nil ∧ (¬ FsNoErrIno ∨ maxBytes < o0 + out.length)⌝ }}

/-- **`w.sync()` after `cut`'s truncate** (see the file header). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specCut (P : WalPbIn GF) (Mr : WalMarshal) :
    Prop :=
  ∀ (R : Roots) (jr : Ino) (r : GoString) (w : Loc) (dir : GoString) (h : WalHS),
  h.rest = 0 → h.sz = h.o0 + h.out.length → h.pend = [] →
  {{ WalFs.walAreaOk walCodec Mr R jr r ∗ walHandleIn P Mr w dir h TailMetaT }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"sync")) (Val #()))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗
          walHandleIn P Mr w dir (cutSynced h) ∗
          WalFs.walSyncedLb dir h.inc h.H.length) ∨
      ⌜err ≠ GoInterface.nil ∧ ¬ walCov Sio⌝ }}

end spec

end EtcdGrove
end Perennial
