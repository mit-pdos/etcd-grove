/-
`(*wal.WAL).RecordSnapshotDrop` over `fsExt` (R3-38; `notes/axiom-review/r3-38-marker-contract.md` §10;
S/wal.go:973-988 at the fork's `fc5c79be4`). Proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/WAL__RecordSnapshotDrop.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Handle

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

/-- **The history a `RecordSnapshotDrop` of the pending drop `pd` appends**: the drop record of its hard
state, or nothing. -/
def walDropOps (pd : Option HardStateM) : List (WalOpG WalEnt) :=
  match pd with
  | some hs => [WalOpG.drop hs]
  | none => []

/-- **`w.RecordSnapshotDrop()`** (S/wal.go:973-988): under `w.mu`, nothing when no drop is pending
(`w.drop == nil`); else the `SnapDropType` record of the pending hard state `hs` (data `snapDropMagic`
then `MustMarshalMessage(w.drop)`) encoded and synced, then `w.drop = nil`. The handle comes from
`ReadAll` (`walOpenWFD … pd`, the pending drop its read decided). The update commits before the record is
encoded (`walTail_append`). *Success*: the handle with no drop pending (`walOpenWFI`), `Q d`, and, for a
drop written, the history `d.H ++ [.drop hs]` synced and the handle's length bound at it (`walLenLb`). *Error* (the encode's or the sync's): committed
(`Q d`), the handle lost, as `Save`'s. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (P : WalPbIn GF) (Mr : WalMarshal) :
    Prop :=
  ∀ (R : Roots) (jr : Ino) (r : GoString) (w : Loc) (dir : GoString) (i : Nat) (pd : Option HardStateM)
    (sized : Bool) (Q : WalDur → IProp GF),
  {{ WalFs.walAreaOk walCodec Mr R jr r ∗ walOpenWFD P Mr w dir i pd ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir i d ∗ ⌜d.sized = sized⌝ }> @ walAuMask, ∅
        <{ WalFs.walDiskAtI dir i { d with H := d.H ++ walDropOps pd }, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q d }>) }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
      go!"RecordSnapshotDrop")) (Val #()))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ walOpenWFI P Mr w dir i ∗ ∃ d : WalDur, Q d ∗
          (match pd with
           | some _ => WalFs.walSyncedLb dir i (d.H.length + 1) ∗ WalFs.walLenLb w dir i (d.H.length + 1)
           | none => True)) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ errReadable err ∗ ∃ d : WalDur, Q d) }}

end spec

end EtcdGrove
end Perennial
