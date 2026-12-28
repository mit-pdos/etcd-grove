/-
`(*wal.WAL).ReadAll` over `fsExt` (W3 of `notes/wal-fsext-plan.md`): the main tree's axiom
`Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__ReadAll.lean` restated with plan §3's binder changes
(over `fsExt`, the WAL layer `walAreaOk`, the handles `walOpeningF`/`walReadFailedF`/`walOpenWF`,
the update at `walAuMask`, plan §11), its success post restated (`walReadAllOk` in place of
`walReadCut … = some σ`: `notes/specs-only/ledger.md`, 2026-11-13; `WalReadAllPost.lean`), and
the raft messages it returns through `WalPbIn` (`P.hsIn`, `walEntsIn`; the main tree's
`walSaveEnts false` dropped: `entIn` carries no size cache, so I9 does not arise). S/ =
`server/storage/wal/` at the pin with the local fork patches. To be proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/WAL__ReadAll.lean`. Lean-first. The error arm gives `errIsTerm err`
(2026-12-02, ledger: `errors.Is` returns on the error, for `openWALFromSnapshot`'s test).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.WalReadAllPost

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

/-- (R3-38) **The drop a write-mode `ReadAll` of the history `I` leaves pending** (`w.drop`, wal.go:850-854):
the hard state read when `walNeedsDrop I`. -/
def walPendDrop (I : WalHist) : Option HardStateM :=
  if walNeedsDrop I then some (walLastHS I) else none

/-- **`w.ReadAll()`** (S/wal.go:512-684, write mode, with F-Z and F-N4): from the newest valid
snapshot `s` (the atomic precondition's premise, as the main tree's, or the incarnation is torn
(`walTornI`): then the read fails, at the `Type`-0 record (S/wal.go:754-756, `default`: "unexpected block
type")), decode every record of the
files `Open` selected (`decoder.Decode` to `io.EOF`; a torn or corrupt tail is an error: plan
§2.5), fold them (`readAllFold`, `WalEncFold.lean`), then zero the tail past the last record
(`ZeroToEnd`) and fdatasync it (F-Z, needed under power loss: plan §2.4 item 2), fsync the WAL
directory and the area (F-N4: `walNamed`), and make the encoder at the decoder's CRC.

The update raises the WAL's `unl` to `walOpenPos` at `s`, as `Open(s)`'s does (bookkeeping until the lock
model, plan §6 Q1): the handle registers the read segments' range below it (`walDirLks`, the purge's tie).
(Until 2026-12-06 a premise asked the client for `walOpenPos … ≤ unl`, which `Open`'s update made true but a
crash in between need not keep: ledger, "`ReadAll` raises `unl`".)

The second premise (R3-38, `notes/axiom-review/r3-38-marker-contract.md` §7a): the saved commits monotone
(`walCommitMono`), under which the loop's undoing of a dropped start record is the reader's `walLive`.

*Success*: the read is `walReadAllOk` of the history (the fold from a position between the read
position and `walOpenPos`, at the fixed base `s`); the handle appends, with the drop the read decided
pending (`walOpenWFD … (walPendDrop I)`, which `RecordSnapshotDrop` takes), the history is
synced (`walSyncedLb`) and named (`walNamed`), the handle's length fact and purge right. *Error*
(an I/O error, a record the fold rejects, `ErrSnapshotNotFound`/`ErrSnapshotMismatch`): the handle is
failed (`walReadFailedF`, only `Close` takes it). Both arms give `Q d`, `d` the state the update read:
the history, cut and metadata are not changed (only `unl`),
so the update commits wherever the proof reads the state (the synced mark and `named` raised by the
syncs are lower bounds the program's copy may lag). The area's spine and a call permission are
framed (`syncDir(filepath.Dir(dir))` opens the area).

*`hard`* (F12 (D1), ledger 2026-12-10, coordinator-E #84 7588828047/7589013315): at `hard = false` the triple
above. At `hard = true` the client also gives the incarnation's hard-stop witness (`walDecStopI dir i`, minted by
`Unsaved`'s pin: the tail ends at a decoder stop that is neither the end nor `io.ErrUnexpectedEOF`); then the
read fails (the success arm is excluded), so `openWALFromSnapshot` does not return the WAL: it `Fatal`s, at once or
after `Repair`, which at the same witness returns `false` (`wal.Repair.spec`'s `hard`).

*R1* (ledger 2026-12-09, hNS H7 vse-wo): the client's `Pt`, or the incarnation torn (`walTornI dir i`); success
gives `Pt`. A client holding `walTornI dir i` takes `Pt := False`: the read fails (the type-0 record,
S/wal.go:756), so a torn incarnation is never read successfully, whatever the snapshot asked for. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (P : WalPbIn GF) (Mr : WalMarshal) :
    Prop :=
  ∀ (hard : Bool) (R : Roots) (jr : Ino) (r dir nm : GoString) (w : Loc) (s : w64 × w64) (qp qc : Qp)
    (Q : WalDur → IProp GF) (i : Nat) (Pt : Prop),
  InArea r dir nm → cleanAbsPath r →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) qc ∗
      walOpeningF w dir s i ∗ (⌜Pt⌝ ∨ WalFs.walTornI dir i) ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir i d ∗
          ⌜walCommitMono (d.H.map WalOpG.toM)⌝ ∗
          (⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI dir i) }>
        @ walAuMask, ∅
        <{ WalFs.walDiskAtI dir i { d with unl := max d.unl (walOpenPos (d.H.map WalOpG.toM) s.1) },
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q d }>) ∗
      (if hard then WalFs.walDecStopI dir i else (True : IProp GF)) }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"ReadAll"))
      (Val #()))
  {{ (mdp : GoSlice) (hp : Loc) (sl : GoSlice) (err : GoInterface),
      RET (PairV (PairV (PairV #mdp #hp) #sl) #err);
      osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) qc ∗ ∃ d : WalDur, Q d ∗
      if hard then ⌜err ≠ GoInterface.nil⌝ ∗ walReadFailedF Mr w dir ∗ errIsTerm err ∗ errReadable err else
      ((⌜err ≠ GoInterface.nil⌝ ∗ walReadFailedF Mr w dir ∗ errIsTerm err ∗ errReadable err) ∨
       (⌜err = GoInterface.nil⌝ ∗ ⌜Pt⌝ ∗ ∃ (σ : StorContents) (esL : List Loc),
        ⌜walReadAllOk (d.H.map WalOpG.toM) d.cut s σ⌝ ∗ P.hsIn hp σ.hs ∗ sl ↦*□ esL ∗
        walEntsIn P esL σ.ents ∗ mdp ↦*□ d.metadata ∗
        walOpenWFD P Mr w dir i (walPendDrop (d.H.map WalOpG.toM)) ∗
        WalFs.walNamed dir i ∗ WalFs.walSyncedLb dir i d.H.length ∗ WalFs.walLenLb w dir i d.H.length ∗
        WalFs.walPurgeW w dir)) }}

end spec

end EtcdGrove
end Perennial
