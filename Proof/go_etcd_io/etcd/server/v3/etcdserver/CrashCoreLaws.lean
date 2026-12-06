/-
**The crash-mode cores' hypothesis laws** (B4-R R18, 2026-12-06; `notes/etcd-crash-b4r-r4.md`, "R13" and "R18"; ledger
2026-12-06 "new lent forms `openWALFromSnapshot.wp_filesLent`, …"). Defs tier: each law is an `abbrev … .law : Prop`
that the lent forms take as a hypothesis; none is a `Link` variable or an axiom.

`bootstrap.walHandleStepK.law` (R13's (H2)): **the reopened WAL becomes the restart's handle**, the `.files true →
.handle` step of the restart rows. What `srvWalRow_filesHandle`'s wand needs beyond what code already has (the
one-shot `srvHdlShot`, from the row's pending half by `srvHdl_shoot`, and the persistent synced mark at the dropped
history's length, code's): from the `.files true` row's kept files (`walFilesK … true`, the lens's output) and the
open WAL code holds after `RecordSnapshotDrop` (`walReopened`'s handle parts: the open handle, the purge right, the
length and synced bounds at `|walRestartHist Hs|`, the area's invariant and the half call permission), a shared handle
`h` over the area `a` at the incarnation `iw` with the member's metadata, its history the dropped history
(`walHistH h (walRestartHist Hs) true`), and `wal.restartOkL` at it; the area's half call permission, path share and reservation
lent and returned (the half since #50 7460914758: `walAreaHeld` needs it back). Why it is true of Go: `wal.Reopen.specSrv.law`'s reasoning (`WalReopenLaw.lean`'s header), the durable state
taken from the row: the handle's invariant is allocated (`walOpenWS_alloc`) over the durable state, which needs the
handle's fresh room (`walOpenWFR … walFreshRoom`), a fact no proved WAL spec states yet. Proved by etcd-grove-03's
`wal-hdl-room` (their step 5). Any mask `E`: the step allocates an invariant. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- See the file header. -/
abbrev bootstrap.walHandleStepK.law : Prop :=
  ∀ [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (id cid : w64) (iw : Nat) (w : Loc) (σ : StorContents) (Hs : WalHist) (qp : Qp) (E : CoPset),
  a.dir = cfg.DedicatedWALDir' → walReadFacts σ →
  walFilesK a id cid iw σ Hs true ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walOpenWFI walSrvP walSrvMr w a.dir iw ∗ WalFs.walPurgeW w a.dir ∗
       WalFs.walSyncedLb a.dir iw (walRestartHist Hs).length ∗ WalFs.walLenLb w a.dir iw (walRestartHist Hs).length ∗
       WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
       Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)) ⊢
  |={E}=> ∃ h : WalH GF, walHistH h (walRestartHist Hs) true ∗
    ⌜h.toWalA = a ∧ h.γ.inc = iw ∧ h.md = walMetaEnc id cid⌝ ∗ wal.restartOkL cfg id cid w h σ Hs ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
       WalFs.walAreaRes a.jr))

end spec

end EtcdGrove
end Perennial
