/-
**`wal.Reopen.specSrv.law`: the reopened WAL as `bootOkR`'s WAL slot** (bootstrap restart S5, B1, 2026-12-03, an
interim law by the coordinator's decision (a), named by the WAL owner (#15) beside `wal.Create.specSrv`, as owed by the
WAL specs; `notes/bootstrap-restart-s5.md`, Packet; a defs module, the statement `abbrev … .law : Prop`): what `bootstrapWALFromSnapshot` leaves (the WAL
`openWALFromSnapshot` reopened at the area `a`, `walReopened`, and the area's share it gives back), with the records'
read facts, gives `wal.restartOk` (`WalApi.lean`, sealed), the restart contracts' WAL slot, after a ghost update.

Why it is true of Go: `wal.restartOk`'s body is the reopened WAL seen through a shared handle (`storage.walOpen h 1`:
`walOpenWS`, which `walOpenWS_alloc` makes from the handle by allocating its invariant), its history (`walHistH`) the
files' history with the drop record `RecordSnapshotDrop` appended (`walRestartHist Hs`: `walReopened`'s `d'.H`,
`walReopened_hist`), synced, named, the purge right, the metadata `walMetaEnc id cid`, the reader's records `σ`
(`walFilesFactsC`'s `walRead Hs = some σ`) and their read facts (the premise). The one fact no proved spec gives is
the handle's room: `walOpenWS_alloc` takes `walHdl Sio …`, which under the area's `walCov Sio` is `walOpenWFR …
walFreshRoom i` (the handle's tail offset plus `walFreshRoom` within `maxBytes`, i.e. the reopened segment's tail
below `2^43` bytes: Go's segments are cut at `SegmentSizeBytes`, 64 MB, and a record is far below `2^43` bytes), and
neither `WAL.ReadAll.spec`'s nor `RecordSnapshotDrop.spec`'s post states it. **Discharged by WAL layer-1 work** (option
(b)): once `walInv` carries a per-file size bound, so that `ReadAll`/`Open` return `walOpenWFR … walFreshRoom` (the WAL
owner's list, with `Create`'s item 2; the open decision in `notes/wal-units/noioerr.md`), this is proved in `WalApi`'s
package. A fancy update (`|={⊤}=>`), not a basic one: the shared handle's invariant is allocated.
A hypothesis of the restart's core proof, passed by the server's link once that proof uses it. Lean-first.

(T7-M2, 2026-12-03, the crash keep's area relay; packet §3, a Link-hypothesis strengthening by a ghost choice, standing
approval) **With a relay `Kw`**: a resource `Kw a` at the files' area is handed back as `wal.restartOk`'s `Kw` at the
opened WAL's area (`h.toWalA`). The added claim is that the reopened WAL is at `a` (`walReopened a …`: `Open` on the
area's directory returns a WAL over the area's own files, its instances the area's); `Kw := fun _ => emp` is the law
before. The crash restart relays what the crash left at the area (`srvCrashRows`) through it to the keep row.

(AR-10 graceful rows, option A, 2026-12-03; coordinator-E's explicit OKs, #50 7391591173 and 7392699907) The post's
`wal.restartOk` now also holds the WAL area's share at the reopened handle's area (`∃ qp, walAreaHeld h.toWalA qp`,
as `wal.bootOk` does on a first start), for the graceful image; the law takes the area's `InArea`/`cleanAbsPath`
(the share's pure facts) as premises. Why it is true: `walReopened` is stated at the area `a`, and the reopened
handle is built over `a` (its instances, ghost state and roots are `a`'s, so `h.toWalA = a`); the area's pieces (the
root's path claim and reservation, the half call permission `walReopened` keeps, the persistent `walAreaOk` it
holds) are lent to the reopen and returned; nothing in the running WAL uses them (`WAL.Close` neither takes nor
returns them).

(AR-10 graceful rows, step 3, 2026-12-03) `wal.restartOk`'s history (`walHistH`) now also says nothing is purged
(`d.cut = 0`), and so does the premise `walReopened` (its files' `d.cut = 0`, from `walFilesSnapT`, from the restart's
`walFilesRT`; the reopened state's `d'.cut = d.cut`): the post's new claim is the premise's, passed through.
-/
module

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
abbrev wal.Reopen.specSrv.law : Prop :=
  ∀ [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (id cid : w64) (w : Loc) (σ σr : StorContents) (Hs : WalHist) (s : w64 × w64) (qp : Qp)
    (Kw : WalA GF → IProp GF),
  a.dir = cfg.DedicatedWALDir' → walReadFacts σ →
  -- (AR-10 graceful rows, option A) the area's pure facts, for the share in `wal.restartOk`
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r →
  walReopened a inj id cid w σ Hs s σr ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)) ∗ Kw a ⊢
  |={⊤}=> wal.restartOk cfg id cid w σ Hs Kw

end spec

end EtcdGrove
end Perennial
