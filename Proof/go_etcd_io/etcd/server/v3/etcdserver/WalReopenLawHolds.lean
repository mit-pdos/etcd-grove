/-
**`wal.Reopen.specSrv.law` proved** (wal-hdl-room step 4, 2026-12-06, `notes/wal-hdl-room.md`): the reopened WAL
`walReopened` leaves, with the area's share, is `wal.restartOk`'s WAL slot, after a ghost update. Assembly only:

- the handle: `walReopened`'s quiescent handle `walOpenWFI` with the area's `a.satM` (`NoFileMax`'s step guarantee, wal-hdl-room
  step 3) is `walHdl`'s covered arm; `walOpenWS_alloc` allocates the shared handle's invariant (`storage.walOpen h 1`,
  with the area's `walAreaOk` and the length bound `walLenLb … 0`, weakened from `walReopened`'s);
- the history: `walHistH h (walRestartHist Hs) true` from the reopened durable state `d'` (the files' `d` with the
  pending drop record appended: `walSrvHist_dropOps`, `walEntsSized_dropOps`), named, its prefixes' authority allocated
  fresh (`γh`), the metadata `h.md := d'.metadata` (`walMetaEnc id cid`, the files' facts);
- the rest: the purge right, the synced bound (`walSrvHist` keeps the length), `walRead Hs = some σ` (the files'
  facts), and the area's share `walAreaHeld a qp` (the premises' path share and reservation, `walReopened`'s half
  call permission and `walAreaOk`, the pure facts from the premises and the area's `fits`).

The open WAL is `{ a with inj, w, γ, md := d'.metadata, γh }`, so `h.toWalA = a`. A defs module: no linked result is
used; it builds `wal.restartOk` (`WalApi`, sealed) by its intro law `wal.restartOk_intro`, and unseals `walHistH`
(`WalRecsH`), as the package's own proofs do. The server's
Link passes it to the restart's core (`=wal.Reopen.specSrv.law_holds`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalReopenLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalDropLent
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleShared
import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- See the file header. -/
theorem wal.Reopen.specSrv.law_holds : wal.Reopen.specSrv.law (GF := GF) (hG := hG) := by
  intro inj cfg a id cid w σ σr Hs s qp hdir hrf hin hca
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
  unfold walReopened
  try dsimp only
  iintro ⟨⟨%i, %d, %d', Hwf, Hpur, Hdisk, Hnamed, Hsyn, Hlen, #Hao, Hcp, %hf, -⟩, Hpath, Hres⟩
  obtain ⟨hfc, hH, hmd, hsz, hcut, hpur, -, hcut0, hpur0⟩ := hf
  obtain ⟨hsrv, hread, -, -, -, hmeta, hsized, hents, -⟩ := hfc
  -- the server's reading of the reopened history is the restart history
  have hpd : walPendDrop (d.H.map WalOpG.toM) = walPendDrop Hs := by
    rw [← walPendDrop_srvHist, hsrv]
  have hH' : walSrvHist d'.H = walRestartHist Hs := by
    rw [hH, hpd]; exact walSrvHist_dropOps hsrv
  have hlen : (walRestartHist Hs).length = d'.H.length := by
    rw [← hH']; simp [walSrvHist]
  -- the shared handle, from the quiescent handle and the area's `NoFileMax` guarantee
  imod WalFs.walOpenWS_alloc a.Sio walSrvP walSrvMr w a.dir ⊤ i $$ [Hwf] with ⟨%γ, Hws, %hγ⟩
  · unfold WalFs.walHdl
    iright
    iframe Hwf
    ipureintro; exact a.satM
  subst hγ
  -- the history's prefixes, allocated fresh
  imod mono_list_own_alloc (GF := GF) d'.H with ⟨%γh, Ha, -⟩
  ihave Hlen0 := WalFs.walLenLb_mono (W := a.W) w a.dir γ.inc d'.H.length 0 (Nat.zero_le _) $$ Hlen
  ihave Hsyn' := WalFs.walSyncedLb_mono (W := a.W) a.dir γ.inc d'.H.length (walRestartHist Hs).length
    (Nat.le_of_eq hlen) $$ Hsyn
  imodintro
  iapply wal.restartOk_intro
  isplitl
  · iexists ({ toWalA := a, inj := inj, w := w, γ := γ, md := d'.metadata, γh := γh } : WalH GF)
    isplitr
    · ipureintro; rfl
    isplitl [Hws Hlen0]
    · unfold storage.walOpen
      try dsimp only
      iframe Hws Hao Hlen0
    isplitl [Hdisk Ha Hnamed]
    · unfold walHistH
      try dsimp only
      iexists d'
      iframe Hdisk Ha Hnamed
      ipureintro
      refine ⟨rfl, hsz.trans hsized, fun _ => ?_, hH', hcut.trans hcut0, hpur.trans hpur0⟩
      rw [hH]; exact walEntsSized_dropOps hents _
    isplitr
    · ipureintro; exact hread
    isplitr
    · unfold walMetaIs
      ipureintro; exact hmd.trans hmeta
    isplitr
    · ipureintro; exact hdir
    isplitl [Hpur]
    · unfold walPurgeRight
      iexact Hpur
    isplitl [Hsyn']
    · iexact Hsyn'
    iexists qp
    unfold walAreaHeld
    try dsimp only
    iframe Hao Hpath Hres Hcp
    ipureintro
    exact ⟨hin, hca, ⟨by have := a.fits.1; omega, a.fits.2⟩⟩
  · ipureintro; exact hrf

end spec

end EtcdGrove
end Perennial
