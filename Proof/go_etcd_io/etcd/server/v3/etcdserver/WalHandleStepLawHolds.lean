/-
**`bootstrap.walHandleStepK.law` proved** (wal-hdl-room step 5, 2026-12-06, `notes/wal-hdl-room.md`): the `.files true`
row's kept files (`walFilesK … true`) and the open WAL code holds after `RecordSnapshotDrop` become the restart's shared
handle `h`, its history `walHistH h (walRestartHist Hs) true` and `wal.restartOkL` at it, after a ghost update at any
mask. Assembly only, as `wal.Reopen.specSrv.law_holds` (`WalReopenLawHolds.lean`):

- the handle: the quiescent handle `walOpenWFI` with the area's `a.satM` (`NoFileMax`'s step guarantee) is `walHdl`'s
  covered arm; `walOpenWS_alloc` (mask-free) allocates the shared handle's invariant at the incarnation `iw`, with the
  area's `walAreaOk` and the length bound weakened to `walLenLb … 0`;
- the history: the kept files' durable state `d` is already at `walRestartHist Hs` (`walFilesK`'s `dropped = true`), so
  `walHistH` takes it as it is (named, its prefixes' authority allocated fresh, `h.md := d.metadata`);
- the rest: the purge right, the synced bound at `|walRestartHist Hs|` (the premise's), `walRead Hs = some σ`
  (`walRead_restartHist` of the files' facts), the metadata and directory, `walReadFacts σ` (the premise's).

The area's half call permission, path share and reservation are returned untouched. A defs module: no linked result
is used; it builds `wal.restartOkL` by `wal.restartOkL_intro` (`WalApi` stays sealed) and unseals `walHistH` (`WalRecsH`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashCoreLaws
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
theorem bootstrap.walHandleStepK.law_holds : bootstrap.walHandleStepK.law (GF := GF) (hG := hG) := by
  intro inj cfg a id cid iw w σ Hs qp E hdir hrf
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
  unfold walFilesK
  try dsimp only
  iintro ⟨⟨%d, Hdisk, Hnamed, -, %hf⟩, Hwf, Hpur, #Hsyn, Hlen, #Hao, Hcp, Hpath, Hres⟩
  simp only [↓reduceIte] at hf
  obtain ⟨⟨hH, hread, -, -, -, hmd, hsz, hents, -⟩, hcut, hpur⟩ := hf
  -- the shared handle, from the quiescent handle and the area's `NoFileMax` guarantee
  imod WalFs.walOpenWS_alloc a.Sio walSrvP walSrvMr w a.dir E iw $$ [Hwf] with ⟨%γ, Hws, %hγ⟩
  · unfold WalFs.walHdl
    iright
    iframe Hwf
    ipureintro; exact a.satM
  subst hγ
  -- the history's prefixes, allocated fresh
  imod mono_list_own_alloc (GF := GF) d.H with ⟨%γh, Ha, -⟩
  ihave Hlen0 := WalFs.walLenLb_mono (W := a.W) w a.dir γ.inc (walRestartHist Hs).length 0 (Nat.zero_le _) $$ Hlen
  imodintro
  iexists ({ toWalA := a, inj := inj, w := w, γ := γ, md := d.metadata, γh := γh } : WalH GF)
  isplitl [Hdisk Ha Hnamed]
  · unfold walHistH
    try dsimp only
    iexists d
    iframe Hdisk Ha Hnamed
    ipureintro
    exact ⟨rfl, hsz, fun _ => hents, hH, hcut, hpur⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hmd⟩
  isplitl [Hws Hlen0 Hpur]
  · iapply wal.restartOkL_intro
    isplitr
    · ipureintro; rfl
    isplitl [Hws Hlen0]
    · unfold storage.walOpen
      try dsimp only
      iframe Hws Hao Hlen0
    isplitr
    · ipureintro; rw [← walRead_restartHist]; exact hread
    isplitr
    · unfold walMetaIs
      ipureintro; exact hmd
    isplitr
    · ipureintro; exact hdir
    isplitl [Hpur]
    · unfold walPurgeRight
      iexact Hpur
    isplitr
    · iexact Hsyn
    ipureintro; exact hrf
  iframe Hcp Hpath Hres

end spec

end EtcdGrove
end Perennial
