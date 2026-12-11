/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt-ASM; branch `robust-m4-bt-asm/2026-12-09`, not for landing).** The concrete contract
`Bt` of `compK` (`RestartComp.lean`): `bootstrap(cfg)`'s restart branch over the two stores, and its proof
`bootRestartS_holds : bootRestartK.law (bootRestartS …)` from the callee specs (defs tier: they are hypotheses; a
linking module applies it to the linked specs).

`bootRestartS R cfg U γ id N dir w := bootRestartS.kept … ∗ bootRestartS.recover …`, `bootstrapCrashContractK`'s two
cases (`CrashContractK.lean`) with the keep slot's rows replaced by the stores, each the instance of CORE's
`bootstrap.wp_restartKeptG`/`wp_restartRecoverG` (`BootRestartG.lean`) at
* the WAL store's lens `bootRestartG.lens_storeR` (`WalRestartLens.lean`): `Wt := walRWQ γw γk γhw` (code's witness
  `walRW` with the run's keep slot's quarter `walHdlQ γhw` of the handle's one-shot, which the handle step shoots: S0
  reshape R3; the pre's `walRW γw γk γhw o ∗ walHdlQ γhw`), `Sl :=` the store
  `walStore walStoreN γw (fun w => walRepR a γk γhw γnm w ∗ X w) (token γtw)` (`X` the store's extra body, round 2) with `walAreaInv a`, phases `o`/`o.drop`, the result
  `walRestartPostH`; the backend's files forms `bootFwL`/`bootFwT` at it, `nt = false` (WAL3 round 2b: a crash may
  tear the WAL's tail; the torn law is the lent `wal.ValidSnapshotEntries.tornLawL.law`, a hypothesis of
  `bootRestartS.backend_of`; the torn tail `bootRestartG.tornTail_storeR`, proved), `Ph` the member's snapshot
  directory's bare handle at the data store's images `dataImgG` and removal facts `dataRmG` (`snapHandle`'s), the
  revival's token `snapSaved γd`, its take `bootRevTake` proved by `dataRevTake` (D13: `snapDir_take` with the counter
  `γm`, `dataImgG_parts`, `srvImageM_meta`, `dataImgRec_of_srvImageM`, `dataRecLaw`) from the pre's `walBornG g.γbn`,
  the client's payload move `dataKBRev` and the client's ties `dataClAt cl γ γm`; the kept case takes
  `storage.snapOpensOk` (a revival recovers);
* the data store's modes (`DataRestartOpen.lean`): `md0 := dataMd … γo`, `Fx := dataFx`, `Qu0 := dataQu0`,
  `Qc0 = Qs := dataQc0`, the path laws `dataPathLaw0`/`dataPathLawJ` (`dataPathLaw` is CORE's `bootPathLaw`, the
  same text: definitional). Both cases take the recovery's parameters `Kp := dataKp`, `bmJ := dataMd … γo1`,
  `QuJ`/`QcJ`/`QrJ := dataQuJ`/`dataQcJ`/`dataQrJ` (with `nt = false` a torn WAL reaches the revival's take in the kept
  case too); the recover case takes `dataRecLaw` at the WAL snapshot's pair (its premises, DATA-REC: `dbLive Ds`
  and the client's payload move `dataKBRen cl Ds`, in the recover case's pre; D10 R1, H7-D10e 2026-12-09: the pre's
  `cl.idx D ≤ cl.idx Ds` is no longer used, the move's bound being at the payload's current data, `dataRen_step`'s
  open `hTie`).
The pre is the custody's resources (code's WAL witness, `walFilesH`, the area's share, the stores' invariants,
`walAreaInv`, the data client's side) and the image's facts; the stores' names and states are bound inside the `□ ∀`
(`compK`'s `Bt` does not take them). The posts leave the data store at the open in flight (`dataKeptK`/`dataRecK`),
which the caller steps to `run true` (`dataPostRun`/`dataPostRec`, an update with two credits).

No `sorry`, no `axiom` here (T+B1, H7-D10e 2026-12-09: `dataRen_step`'s `hTie` discharged, from `Close`'s record, the
recovery's comparison and `dataRecLaw`'s `hidx`, here the image's index key). Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartLens
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartVse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapTakeRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootWalCatchUp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CatchUpMembers
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BrHistLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The revival's take** (the data store's; `specRestartAtM`'s take, CORE's pre conjunct, word for word): at the token
`Tk` and the held `Rk`, for an index `j` above the opened backend's `i` and the WAL's base `b`, a later credit gives the
`.snap.db` of index `j` held, its meta keys at `j`, its pair committed, and the recovery's parts at the backend's mode
(`Kp`, `md0`, `bmJ`, `QuJ`/`QcJ`/`QrJ`). Open: DATA-REC's (with `nt = false` a crash's torn WAL may reach the revival in
either case, so the kept case's recovery parameters are no longer unread). -/
def bootRevTake (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (i b : w64)
    (Tk : w64 → IProp GF) (Rk Kp Qs : IProp GF) (md0 : BModeF HasLC.hasLC GF) (i0 : Fs.Ino) (c2 : Qp)
    (s2 : Option Qp) (bmJ : w64 → backend.Data → Fs.Ino → BModeF HasLC.hasLC GF)
    (QuJ QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → backend.Data → Fs.Ino → IProp GF) : IProp GF :=
  iprop(∀ j : w64, ⌜uint.Z i < uint.Z j ∧ uint.Z b < uint.Z j⌝ -∗ Tk j -∗ Rk -∗ £ 1 -∗
    |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF),
      ⌜fracRest c1R s1R⌝ ∗ storage.snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) c1R js FR Rj ∗
      ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf Dj)) ∗
      rkCert γ.cl (metaRaftTermOf Dj) ∗
      (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
        Kp -∗ tagIno γo.db (md0.at i0).tagOf -∗
          openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
        bkRecPartsQ cfg j Dj γo (md0.at i0).tagOf s1R js FR c2 s2 (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk))

/-- **The client's payload move at every image the revival can take** (persistent; the restart branch's pre conjunct,
the data analogue of `CrashContractK`'s `srvRevLaw`): for an index `j` above the backend's `i` and the WAL's base `b`
(`bootRevTake`'s premises), the client's certificate of an image `Dj` at `j` gives the payload's move from the backend's
data `D` to `Dj` (`dataRecLaw`'s `dataKBRen`; D10 R1, H7-D10e 2026-12-09: form B, from any pair whose committed data's
index is at most `Dj`'s, so `D` no longer constrains it). Not the image's to give (D13 (3), n2os 7563080285): the member-level
caller builds it with `srvKBWF_move` and its persisted-index floor's lower bound at `Dj`'s index, as
`srvBkRow_renameStep` (`KBStep.lean`:211-234); the restart branch holds neither `γq` nor the payload's names. -/
def dataKBRev (cl : DataCl GF) (D : backend.Data) (i b : w64) : IProp GF :=
  iprop(□ ∀ (j : w64) (Dj : backend.Data), ⌜uint.Z i < uint.Z j ∧ uint.Z b < uint.Z j⌝ -∗ cl.imgC j Dj -∗
    dataKBRen cl Dj)

instance dataKBRev_persistent (cl : DataCl GF) (D : backend.Data) (i b : w64) :
    Persistent (dataKBRev (GF := GF) cl D i b) := by
  unfold dataKBRev; infer_instance

/-- **The data client at the member's names** (pure; the restart branch's premise): the client's image certificate is
the member's `srvImageM γ` and its index reader `metaIdxOf`, as `DataCl`'s fields document ("today's ...") and
`CompLaws`' `dataImgRec_srvImageM` assumes. ((β′), H7-restcrash 2026-12-09, applied by H7: the removal fact is the
data store's own, `dataRmG`, so its third conjunct, `cl.RmC` at the member's counter `γm`, is gone; `γm` is unused.) -/
def dataClAt (cl : DataCl GF) (γ : SrvRaft) (γm : GName) : Prop :=
  (∀ (j : w64) (Dj : backend.Data), cl.imgC j Dj = srvImageM γ j Dj) ∧
    (∀ Dj : backend.Data, cl.idx Dj = uint.nat (bkImage.metaIdxOf Dj))

/-- **`dataImgRec.law` at the member's image certificate** (`CompLaws`' `dataImgRec_srvImageM`, at any `HeapGS`). -/
theorem dataImgRec_of_srvImageM (cl : DataCl GF) (γ : SrvRaft)
    (hI : ∀ (j : w64) (Dj : backend.Data), cl.imgC j Dj = srvImageM γ j Dj)
    (hx : ∀ Dj : backend.Data, cl.idx Dj = uint.nat (bkImage.metaIdxOf Dj)) :
    dataImgRec.law cl := by
  intro j Dj hj0
  rw [hI j Dj]
  iintro H
  ihave ⟨%hm, -⟩ := srvImageM_meta γ j Dj $$ H
  ipureintro
  have h1 := hm.1
  refine ⟨?_, by rw [hx Dj, bkImage.metaIdxOf_encMeta h1]⟩
  unfold encMeta at h1
  simp only [hj0, ↓reduceIte] at h1
  unfold dbLive
  unfold backend.dget at h1
  rcases hD : Dj.lookup go_etcd_io.etcd.server.v3.storage.schema.metaName with _ | m
  · rw [hD] at h1; simp at h1
  · have : (Dj !! go!"meta") = some m := hD
    rw [this]; rfl

/-- **The restart branch over the stores, the backend kept** (`bootstrapCrashContractK.kept` with the slot's rows
replaced by the WAL store at the phase `o` and the data store at `d`; see the file header). -/
def bootRestartS.kept (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (σ : StorContents) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (γd γm : GName) (cn : Nat)
      -- the WAL store: its area, names, code's phase and the phase's closed form
      (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (o : WalRPh) (md : WalMeta)
      -- (#92 (C) route (ii), ledger "#92 (C) brSlotAcc") the run's keep slot's namespace and its WAL stage
      (Ns : Namespace) (Br : BrSt → IProp GF)
      (c0 : StorContents) (H : List StorContents) (m : Nat)
      -- the data store: its names, abstract state, the backend file's claim, the open's mode
      (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino)
      (IC0 : backend.Data → backend.Data → IProp GF) (Out0 : backend.Data → IProp GF) (gic0 gout0 γo : GName)
      -- the revival's recovery open (a torn WAL may reach it, `nt = false`)
      (IC1 : backend.Data → backend.Data → IProp GF) (Out1 : backend.Data → IProp GF) (gic1 gout1 γo1 : GName)
      -- (P-NSR G1, E OK #92 7617066994) the apply thread's link and the backend's extra invariant, as `bootContractL`
      (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
    -- (4(b), coordinator-E #84 7595595651, N1 (ii); bound P13-2 (ii), #84 7602561451) the backend may be ahead of the
    -- WAL's commit (catch-up); the boot log's length bounded, so the ahead index (`< 2 ^ 61`) and the backend's members
    -- (`< 2 ^ 32`, case (B)'s snapshot record) (satisfiable: S0b's `bootLen` producer, from the boot log, a handful of
    -- conf changes)
    ⌜σ.b ≤ uint.nat i ∧ walReadFacts σ ∧
      -- (#84 7592074441 item 3 (b), 7592429692, 2026-12-10) the bootstrap-log bounds for a boot member (`id ∈ γ.vs`):
      -- a member added later may save `Commit: 0` before it catches up (ledger 2026-12-10 "crash restart bounds")
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.commit) ∧ γ.cl.bootLen < 2 ^ 32 ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      (id ∈ γ.vs → γ.cl.bootLen ≤ uint.nat i) ∧ 0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      M = ∅ ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 60 ∧
      -- the raft names (`bootContract`'s crashed case's ties)
      γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ γ.vs ≠ [] ∧ γ.vs.Nodup ∧ W64 0 ∉ γ.vs ∧ id ∈ γ.vs ∧
      srvBootLogOk γ.vs γ.boot ∧ id = bootGo.id cfg U ∧ bootGo.idRaftOk cfg U ∧
      (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) ∧
      -- the WAL store's phase: a saved WAL, undropped, read as `σ`, at the member's id and the member's directory
      o.w = .made md (c0 :: H) m ∧ o.dr = false ∧ walRead o.Hs = some σ ∧ o.ic.1 = id ∧
      a.dir = srvWalDirOf cfg.DataDir' ∧
      -- (#92 (C) route (ii)) the slot's namespace inside the WAL ops' mask, beside the store's, the history's and
      -- raft's cluster namespace (#92 7617527455)
      (↑Ns : CoPset) ⊆ WalFs.walAuMask \ ↑walStoreN ∧ (↑Ns : CoPset) ## ↑brHN ∧ (↑Ns : CoPset) ## ↑srvClusterN ∧
      -- the WAL store's extra body (`compKeepX`'s lifecycle half): timeless, kept by the drop record and (4(b) R6-3)
      -- by a born WAL's growth (catch-up's case (B) close)
      (∀ w, Timeless (X w)) ∧ walDropStable X ∧ walGrowStable X ∧
      -- (#92 H7-lend2 2026-12-09, ledger "bootRestartS.kept/.recover tie the data store") the data store is the member's:
      -- its directory `cfg.DataDir'` and its snapshot directory's invariant at the member's location (`dataRevTake`'s
      -- take is the store's own snapshot directory's; the comp level's `compDiskI`, `compRestartTie`)
      dc.dd = cfg.DataDir' ∧ γ.snapLoc id = some dc.γd ∧
      -- the data store's backend at `D`; the client at the member's names (the revival's take reads its image and
      -- removal facts)
      d.db = some D ∧ dataClAt cl γ γm⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    -- (keepfix (c) step 2, T5/T6) the files' hard state's term certifies its commit, the raft-term key its index
    (⌜σ.hs.Commit' = W64 0⌝ ∨ □ srvRtCert γ.cl σ.hs.Commit' σ.hs.Term') -∗ rkCert γ.cl (metaRaftTermOf D) -∗
    -- (4(b) P17-1, coordinator-E #84 7604878009) the cluster (catch-up's SetRaftTerm raise certifies its term through
    -- `srvCIPair_rtCert_termLe`); satisfiable: `bootRestartS.kept_isCluster`, from the member's cluster facts
    isCluster γ.cl srvClusterN -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        -- the WAL: code's witness, the store and the area's invariants, the code-held files, the area's share
        walRW γw γk γhw γhw2 o ∗
        walStore walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗ walAreaInv a ∗
        -- (#92 (C) route (ii)) the WAL stage before the first open, its credit, the slot's accessor, the record tie and
        -- the dangling snapshot records valid (#92 7617066994, 7616905037, 7618348539)
        Br .closed ∗ £ 1 ∗ brSlotAcc γ.cl Ns a γhw γhw2 o.Hs Br ∗ □ brRecTie γ.cl σ i (metaTermOf D) D ∗
        walDanglingValid γ.cl (γ.snapLoc id) o.Hs ∗
        walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- the data client's side, both opens' inputs (the revival's recovery open's), the client's certificate laws
        dataClientR cfg dc cl g γt d J i0 ∗ dataOpenIn g cl IC0 Out0 gic0 gout0 γo ∗
        -- (#92 D28 (1) C5, E #92 7613082197) the restart's first open re-keys the carried payload at the backend's data
        dataRekeyAt cl ((((⊤ \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN) D ∗
        dataKp g cl IC1 Out1 gic1 gout1 γo1 ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC0 Out0 gic0 gout0 γo rfl cl.hKBt)) ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC1 Out1 gic1 gout1 γo1 rfl cl.hKBt)) ∗
        srvRestartDirs cfg.DataDir' ∗
        -- the snapshot directory at the data store's images and removal facts (`snapHandle`'s), the generation's take
        -- token at its boot floor `cn` ((β′), applied by H7: was the member's removal counter `γm` at `cn`)
        (⌜γ.snapLoc id = some γd ∧ cn ≤ cl.idx D⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g) ∗
          dataTakeFree g cn) ∗
        -- the revival's take's inputs (`dataRevTake`): the generation's birth mark, the client's payload move
        walBornG g.γbn ∗ dataKBRev cl D i σ.base.index' ∗
        threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (σ' : StorContents) (Hs' : WalHist) (o' : WalRPh),
            ⌜catchUpRel σ o.Hs i (metaTermOf D) D σ' Hs' ∧ walRead Hs' = some σ' ∧ walReadFacts σ' ∧
              o'.Hs = Hs' ∧ o'.ic = o.ic ∧ o'.dr = o.dr⌝ ∗
            (∃ (h : WalH GF) (γH : GName),
              bootOkRK cfg γ id N dir σ' Hs' i L D M b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) ∗
              ⌜h.toWalA = a⌝ ∗ walRestartPostH2 X γw γhw γhw2 (token γtw) o' md h ∗
              -- (#92 (C) route (ii)) the WAL stage opened, code's view of the caught-up history, synced to its end
              Br (.opened γH) ∗ (∃ m0, brHView γH (walRestartHist Hs') m0) ∗
              walHSyncedLb h (walRestartHist Hs').length ∗
              ⌜walNoDangling (walRestartHist Hs') ∧
                walOkFrom (walRestartHist Hs').length (walRestartHist Hs')⌝ ∗
              walDanglingValid γ.cl (γ.snapLoc id) (walRestartHist Hs')) ∗
          dataKeptK dc cl g γt d J i0 D γo ∗
          dataTakeFree g cn ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g)) }})

/-- (4(b) P17-1, coordinator-E #84 7604878009) **`bootRestartS.kept`'s cluster premise is satisfiable**: a member's
cluster facts give `isCluster` at its cluster's raft names (`memberClusterFacts` → `srvRaftLogInv` → `srvClusterOk`, the
derivation of `CompLaws.lean`). Obligation: `.kept`'s comp-level caller, when written, discharges the premise by this. -/
theorem bootRestartS.kept_isCluster (C : MemberCl) :
    memberCrash.memberClusterFacts (GF := GF) C ⊢ isCluster C.γ.cl srvClusterN := by
  iintro #Hcf
  iunfold memberCrash.memberClusterFacts at Hcf
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hsrl, -⟩
  iunfold srvRaftLogInv at Hsrl
  icases Hsrl with ⟨-, Hok, -⟩
  iunfold srvClusterOk at Hok
  icases Hok with ⟨Hc, -⟩
  iexact Hc

/-- **The restart branch over the stores, the `.snap.db` recovery** (`bootstrapCrashContractK.recover` over the
stores; the data store's received image `j ↦ Ds`). -/
def bootRestartS.recover (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (σ : StorContents) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
      (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (γd γm : GName) (cn : Nat)
      (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (o : WalRPh) (md : WalMeta)
      (Ns : Namespace) (Br : BrSt → IProp GF)
      (c0 : StorContents) (H : List StorContents) (m : Nat)
      (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino)
      (IC0 IC1 : backend.Data → backend.Data → IProp GF) (Out0 Out1 : backend.Data → IProp GF)
      (gic0 gout0 γo gic1 gout1 γo1 : GName)
      -- (P-NSR G1, E OK #92 7617066994) the apply thread's link and the backend's extra invariant, as `bootContractL`
      (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      metaIs D (i, metaTermOf D) ∧
      walReadFacts σ ∧
      -- (#84 7592074441 item 3 (b), 7592429692, 2026-12-10) the bootstrap-log bounds for a boot member (`id ∈ γ.vs`):
      -- a member added later may save `Commit: 0` before it catches up (ledger 2026-12-10 "crash restart bounds")
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.commit) ∧ 0 < γ.cl.bootLen ∧
      γ.cl.bootLen = γ.boot.length ∧
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.b) ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧
      M = ∅ ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 60 ∧
      γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ γ.vs ≠ [] ∧ γ.vs.Nodup ∧ W64 0 ∉ γ.vs ∧ id ∈ γ.vs ∧
      srvBootLogOk γ.vs γ.boot ∧ id = bootGo.id cfg U ∧ bootGo.idRaftOk cfg U ∧
      (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) ∧
      o.w = .made md (c0 :: H) m ∧ o.dr = false ∧ walRead o.Hs = some σ ∧ o.ic.1 = id ∧
      a.dir = srvWalDirOf cfg.DataDir' ∧
      -- (#92 (C) route (ii)) the slot's namespace inside the WAL ops' mask, beside the store's, the history's and
      -- raft's cluster namespace (#92 7617527455)
      (↑Ns : CoPset) ⊆ WalFs.walAuMask \ ↑walStoreN ∧ (↑Ns : CoPset) ## ↑brHN ∧ (↑Ns : CoPset) ## ↑srvClusterN ∧
      (∀ w, Timeless (X w)) ∧ walDropStable X ∧
      -- the data store's backend at `D`, and the WAL snapshot's image `Ds` live, its data index not below the
      -- backend's (`dataRecLaw`'s premises, DATA-REC; D13 (1a), applied by H7; D26 (b) D3, #92 7609291060,
      -- 2026-12-11: the registry fact `dataRegAt` is gone from the pre, with the registry `γs`)
      d.db = some D ∧ dbLive Ds ∧ cl.idx D ≤ cl.idx Ds ∧
      -- (#92 H7-lend2 2026-12-09, ledger "bootRestartS.kept/.recover tie the data store") the data store is the member's:
      -- its directory `cfg.DataDir'` and its snapshot directory's invariant at the member's location (`dataRevTake`'s
      -- take is the store's own snapshot directory's; the comp level's `compDiskI`, `compRestartTie`)
      dc.dd = cfg.DataDir' ∧ γ.snapLoc id = some dc.γd ∧
      -- the client at the member's names (the revival's take reads its image and removal facts)
      dataClAt cl γ γm⌝ -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    -- (keepfix (c) step 2, T5/T6) the files' hard state's term certifies its commit, the raft-term key its index
    (⌜σ.hs.Commit' = W64 0⌝ ∨ □ srvRtCert γ.cl σ.hs.Commit' σ.hs.Term') -∗ rkCert γ.cl (metaRaftTermOf D) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    -- (keepfix (c) step 2, amendment 3) and its raft-term key certified (its image certificate's row)
    rkCert γ.cl (metaRaftTermOf Ds) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        walRW γw γk γhw γhw2 o ∗
        walStore walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗ walAreaInv a ∗
        -- (#92 (C) route (ii)) as `.kept`'s
        Br .closed ∗ £ 1 ∗ brSlotAcc γ.cl Ns a γhw γhw2 o.Hs Br ∗ □ brRecTie γ.cl σ i (metaTermOf D) D ∗
        walDanglingValid γ.cl (γ.snapLoc id) o.Hs ∗
        walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        -- the data client's side, both opens' inputs, the client's certificate laws
        dataClientR cfg dc cl g γt d J i0 ∗ dataOpenIn g cl IC0 Out0 gic0 gout0 γo ∗
        -- (#92 D28 (1) C5, E #92 7613082197) the restart's first open re-keys the carried payload at the backend's data
        dataRekeyAt cl ((((⊤ \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN) D ∗
        dataKp g cl IC1 Out1 gic1 gout1 γo1 ∗
        -- the client's payload move to the image (`dataRecLaw`'s, from the image's certificate)
        dataKBRen cl Ds ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC0 Out0 gic0 gout0 γo rfl cl.hKBt)) ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC1 Out1 gic1 gout1 γo1 rfl cl.hKBt)) ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ cn ≤ cl.idx D⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g) ∗
          dataTakeFree g cn) ∗
        -- the revival's take's inputs (`dataRevTake`): the generation's birth mark, the client's payload move
        walBornG g.γbn ∗ dataKBRev cl D i σ.base.index' ∗
        threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ (is i1 : Fs.Ino) (h : WalH GF) (γH : GName),
            bootOkRK cfg γ id N dir σ o.Hs j Ls Ds M b (some i1) (Lk := Lk) (Ir := Ir) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ walRestartPostH2 X γw γhw γhw2 (token γtw) o md h ∗
            -- (#92 (C) route (ii)) as `.kept`'s, at the restart's history
            Br (.opened γH) ∗ (∃ m0, brHView γH (walRestartHist o.Hs) m0) ∗
            walHSyncedLb h (walRestartHist o.Hs).length ∗
            ⌜walNoDangling (walRestartHist o.Hs) ∧ walOkFrom (walRestartHist o.Hs).length (walRestartHist o.Hs)⌝ ∗
            walDanglingValid γ.cl (γ.snapLoc id) (walRestartHist o.Hs)) ∗
          R' ∗ dataRecK dc cl g γt d J γo1 j ∗
          dataTakeFree g cn ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g)) }})

/-- **`compK`'s `Bt`**: the restart branch over the stores, both cases. -/
def bootRestartS (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) : IProp GF :=
  iprop(bootRestartS.kept R cfg U γ id N dir w ∗ bootRestartS.recover R cfg U γ id N dir w)

instance bootRestartS_persistent (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) :
    Persistent (bootRestartS (GF := GF) R cfg U γ id N dir w) := by
  unfold bootRestartS bootRestartS.kept bootRestartS.recover; infer_instance

/-- The drop record keeps the WAL's phase (`walAbsDrop` appends only to a non-empty history, the mark unchanged). -/
theorem walAbsDrop_fresh (Hs : WalHist) (w : WalAbs) : (walAbsDrop Hs w).fresh? = w.fresh? := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, _ | m⟩ <;> simp only [walAbsDrop] <;> split <;> simp [WalAbs.fresh?]

/-- The drop record keeps the WAL born or not. -/
theorem walAbsDrop_born (Hs : WalHist) (w : WalAbs) : (walAbsDrop Hs w).born = w.born := by
  rcases w with _ | ⟨md, H, m⟩
  · rfl
  · simp only [walAbsDrop]
    split
    · simp only [WalAbs.born]
      have hm : ∀ c, c ∈ (H ++ H.getLast?.toList).take m ↔ c ∈ H.take m := by
        intro c
        rcases Nat.le_total m H.length with h | h
        · rw [List.take_append_of_le_length h]
        · rw [List.take_append, List.take_of_length_le h, List.mem_append]
          constructor
          · rintro (hc | hc)
            · exact hc
            · exact List.mem_of_getLast? (Option.mem_toList.1 (List.mem_of_mem_take hc))
          · exact .inl
      exact propext ⟨fun ⟨c, hc, hne⟩ => ⟨c, (hm c).1 hc, hne⟩, fun ⟨c, hc, hne⟩ => ⟨c, (hm c).2 hc, hne⟩⟩
    · rfl

/-- **`compKeepX`'s extra body survives the drop record** (the store's lifecycle half reads only the phase and
whether the WAL is born, which the drop keeps). -/
theorem compWalLife_dropStable (γwf γbn γpn γwt : GName) : walDropStable (compWalLife (GF := GF) γwf γbn γpn γwt) := by
  intro Hs w
  unfold compWalLife compWalLifeU
  rw [walAbsDrop_fresh, walAbsDrop_born]

/-- (4(b) R6-3) **`compKeepX`'s extra body survives a born WAL's growth** (both states born, neither fresh). -/
theorem compWalLife_growStable (γwf γbn γpn γwt : GName) :
    walGrowStable (compWalLife (GF := GF) γwf γbn γpn γwt) := by
  intro md H m H' m' hb hpre hm
  have hb' : (WalAbs.made md H' m').born := by
    obtain ⟨c, hc, hne⟩ := hb
    obtain ⟨T, rfl⟩ := hpre
    refine ⟨c, ?_, hne⟩
    have : (H ++ T).take m' = H.take m' ++ T.take (m' - H.length) := List.take_append
    rw [this, List.mem_append]
    left
    have e : H.take m = (H.take m').take m := by rw [List.take_take, Nat.min_eq_left hm]
    rw [e] at hc; exact List.mem_of_mem_take hc
  have hf : ∀ k, (WalAbs.made md H m).fresh? ≠ some k := by
    intro k hk
    obtain ⟨c, hc, -⟩ := hb
    cases H with
    | nil => simp at hc
    | cons c0 H0 =>
      cases m with
      | zero => simp at hc
      | succ m => simp [WalAbs.fresh?] at hk
  unfold compWalLife compWalLifeU
  iintro (⟨%k, %hk, -⟩ | ⟨%md0, -, Hs, Hb⟩)
  · iexfalso; ipureintro; exact hf k hk
  · iright; iexists md0; iframe Hs Hb; ipureintro; exact hb'

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [inj : go.BasicIntoValInj]

/-- **`bootstrapBackend`'s restart arm at the WAL store's files forms** (`bootstrapBackend.wp_proofRestartAtM`'s
statement at `nt = false`: `Fw := bootFwL` of the store, pinned at the phase's ids, read `σ` and history, `FwT :=`
`bootFwT`, the same files with the phase's incarnation torn; `Ph` the member's snapshot directory's bare handle, the
take's token `snapSaved γd`). Holds: `bootRestartS.backend_of`, from the lent torn law. -/
abbrev bootRestartS.backend.law : Prop :=
  ∀ [MemStorReg GF] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName)
    (o : WalRPh) (σ : StorContents) (Pl : IProp GF) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF),
    o.dr = false → walRead o.Hs = some σ →
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) false
      (bootFwL (walRWB γw γk γhw γhw2 Pl)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs)
      (bootFwT (walRWB γw γk γhw γhw2 Pl)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd)

/-- **`bootRestartS.backend.law` holds** (`bootRestartG.backend_ofS`, `WalRestartVse.lean`): from the lent torn law
`hT` (open, SCAFFOLD.md "M4 Bt-WAL3") and the two callee laws (`hRS`: `recoverSnapshot.wp_proofAtM` at its callees;
`hBB`: `bootstrapBackend.wp_proofRestartAtM` at its callees), as hypotheses. -/
theorem bootRestartS.backend_of
    (hT : wal.ValidSnapshotEntries.tornLawL.law (GF := GF) (hG := hG))
    (hRS : ∀ [MemStorReg GF] Fw FwT Phd Tk,
      wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) false Fw FwT Phd Tk →
      recoverSnapshot.specAtM (GF := GF) (hG := hG) false Fw FwT Phd Tk)
    (hBB : ∀ [MemStorReg GF] Fw FwT Phd Tk, recoverSnapshot.specAtM (GF := GF) (hG := hG) false Fw FwT Phd Tk →
      bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) false Fw FwT Phd Tk) :
    bootRestartS.backend.law (GF := GF) (hG := hG) := by
  intro _ a X _ γw γk γhw γhw2 γnm γds γtw o σ Pl γd img Rm hdr hσ
  exact bootRestartG.backend_ofS (GF := GF) (hG := hG) hT (fun Fw FwT Phd Tk h => hRS Fw FwT Phd Tk h)
    (fun Fw FwT Phd Tk h => hBB Fw FwT Phd Tk h) a X γw γk γhw γhw2 γnm γds (token γtw) o σ hdr hσ Pl γd img Rm

/-- DATA's `dataPathLaw` is CORE's `bootPathLaw` (the same text). -/
theorem dataPathLaw_iff (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i : Fs.Ino) (md : BModeF HasLC.hasLC GF)
    (Qk : IProp GF) : dataPathLaw cfg Qc i md Qk ⊣⊢ bootPathLaw cfg Qc i md Qk := by
  unfold dataPathLaw bootPathLaw dataPathRow bootPathRow
  exact .rfl

theorem backendPath_child (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    dataBkPath cfg = Fs.child (config.snapDirOf cfg.DataDir') go!"db" := by
  simp [dataBkPath, config.backendPathOf, Fs.child, slashB]

/-- **The data client's side gives the store's handle and the birth certificate** (persistent; (β′), applied by H7). -/
theorem dataClientR_pers (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) :
    dataClientR cfg dc cl g γt d J i0 ⊢ dataClientR cfg dc cl g γt d J i0 ∗ isDataStore dc cl g γt ∗ dataBorn dc.γf := by
  iintro H
  iunfold dataClientR at H
  icases H with ⟨#Hds, Ha, #Hbo, Hon, Hv⟩
  iframe Hds Hbo
  iunfold dataClientR
  iframe Hds Ha Hbo Hon Hv

/-- **The revival's take at the data store** (D13; `bootRevTake` at the recovery's parameters, `dataRecLaw`'s): from the
snapshot directory's bare handle at the data store's images `dataImgG` and removal facts `dataRmG`, the store's handle
and birth certificate, and the generation's take token at its boot floor `cn ≤ idx D ≤ i < j` (`Rk`; (β′),
H7-restcrash 2026-12-09, applied by H7: was the member's counter `γm`), the take inside the store (`dataSnapTake`:
the token's half pins the store's floor, the removal counter raised past `j` inside the store), the generation's birth
mark (`dataRmG`'s guard) and the client's payload move `dataKBRev`: the image's certificate
(`dataImgG_parts`; D26 (b) D3, #92 7609291060, 2026-12-11: the registry fragment is gone, the take's mark carries
the image's data), at `srvImageM γ` (`dataClAt`) giving the meta keys and the committed pair
(`srvImageM_meta`) and, at `j ≠ 0`, `dbLive` and the index (`dataImgRec_of_srvImageM`), so `dataRecLaw` at `(j, Dj)`. -/
theorem dataRevTake (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (dc : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (IC0 IC1 : backend.Data → backend.Data → IProp GF) (Out0 Out1 : backend.Data → IProp GF)
    (gic0 gout0 γo gic1 gout1 γo1 : GName) (γd γm : GName) (cn : Nat) (i b : w64)
    (hnf : cfg.UnsafeNoFsync' = false) (hdb : d.db = some D) (hcl : dataClAt cl γ γm)
    (hD : cl.idx D ≤ uint.nat i) (hcn : cn ≤ cl.idx D) (hdd : dc.dd = cfg.DataDir') (hγd : γd = dc.γd) :
    snapDirInvB (config.snapDirOf cfg.DataDir') γd (dataImgG dc cl g) (dataRmG dc g) ∗ walBornG g.γbn ∗
      dataKBRev cl D i b ∗ isDataStore dc cl g γt ∗ dataBorn dc.γf ⊢
    bootRevTake cfg γ i b (snapSaved γd) (dataTakeFree g cn) (dataKp g cl IC1 Out1 gic1 gout1 γo1)
      (dataQc0 cfg dc cl g γt d J i0 D γo) (dataMd g cl IC0 Out0 gic0 gout0 γo) i0 srvRowShare (some srvRowShare)
      (fun _ _ _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (fun j => dataQuJ dc cl g γt d J γo1 b j)
      (fun j => dataQcJ cfg dc cl g γt d J γo1 b j) (fun j Ds => dataQrJ dc cl g γt d J b j Ds) := by
  obtain ⟨hI, hx⟩ := hcl
  iintro ⟨#Hsb, #Hbn, Hkr, #Hds, #Hbo⟩
  iunfold dataKBRev at Hkr
  icases Hkr with #Hkr
  iunfold bootRevTake
  iintro %j %hj Hsv Htf Hlc Hnc
  have hcj : cn < uint.nat j := by
    have h1 := hj.1
    have : uint.nat i < uint.nat j := by word
    omega
  subst γd
  ihave #Hsb' : iprop(snapDirInvB (config.snapDirOf dc.dd) dc.γd (dataImgG dc cl g) (dataRmG dc g)) $$ []
  · rw [hdd]; iexact Hsb
  -- (M′ C2) the lent take: the mark at the store's directory, code's half of the name's claim (`snapHeldQ … ½`)
  imod dataSnapTake dc cl g γt j cn hcj $$ Hlc Hds Hbo Hbn Hsb' Hsv Htf Hnc
    with ⟨Hnc, %Dj, %js, %ii, Hmk, Hheld, #HimgJ⟩
  ihave #Hc := dataImgG_parts dc cl g j Dj $$ HimgJ
  have hj0 : j ≠ W64 0 := by
    intro h
    have h1 := hj.1
    rw [h] at h1
    word
  ihave %hrec := dataImgRec_of_srvImageM cl γ hI hx j Dj hj0 $$ Hc
  ihave #Hmv := Hkr $$ %j %Dj %hj Hc
  ihave #HcM : iprop(srvImageM γ j Dj) $$ []
  · rw [← hI j Dj]; iexact Hc
  ihave ⟨%hm, #Hpr, #HrkJ⟩ := srvImageM_meta γ j Dj $$ HcM
  have hjD : uint.nat j ≤ cl.idx Dj := by rw [hrec.2]; exact Nat.le_refl _
  have hDj : cl.idx D < uint.nat j := by
    have h1 := hj.1
    have : uint.nat i < uint.nat j := by word
    omega
  -- (D10 R1) no `idx D ≤ idx Dj` for the move any more: its bound is at the payload's current data (`hTie`)
  ihave Hrec := dataRecLawL cfg dc cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 b j Dj
    (config.snapDirOf cfg.DataDir') js (fun i' => iprop(⌜i' = ii⌝)) cn hnf (backendPath_child cfg) hdd.symm hdb hrec.1
    hjD hDj (fun D' m hm => by rw [hx D', bkImage.metaIdxOf_encMeta hm.1]) $$ [$Hmv $Hmk]
  imodintro
  iframe Hnc
  iexists Dj, iprop(True), (1 : Qp).half, some (1 : Qp).half, js, (fun i' => iprop(⌜i' = ii⌝))
  isplitr
  · ipureintro; exact Qp.half_add_half 1
  isplitl [Hheld]
  · rw [← hdd]; iexact Hheld
  isplitr
  · ipureintro; exact hm
  isplitr
  · iexact Hpr
  isplitr
  · iexact HrkJ
  iintro %γB %P0 %W0 %Pk0 %P %W %Pk Hkp #Htag Ho
  iapply Hrec $$ Hkp Htag Ho

include wal_sem os_sem ioutil_sem walpb_sem raftpb_sem inj in
/-- **The kept case holds** (`bootstrap.wp_restartKeptG` at the stores). -/
theorem bootRestartS.kept_holds
    (hC : ∀ [MemStorReg GF], bootRestartG.callees (GF := GF) (hG := hG))
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existNamed.law (GF := GF) (hG := hG))
    (hBack : bootRestartS.backend.law (GF := GF) (hG := hG))
    (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (w : DirImage) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootRestartS.kept R cfg U γ id N dir w := by
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro #Hpkg
  unfold bootRestartS.kept
  iintro !> %σ %i %L %D %M %γd %γm %cn %a %X %γw %γk %γhw %γhw2 %γnm %γds %γtw %o %md %Ns %Br %c0 %H %m %dc %cl %g %γt %d %J %i0 %IC0
    %Out0 %gic0 %gout0 %γo %IC1 %Out1 %gic1 %gout1 %γo1 %Lk %Ir %Hp Himg #Hpair HrtC HrkC #HisC
  obtain ⟨Hbi, Hrf, Hbc, Hb32, Hb0, Hbi', Hbl, Hbeq, Hcok, Hfnc, Hwd, Hdb, Hso, Hwb, Hst, Hvot, Hcv, Hit, HM, Hbnd,
    Hrb, Hvsb, Hpsne, Hpsnd, Hps0, Hidps, Hlog, Hid, HidOk, Hdir, ho, hdr, hσ, hoid, Hadir, hNs1, hNs2, hNs3, hXt, hX, _hXg, hdd, hsl, hdb, hcl⟩ := Hp
  obtain ⟨hNs, hClu, hBN, hsub⟩ := brNs_masks hNs1 hNs2 hNs3
  -- (#84 item 3 (b)) the bootstrap-log bounds at this boot member (`id ∈ γ.vs`, the guard's)
  replace Hbc := Hbc Hidps
  replace Hbi' := Hbi' Hidps
  -- (P13-2 (ii)) N1's old bound, from the new one
  have Hb60 : γ.cl.bootLen ≤ 2 ^ 60 := by omega
  -- the backend's stored index is `i` (the image's meta keys): the revival's index bound
  icases Himg with ⟨%γkk, %A, %u, %hIm, Hmv⟩
  have hD : cl.idx D ≤ uint.nat i := by
    rw [hcl.2 D, bkImage.metaIdxOf_encMeta hIm.2.1.1]; exact Nat.le_refl _
  subst hoid
  haveI := hXt
  haveI : ReceiptBoundLe GF (2 ^ 60) := ⟨Hrb⟩
  have hnf : cfg.UnsafeNoFsync' = false := Hcok.2.2.2.2.2.2
  have hc : 0 < σ.commit := Nat.lt_of_lt_of_le Hbl Hbc
  have hdir' : a.dir = cfg.DedicatedWALDir' := by rw [Hadir, Hwd]
  -- (#92 (C) route (ii)) the store's closed facts, read first (`walStoreR_closedFacts`, G3): the history holder's
  -- instance takes the read history's commit and index facts
  by_cases hF3 : ∃ (dd : WalDur) (σ0 : StorContents), walFilesFactsC o.ic.1 o.ic.2 σ0 o.Hs dd ∧
    md = walMetaEnc o.ic.1 o.ic.2 ∧ m = o.Hs.length ∧ c0 :: H = walReadsOf o.Hs
  rotate_left
  · -- the store's closed rows have the facts
    iclear Hmv
    iintro %Φ
    iintro !> ⟨-, -, -, -, -, Hw, #Hst, -⟩ HΦ
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod Robust.walStoreR_closedFacts a X γw γk γhw γhw2 γnm γds (token γtw) o md c0 H m ho hdr ⊤
      CoPset.subseteq_top $$ [Hst Hw Hnc] with ⟨-, -, %hcf⟩
    · iframe Hst Hw Hnc
    exact absurd hcf hF3
  obtain ⟨dd, σ0, hfc0, hmd, hm, hcH⟩ := hF3
  have he0 : σ0 = σ := Option.some.inj (hfc0.2.1.symm.trans hσ)
  rw [he0] at hfc0
  have hHf : ∃ d, walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d := ⟨dd, hfc0⟩
  have hcl0 : walCommitLe o.Hs := hfc0.2.2.1
  have hm0 : walCommitMono o.Hs := hfc0.2.2.2.1
  have hidx0 : walIdxLe (2 ^ 61 - 1) o.Hs := hfc0.2.2.2.2.1
  rcases Nat.lt_or_ge σ.commit (uint.nat i) with _Hahead | Hic
  · -- (4(b) A6) the backend ahead of the WAL's commit: the core at catch-up's continuation point
    -- (`bootRestartG.walMid_ahead`)
    have hfr0 : σ ≠ walFresh := by
      intro h; rw [h] at hc; simp [StorContents.commit, walFresh] at hc
    have hHne : o.Hs ≠ [] := by
      intro h; rw [h, Robust.walRead_nil] at hσ; exact hfr0 (Option.some.inj hσ).symm
    -- (G6) the backend's index is within the index bound: a committed entry's
    ihave %hi : ⌜uint.nat i ≤ 2 ^ 61 - 1⌝ $$ []
    · icases Hpair with (%h0 | #Hp)
      · exfalso; rw [h0] at _Hahead; simp at _Hahead
      iunfold srvCIPair at Hp
      icases Hp with ⟨%l, %e, #Hl, %hle⟩
      ihave #Hf := readyFits_intro (GF := GF) γ.cl srvClusterN (by omega)
      ihave %hlen := isCommittedLogLb_small (GF := GF) γ.cl srvClusterN l $$ []
      · iframe Hf Hl
      ipureintro
      obtain ⟨hk0, hget, -⟩ := hle
      have := (List.getElem?_eq_some_iff.1 hget).1
      omega
    -- (G5) the extra body survives case (B)'s close
    have hX2 : ∀ (Hs2 : WalHist) (c2 : StorContents) (H2 : List StorContents),
        (∃ (rt : w64) (cs : ConfStateM) (al : Bool), Hs2 = (catchUpRes σ o.Hs i (metaTermOf D) rt cs al).2) →
        ¬ catchUpInLogσ σ (uint.nat i) (metaTermOf D) → c2 :: H2 = walReadsOf Hs2 →
        X o.drop.w ⊢ X (o.closedAt md Hs2 c2 H2).w := by
      intro Hs2 c2 H2 ⟨rt, cs, al, hH⟩ hnin hc2
      have hw : o.drop.w = walAbsDrop o.Hs (.made md (walReadsOf o.Hs) o.Hs.length) := by
        show walAbsDrop o.Hs o.w = _
        rw [ho, hcH, hm]
      have hT : Hs2 = walRestartHist o.Hs ++ [WalOpG.snap (catchUpMeta cs i (metaTermOf D)) al,
          WalOpG.save (catchUpHS σ.hs i (metaTermOf D) rt) []] := by
        rw [hH]; unfold catchUpRes; simp only [hnin, ↓reduceIte]
      have hw2 : (o.closedAt md Hs2 c2 H2).w = .made md (walReadsOf Hs2) Hs2.length := by
        show WalAbs.made md (c2 :: H2) Hs2.length = _
        rw [hc2]
      rw [hw, hw2, hT]
      exact Robust.walGrowStable_restart X _hXg hHne hσ hfr0 md _
    -- (P13-2 (ii)) fewer than `2 ^ 32` members
    have hDm : ∀ (bk : GMap GoString backend.BktData) (keys : List w64), membership.membersDecode bk →
        (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅ →
        (∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome) → keys.Nodup → keys.length < 2 ^ 32 := by
      intro bk keys hdec hDmb hk hnd
      refine membersKeys_lt_of_restModel γkk γ.boot i L D hIm.1 hIm.2.1 Hst Hcv.2 (by omega) keys hnd ?_
      intro k hkk
      obtain ⟨hmm, hrr⟩ := hdec
      obtain ⟨ms, hms, hndms⟩ := bootR_members_list _ hmm
      obtain ⟨rs, hrs⟩ := bootR_removed_list _ hrr
      obtain ⟨h1, -⟩ := membership.membersOf_decode_holds (bk.lookup go!"members")
        (bk.lookup go!"members_removed") ms rs hms hndms hrs
      have hdecE : membership.membersOfBk bk =
          membership.membersOf (bk.lookup go!"members") (bk.lookup go!"members_removed") := rfl
      have hkm : k ∈ ms.map (·.id) := by
        have h2 := (hk k).1 hkk
        rw [hdecE, ← Option.isSome_map (f := (·.2)), h1 k, Option.isSome_map, List.find?_isSome] at h2
        obtain ⟨x, hx, hxe⟩ := h2
        exact List.mem_map.2 ⟨x, hx, by simpa using hxe⟩
      obtain ⟨mm, hmm', rfl⟩ := List.mem_map.1 hkm
      rw [hDmb]
      exact Option.isSome_iff_exists.2 ⟨_, (hms _ _).2 ⟨mm, hmm', rfl, rfl⟩⟩
    -- the members buckets of every tracked view of `D` decode and are not empty (`catchUpBkAt`'s)
    have hbkF : ∀ d : mvcc.KBReal, membership.membersDecode (backend.rbData d.P D) ∧
        (membership.membersOfBk (backend.rbData d.P D)).1 ≠ ∅ := by
      intro dk
      refine ⟨membersDecode_rbData_of_image dk hIm.2.1, ?_⟩
      refine membersOfBk_ne_of_restModel γkk γ.boot γ.vs i L D (backend.rbData dk.P D) hIm.1 hIm.2.1 ?_ Hst Hcv.2
        Hpsne Hlog
      intro n hn
      rcases hn with rfl | rfl
      · exact rbData_real_lookup dk D _ (by simp [mvcc.restBuckets])
      · exact rbData_real_lookup dk D _ (by simp [mvcc.restBuckets])
    have hdne : a.dir ≠ [] := by rw [Hadir]; unfold srvWalDirOf; simp
    have hWFS := bootRestartG.walMid_ahead (GF := GF) (hG := hG) hStep hC cfg a X hX γw γk γhw γhw2 γnm γds
      (token γtw) o σ md c0 H m ho hdr hσ hc Hrf hdir' hdne γ.cl N i D (brQa γ.cl σ Br) Ns iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) hNs hHf hi hX2 hDm hbkF i0 Lk
      Ir Hfnc hnf (dataDir_len_of_walDir Hadir a.fits) Hb0 _Hahead Hbnd
    have hL := bootRestartG.lens_storeR (GF := GF) (hG := hG) hStep cfg a X hX γw γk γhw γhw2 γnm γds (token γtw) o σ md c0 H m ho hdr
      hσ hc Hrf hdir' Ns γ.cl i (metaTermOf D) D iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) hNs
    have hHL := brSlotAcc_walHistLaws γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br hσ hcl0 hm0 hidx0 Hrf hi
      hClu hBN hsub
    have hcore := bootstrap.wp_restartKeptCore (GF := GF) (hG := hG) hC false (X := Unit)
      (fun _ dd => snapDirInvB (config.snapDirOf dd) γd (dataImgG dc cl g) (dataRmG dc g))
      (fun _ => snapSaved γd) walStoreN (walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br)) (walClosedRowsX a X) (fun _ => iprop(True))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
        walAreaInv a) o o.drop o.iw
      (bootFwT (walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br))
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
      cfg U γ o.ic.1 N dir γ.vs σ o.Hs i L D M a o.ic.2 (dataTakeFree g cn) γd (dataImgG dc cl g)
      (dataRmG dc g) Lk Ir
      _ (catchUpPostH a X γw γk γhw γhw2 γnm γds (token γtw) o md (brQa γ.cl σ Br)) (catchUpRel σ o.Hs i (metaTermOf D) D) _ hL
      (fun _ => hBack a X γw γk γhw γhw2 γnm γds γtw o σ (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br) γd (dataImgG dc cl g) (dataRmG dc g) hdr hσ)
      (fun _ => bootRestartG.tornTail_storeR hC hStep a X hX γw γk γhw γhw2 γnm γds (token γtw) o σ md c0 H m ho hdr hσ Hrf hc
      Ns γ.cl i (metaTermOf D) D iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) hNs)
      (dataFx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo) (dataMd g cl IC0 Out0 gic0 gout0 γo) i0
      (dataQu0 dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo)
      (dataKp g cl IC1 Out1 gic1 gout1 γo1) (dataKeptK dc cl g γt d J i0 D γo) srvRowShare (some srvRowShare)
      (fun _ _ _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (fun j => dataQuJ dc cl g γt d J γo1 σ.base.index' j)
      (fun j => dataQcJ cfg dc cl g γt d J γo1 σ.base.index' j) (fun j Ds => dataQrJ dc cl g γt d J σ.base.index' j Ds) srvRowShare_fracRest (dataMd_tagOf g cl IC0 Out0 gic0 gout0 γo i0)
      (dataFx_exist hEx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo D) hWFS
      rfl Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hbl Hbeq Hid HidOk Hdir
      ⟨Hbi, Hrf, Hbc, Hb0, Hbi', Hcok, Hfnc, Hwd, Hdb, Hwb, Hst, Hvot, Hcv, Hit, Hbnd, Hadir⟩
      (fun _ => Hso)
    ihave Hc := hcore $$ Hpkg [Hmv] Hpair HrtC HrkC
    · iexists γkk, A, u
      iframe Hmv
      ipureintro; exact hIm
    icases Hpair with (%h0 | #HpairR)
    · exfalso; rw [h0] at _Hahead; simp at _Hahead
    iintro %Φ
    ihave Hc2 := Hc $$ %(fun v => iprop(|NC={⊤}=> Φ v))
    icases Hc2 with #Hc2
    iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hw, #Hst, #Hai, HBr, Hlc, #Hacc, #Htie, #Hdv, Hfh, Harea, #Htp, Hcl, Hin, Hrk,
      HKp, #Hl0, #Hl1, Hdirs, ⟨%hsd, Hpre, Hγm⟩, #Hbn, #Hkr, Htok, HLk, HIr⟩ HΦ
    -- (#92 (C) route (ii)) the history holder: the slot's accessor, the record tie and the backend's pair
    ihave #HL := hHL $$ []
    · isplitr
      · iexact Hacc
      isplitr
      · iexact Htie
      iright; iexact HpairR
    ihave Hw : walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br) o $$ [Hw HBr Hlc]
    · iunfold walRWB
      isplitl [Hw]
      · iexact Hw
      isplitl [HBr Hlc]
      · iframe HBr Hlc
      iexact HL
    icases snapDirPre_bare _ _ _ _ $$ Hpre with ⟨#Hsb, Hpre⟩
    icases dataClientR_pers cfg dc cl g γt d J i0 $$ Hcl with ⟨Hcl, #Hds, #Hbo⟩
    ihave HMc : memStorCells (GF := GF) M $$ []
    · rw [HM]; iapply memStorCells_empty
    ihave #HI0 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC0 Out0 gic0 gout0 γo $$ Hl0
    ihave #HI1 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC1 Out1 gic1 gout1 γo1 $$ Hl1
    ihave #Hstop := dataStop cfg dc cl g γt d J i0 D γo
    ihave #Hpath := dataPathLaw0 cfg dc cl g γt d J i0 D IC0 Out0 gic0 gout0 γo
    ihave Htake := dataRevTake cfg γ dc cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 γd γm cn i
      σ.base.index' hnf hdb hcl hD hsd.2 hdd (Option.some.inj (hsd.1.symm.trans hsl)) $$ [$Hsb $Hbn $Hkr $Hds $Hbo]
    iapply wp_ncfupd_post _ _ rfl
    iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Hcl Hin Hrk HKp Hdirs Hpre Hγm Htake Htok HLk HIr]
    · iframe Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Htp HKp Hdirs Htok Hγm
      isplitr
      · isplitr
        · iexact HL
        isplitr
        · iexact HisC
        iexact HpairR
      isplitr
      · isplitr
        · iexact Hst
        · iexact Hai
      isplitl [Hcl Hin]
      · iunfold dataFx; iframe Hcl Hin
      isplitl [Hrk]
      · iintro Hfx
        iapply dataOpen0 cfg dc cl g γt d J i0 D IC0 Out0 gic0 gout0 γo (config.snapDirOf cfg.DataDir') hnf
          (backendPath_child cfg) hdb $$ [Hfx Hrk]
        iframe Hfx
        ileft
        iexact Hrk
      isplitr
      · iexact HI0
      isplitr
      · iintro !> %_ %_ %_ %i'
        ihave H := HI1 $$ %i'
        iexact H
      isplitr
      · iexact Hstop
      isplitr
      · iapply (dataPathLaw_iff _ _ _ _ _).1; iexact Hpath
      isplitl [Hpre]
      · ileft; iexact Hpre
      isplitl [Htake]
      · iexists ()
        isplitr
        · iintro !>; iexact Hsb
        iunfold bootRevTake at Htake
        iexact Htake
      iframe HLk HIr
    inext
    iintro %b %err ⟨Htt, Hb⟩ Hnc
    icases Hb with (%Herr | ⟨%Herr, ⟨%σ', %Hs', %h, %Hrel, Hok, %ha, HPH⟩, -, HQk, -, Hγm, #Hsdo⟩)
    · imodintro; iframe Hnc
      iapply HΦ
      iframe Htt
      ileft; ipureintro; exact Herr
    obtain ⟨Hrel, hrf'⟩ := Hrel
    obtain ⟨rt, cs, al, hres⟩ : ∃ rt cs al, (σ', Hs') = catchUpRes σ o.Hs i (metaTermOf D) rt cs al := by
      rcases Hrel with ⟨hle, -, -⟩ | ⟨-, rt, cs, al, -, -, hres⟩
      · exfalso; omega
      · exact ⟨rt, cs, al, hres⟩
    have hHs' : Hs' = (catchUpRes σ o.Hs i (metaTermOf D) rt cs al).2 := congrArg Prod.snd hres
    have hσ' : σ' = (catchUpRes σ o.Hs i (metaTermOf D) rt cs al).1 := congrArg Prod.fst hres
    have hnd : walRestartHist Hs' = Hs' := by
      rw [hHs']; exact catchUpRes_restartHist hσ _Hahead
    have hrd' : walRead Hs' = some σ' := by
      rw [hHs', hσ']; exact catchUpRes_read hσ hfc0.2.2.2.1 _Hahead
    -- (#92 (C) route (ii)) the post's history rows: catch-up's history has no dangling record and its crash facts at
    -- its own length; the dangling records stay valid
    have hpost : walNoDangling Hs' ∧ walOkFrom Hs'.length Hs' := by
      obtain ⟨h1, h2, h3⟩ := catchUpRes_hist (cs := cs) (al := al) (rt := rt) (t := metaTermOf D) hσ Hrf hcl0 hm0
        hidx0 _Hahead hi
      rw [← hHs'] at h1 h2 h3
      refine ⟨?_, walOkFrom_len (by rw [hrd']; rfl) h1 h2 h3⟩
      rw [hHs']; exact walNoDangling_catchUpRes hσ hm0 _Hahead
    ihave #Hdv' := walDanglingValid_catchUp γ.cl (γ.snapLoc o.ic.1) hσ Hrel $$ Hdv
    iunfold catchUpPostH at HPH
    icases HPH with (HRA | ⟨%c2, %H2, %hc2, HP2, HQa', #Hsy⟩)
    · -- case (A): the second one-shot shot at the first open's handle
      imod Robust.walRestartPostRA_settle a X γw γk γhw γhw2 γnm γds (token γtw) Ns o.Hs γ.cl σ i (metaTermOf D) D
        iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) o ⟨o.drop.w, o.iw, Hs', o.dr, o.ic⟩
        Hs' md h ha ⟨Robust.walAbsDrop_of_restartHist hnd o.drop.w, rfl, rfl, hnd⟩ hNs
        $$ [HRA Hnc] with ⟨Hnc, Hpr, HQa', #Hsy⟩
      · iframe HL HRA Hnc
      iunfold brQa at HQa'
      icases HQa' with ⟨%γH, %m0, %S, %γtk, HBr, Hv, -, -, -⟩
      imodintro; iframe Hnc
      iapply HΦ
      iframe Htt
      iright
      iframe HQk Hγm Hsdo
      isplitr
      · ipureintro; exact Herr
      iexists σ', Hs', ⟨o.drop.w, o.iw, Hs', o.dr, o.ic⟩
      isplitr
      · ipureintro
        exact ⟨Hrel, hrd', hrf', rfl, rfl, rfl⟩
      rw [hnd]
      iexists h, γH
      iframe Hok Hpr HBr Hsy Hdv'
      isplitr
      · ipureintro; exact ha
      isplitl [Hv]
      · iexists m0; iexact Hv
      ipureintro; exact hpost
    · -- case (B): the reopen, already settled
      iunfold brQa at HQa'
      icases HQa' with ⟨%γH, %m0, %S, %γtk, HBr, Hv, -, -, -⟩
      imodintro; iframe Hnc
      iapply HΦ
      iframe Htt
      iright
      iframe HQk Hγm Hsdo
      isplitr
      · ipureintro; exact Herr
      iexists σ', Hs', o.closedAt md Hs' c2 H2
      isplitr
      · ipureintro
        exact ⟨Hrel, hrd', hrf', rfl, rfl, hdr.symm⟩
      rw [hnd]
      iexists h, γH
      iframe Hok HP2 HBr Hsy Hdv'
      isplitr
      · ipureintro; exact ha
      isplitl [Hv]
      · iexists m0; iexact Hv
      ipureintro; exact hpost
  have hL := bootRestartG.lens_storeR (GF := GF) (hG := hG) hStep cfg a X hX γw γk γhw γhw2 γnm γds (token γtw) o σ md c0 H m ho hdr
    hσ hc Hrf hdir' Ns γ.cl i (metaTermOf D) D iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) hNs
  have hHL := brSlotAcc_walHistLaws γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br hσ hcl0 hm0 hidx0 Hrf
    (by have := Hrf.2.2.2.1; have := Hrf.2.1; omega) hClu hBN hsub
  have hcore := bootstrap.wp_restartKeptG (GF := GF) (hG := hG) hC false (X := Unit)
    (fun _ dd => snapDirInvB (config.snapDirOf dd) γd (dataImgG dc cl g) (dataRmG dc g))
    (fun _ => snapSaved γd) walStoreN (walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br)) (walClosedRowsX a X) (fun _ => iprop(True))
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      walAreaInv a) o o.drop o.iw
    (bootFwT (walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
        walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
    cfg U γ o.ic.1 N dir γ.vs σ o.Hs i L D M a o.ic.2 (dataTakeFree g cn) γd (dataImgG dc cl g)
    (dataRmG dc g) Lk Ir
    _ (walRestartPostR a X γw γk γhw γhw2 γnm γds (token γtw) (brQa γ.cl σ Br) o md) hL (fun _ => .rfl)
    (fun _ => hBack a X γw γk γhw γhw2 γnm γds γtw o σ (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br) γd (dataImgG dc cl g) (dataRmG dc g) hdr hσ)
    (fun _ => bootRestartG.tornTail_storeR hC hStep a X hX γw γk γhw γhw2 γnm γds (token γtw) o σ md c0 H m ho hdr hσ Hrf hc
      Ns γ.cl i (metaTermOf D) D iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) hNs)
    (dataFx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo) (dataMd g cl IC0 Out0 gic0 gout0 γo) i0
    (dataQu0 dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo)
    (dataKp g cl IC1 Out1 gic1 gout1 γo1) (dataKeptK dc cl g γt d J i0 D γo) srvRowShare (some srvRowShare)
    (fun _ _ _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (fun j => dataQuJ dc cl g γt d J γo1 σ.base.index' j)
    (fun j => dataQcJ cfg dc cl g γt d J γo1 σ.base.index' j) (fun j Ds => dataQrJ dc cl g γt d J σ.base.index' j Ds) srvRowShare_fracRest (dataMd_tagOf g cl IC0 Out0 gic0 gout0 γo i0)
    (dataFx_exist hEx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo D)
    rfl Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hbl Hbeq Hid HidOk Hdir
    ⟨Hbi, Hic, Hrf, Hbc, Hb0, Hbi', Hcok, Hfnc, Hwd, Hdb, Hwb, Hst, Hvot, Hcv, Hit, Hbnd, Hadir⟩
    (fun _ => Hso)
  ihave Hc := hcore $$ Hpkg [Hmv] Hpair HrtC HrkC
  · iexists γkk, A, u
    iframe Hmv
    ipureintro; exact hIm
  iintro %Φ
  ihave Hc2 := Hc $$ %(fun v => iprop(|NC={⊤}=> Φ v))
  icases Hc2 with #Hc2
  iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hw, #Hst, #Hai, HBr, Hlc, #Hacc, #Htie, #Hdv, Hfh, Harea, #Htp, Hcl, Hin, Hrk,
    HKp, #Hl0, #Hl1, Hdirs, ⟨%hsd, Hpre, Hγm⟩, #Hbn, #Hkr, Htok, HLk, HIr⟩ HΦ
  -- (#92 (C) route (ii)) the history holder (the backend not ahead: no pair needed)
  ihave #HL := hHL $$ []
  · isplitr
    · iexact Hacc
    isplitr
    · iexact Htie
    ileft; ipureintro; exact Hic
  ihave Hw : walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br) o $$ [Hw HBr Hlc]
  · iunfold walRWB
    isplitl [Hw]
    · iexact Hw
    isplitl [HBr Hlc]
    · iframe HBr Hlc
    iexact HL
  icases snapDirPre_bare _ _ _ _ $$ Hpre with ⟨#Hsb, Hpre⟩
  icases dataClientR_pers cfg dc cl g γt d J i0 $$ Hcl with ⟨Hcl, #Hds, #Hbo⟩
  ihave HMc : memStorCells (GF := GF) M $$ []
  · rw [HM]; iapply memStorCells_empty
  ihave #HI0 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC0 Out0 gic0 gout0 γo $$ Hl0
  ihave #HI1 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC1 Out1 gic1 gout1 γo1 $$ Hl1
  ihave #Hstop := dataStop cfg dc cl g γt d J i0 D γo
  ihave #Hpath := dataPathLaw0 cfg dc cl g γt d J i0 D IC0 Out0 gic0 gout0 γo
  ihave Htake := dataRevTake cfg γ dc cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 γd γm cn i
    σ.base.index' hnf hdb hcl hD hsd.2 hdd (Option.some.inj (hsd.1.symm.trans hsl)) $$ [$Hsb $Hbn $Hkr $Hds $Hbo]
  iapply wp_ncfupd_post _ _ rfl
  iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Hcl Hin Hrk HKp Hdirs Hpre Hγm Htake Htok HLk HIr]
  · iframe Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Htp HKp Hdirs Htok Hγm
    isplitr
    · isplitr
      · iexact Hst
      · iexact Hai
    isplitl [Hcl Hin]
    · iunfold dataFx; iframe Hcl Hin
    isplitl [Hrk]
    · iintro Hfx
      iapply dataOpen0 cfg dc cl g γt d J i0 D IC0 Out0 gic0 gout0 γo (config.snapDirOf cfg.DataDir') hnf
        (backendPath_child cfg) hdb $$ [Hfx Hrk]
      iframe Hfx
      ileft
      iexact Hrk
    isplitr
    · iexact HI0
    isplitr
    · iintro !> %_ %_ %_ %i'
      ihave H := HI1 $$ %i'
      iexact H
    isplitr
    · iexact Hstop
    isplitr
    · iapply (dataPathLaw_iff _ _ _ _ _).1; iexact Hpath
    isplitl [Hpre]
    · ileft; iexact Hpre
    isplitl [Htake]
    · iexists ()
      isplitr
      · iintro !>; iexact Hsb
      iunfold bootRevTake at Htake
      iexact Htake
    iframe HLk HIr
  inext
  iintro %b %err ⟨Htt, Hb⟩ Hnc
  icases Hb with (%Herr | ⟨%Herr, ⟨%h, Hok, %ha, Hpr⟩, -, HQk, -, Hγm, #Hsdo⟩)
  · imodintro; iframe Hnc
    iapply HΦ
    iframe Htt
    ileft; ipureintro; exact Herr
  -- not ahead: catch-up wrote nothing; the second one-shot shot at the first open's handle
  imod Robust.walRestartPostRA_settle a X γw γk γhw γhw2 γnm γds (token γtw) Ns o.Hs γ.cl σ i (metaTermOf D) D
    iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) o o (walRestartHist o.Hs) md h ha
    ⟨rfl, rfl, rfl, rfl⟩ hNs $$ [Hpr Hnc] with ⟨Hnc, Hpr, HQa', #Hsy⟩
  · iframe HL Hnc
    iapply (Robust.walRestartPostR_RA a X γw γk γhw γhw2 γnm γds (token γtw) (brQa γ.cl σ Br) o md h).1
    iexact Hpr
  iunfold brQa at HQa'
  icases HQa' with ⟨%γH, %m0, %S, %γtk, HBr, Hv, -, -, -⟩
  -- the post's history rows at the restart's history (catch-up wrote nothing)
  have hpost : walNoDangling (walRestartHist o.Hs) ∧
      walOkFrom (walRestartHist o.Hs).length (walRestartHist o.Hs) :=
    ⟨walNoDangling_restartHist hm0, walOkFrom_len (by rw [walRead_restartHist, hσ]; rfl)
      ((walCommitLe_restartHist o.Hs).2 hcl0) (walCommitMono_restartHist hm0) (walIdxLe_restartHist.2 hidx0)⟩
  ihave #Hdv' := walDanglingValid_restartHist γ.cl (γ.snapLoc o.ic.1) o.Hs $$ Hdv
  imodintro; iframe Hnc
  iapply HΦ
  iframe Htt
  iright
  iframe HQk Hγm Hsdo
  isplitr
  · ipureintro; exact Herr
  iexists σ, o.Hs, o
  isplitr
  · ipureintro
    exact ⟨Or.inl ⟨Hic, rfl, rfl⟩, hσ, Hrf, rfl, rfl, rfl⟩
  iexists h, γH
  iframe Hok Hpr HBr Hsy Hdv'
  isplitr
  · ipureintro; exact ha
  isplitl [Hv]
  · iexists m0; iexact Hv
  ipureintro; exact hpost

include wal_sem os_sem ioutil_sem walpb_sem raftpb_sem inj in
/-- **The recover case holds** (`bootstrap.wp_restartRecoverG` at the stores). -/
theorem bootRestartS.recover_holds
    (hC : ∀ [MemStorReg GF], bootRestartG.callees (GF := GF) (hG := hG))
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existNamed.law (GF := GF) (hG := hG))
    (hBack : bootRestartS.backend.law (GF := GF) (hG := hG))
    (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (w : DirImage) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootRestartS.recover R cfg U γ id N dir w := by
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro #Hpkg
  unfold bootRestartS.recover
  iintro !> %σ %i %D %j %Ls %Ds %M %R' %γd %γm %cn %a %X %γw %γk %γhw %γhw2 %γnm %γds %γtw %o %md %Ns %Br %c0 %H %m %dc %cl %g %γt %d %J %i0
    %IC0 %IC1 %Out0 %Out1 %gic0 %gout0 %γo %gic1 %gout1 %γo1 %Lk %Ir %Hp HpairD HrtC HrkC Himg Hpair HrkS
  obtain ⟨Hij, Hjb, Hmeta, Hrf, Hbc, Hbl, Hbeq, Hbb, Hb0, Hcok, Hfnc, Hwd, Hdb, Hso, Hwb, Hst, Hvot, Hcv, Hit,
    HDne, HM, Hbnd, Hrb, Hvsb, Hpsne, Hpsnd, Hps0, Hidps, Hlog, Hid, HidOk, Hdir, ho, hdr, hσ, hoid, Hadir, hNs1, hNs2, hNs3, hXt, hX, hdb,
    hDs, -, hdd, hsl, hcl⟩ := Hp
  obtain ⟨hNs, hClu, hBN, hsub⟩ := brNs_masks hNs1 hNs2 hNs3
  -- (#84 item 3 (b)) the bootstrap-log bounds at this boot member (`id ∈ γ.vs`, the guard's)
  replace Hbc := Hbc Hidps
  replace Hbb := Hbb Hidps
  -- the backend's stored index is `i` (its meta keys): the revival's index bound
  have hD : cl.idx D ≤ uint.nat i := by
    rw [hcl.2 D, bkImage.metaIdxOf_encMeta (i := i) Hmeta.1]; exact Nat.le_refl _
  subst hoid
  haveI := hXt
  haveI : ReceiptBoundLe GF (2 ^ 60) := ⟨Hrb⟩
  have hnf : cfg.UnsafeNoFsync' = false := Hcok.2.2.2.2.2.2
  have hc : 0 < σ.commit := Nat.lt_of_lt_of_le Hbl Hbc
  have hdir' : a.dir = cfg.DedicatedWALDir' := by rw [Hadir, Hwd]
  -- (#92 (C) route (ii)) the store's closed facts, read first (`walStoreR_closedFacts`, G3)
  by_cases hF3 : ∃ (dd : WalDur) (σ0 : StorContents), walFilesFactsC o.ic.1 o.ic.2 σ0 o.Hs dd ∧
    md = walMetaEnc o.ic.1 o.ic.2 ∧ m = o.Hs.length ∧ c0 :: H = walReadsOf o.Hs
  rotate_left
  · -- the store's closed rows have the facts
    iclear HpairD HrtC HrkC Himg Hpair HrkS
    iintro %Φ
    iintro !> ⟨-, -, -, -, -, Hw, #Hst, -⟩ HΦ
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod Robust.walStoreR_closedFacts a X γw γk γhw γhw2 γnm γds (token γtw) o md c0 H m ho hdr ⊤
      CoPset.subseteq_top $$ [Hst Hw Hnc] with ⟨-, -, %hcf⟩
    · iframe Hst Hw Hnc
    exact absurd hcf hF3
  obtain ⟨dd, σ0, hfc0, -, -, -⟩ := hF3
  have he0 : σ0 = σ := Option.some.inj (hfc0.2.1.symm.trans hσ)
  rw [he0] at hfc0
  have hcl0 : walCommitLe o.Hs := hfc0.2.2.1
  have hm0 : walCommitMono o.Hs := hfc0.2.2.2.1
  have hidx0 : walIdxLe (2 ^ 61 - 1) o.Hs := hfc0.2.2.2.2.1
  -- the backend's index below the snapshot's (`i < σ.b ≤ σ.commit`): the holder needs no pair
  have hic : uint.nat i ≤ σ.commit := by have := Hrf.2.2.1; omega
  have hHL := brSlotAcc_walHistLaws γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br hσ hcl0 hm0 hidx0 Hrf
    (by have := Hrf.2.2.2.1; have := Hrf.2.1; omega) hClu hBN hsub
  have hL := bootRestartG.lens_storeR (GF := GF) (hG := hG) hStep cfg a X hX γw γk γhw γhw2 γnm γds (token γtw) o σ md c0 H m ho hdr
    hσ hc Hrf hdir' Ns γ.cl i (metaTermOf D) D iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) hNs
  have hcore := bootstrap.wp_restartRecoverG (GF := GF) (hG := hG) hC false (X := Unit)
    (fun _ dd => snapDirInvB (config.snapDirOf dd) γd (dataImgG dc cl g) (dataRmG dc g))
    (fun _ => snapSaved γd) walStoreN (walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br)) (walClosedRowsX a X) (fun _ => iprop(True))
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      walAreaInv a) o o.drop o.iw
    (bootFwT (walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
        walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
    cfg U γ o.ic.1 N dir γ.vs σ o.Hs i D j Ls Ds M R' a o.ic.2 (dataTakeFree g cn) γd (dataImgG dc cl g)
    (dataRmG dc g) Lk Ir
    _ (walRestartPostR a X γw γk γhw γhw2 γnm γds (token γtw) (brQa γ.cl σ Br) o md) hL (fun _ => .rfl)
    (fun _ => hBack a X γw γk γhw γhw2 γnm γds γtw o σ (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br) γd (dataImgG dc cl g) (dataRmG dc g) hdr hσ)
    (fun _ => bootRestartG.tornTail_storeR hC hStep a X hX γw γk γhw γhw2 γnm γds (token γtw) o σ md c0 H m ho hdr hσ Hrf hc
      Ns γ.cl i (metaTermOf D) D iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) hNs)
    (dataFx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo) (dataMd g cl IC0 Out0 gic0 gout0 γo) i0
    (dataQu0 dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo)
    (dataKp g cl IC1 Out1 gic1 gout1 γo1) (dataRecK dc cl g γt d J γo1 j) srvRowShare (some srvRowShare)
    (fun _ _ _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (fun j => dataQuJ dc cl g γt d J γo1 σ.base.index' j)
    (fun j => dataQcJ cfg dc cl g γt d J γo1 σ.base.index' j) (fun j Ds => dataQrJ dc cl g γt d J σ.base.index' j Ds)
    srvRowShare_fracRest (dataMd_tagOf g cl IC0 Out0 gic0 gout0 γo i0)
    (fun _ _ _ i => dataMd_tagOf g cl IC1 Out1 gic1 gout1 γo1 i)
    (dataFx_exist hEx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo D)
    rfl Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk Hdir Hmeta Hbeq
    ⟨Hij, Hjb, Hrf, Hbc, Hbb, Hb0, Hcok, Hfnc, Hwd, Hdb, Hso, Hwb, Hst, Hvot, Hcv, Hit, HDne, Hbnd, Hadir⟩
  -- (T+B1) the image's index is `j` (`dataRecLaw`'s `hidx`): its stored index key (`imageRestAt`) read by the client's
  -- index reader (`dataClAt`)
  icases Himg with ⟨%γkI, %AI, %uI, %hImg, HmI⟩
  have hidx : cl.idx Ds = uint.nat j := by
    rw [hcl.2 Ds, bkImage.metaIdxOf_encMeta (i := j) hImg.2.1.1]
  ihave Hc := hcore $$ Hpkg HpairD HrtC HrkC [HmI] Hpair HrkS
  · iexists γkI, AI, uI
    iframe HmI
    ipureintro; exact hImg
  iintro %Φ
  ihave Hc2 := Hc $$ %(fun v => iprop(|NC={⊤}=> Φ v))
  icases Hc2 with #Hc2
  iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hw, #Hst, #Hai, HBr, Hlc, #Hacc, #Htie, #Hdv, Hfh, Harea, #Htp, Hsh, Hcl, Hin,
    Hrk, HKp, HKB, #Hl0, #Hl1, Hdirs, ⟨%hsd, Hpre, Hγm⟩, #Hbn, #Hkr, Htok, HLk, HIr⟩ HΦ
  -- (#92 (C) route (ii)) the history holder
  ihave #HL := hHL $$ []
  · isplitr
    · iexact Hacc
    isplitr
    · iexact Htie
    ileft; ipureintro; exact hic
  ihave Hw : walRWB γw γk γhw γhw2 (brPl γ.cl Ns a γhw γhw2 o.Hs σ i (metaTermOf D) D Br) o $$ [Hw HBr Hlc]
  · iunfold walRWB
    isplitl [Hw]
    · iexact Hw
    isplitl [HBr Hlc]
    · iframe HBr Hlc
    iexact HL
  icases snapDirPre_bare _ _ _ _ $$ Hpre with ⟨#Hsb, Hpre⟩
  icases dataClientR_pers cfg dc cl g γt d J i0 $$ Hcl with ⟨Hcl, #Hds, #Hbo⟩
  ihave Htake := dataRevTake cfg γ dc cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 γd γm cn i
    σ.base.index' hnf hdb hcl hD hsd.2 hdd (Option.some.inj (hsd.1.symm.trans hsl)) $$ [$Hsb $Hbn $Hkr $Hds $Hbo]
  ihave HMc : memStorCells (GF := GF) M $$ []
  · rw [HM]; iapply memStorCells_empty
  ihave #HI0 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC0 Out0 gic0 gout0 γo $$ Hl0
  ihave #HI1 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC1 Out1 gic1 gout1 γo1 $$ Hl1
  ihave #Hstop := dataStop cfg dc cl g γt d J i0 D γo
  have hjb : j = σ.base.index' := by
    have : σ.b = uint.nat σ.base.index' := rfl
    simp only [uint.nat] at this Hjb
    word
  ihave #Hrec := dataRecLaw cfg dc cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 σ.base.index' j hjb Ds
    (config.snapDirOf cfg.DataDir') hnf (backendPath_child cfg) hdb hDs hidx
    (fun D' m hm => by rw [hcl.2 D', bkImage.metaIdxOf_encMeta hm.1]) $$ HKB
  iapply wp_ncfupd_post _ _ rfl
  iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Hsh Hcl Hin Hrk HKp Hdirs Hpre Hγm Htake Htok HLk HIr]
  · iframe Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Htp Hsh HKp Hdirs Htok Hγm
    isplitr
    · isplitr
      · iexact Hst
      · iexact Hai
    isplitl [Hcl Hin]
    · iunfold dataFx; iframe Hcl Hin
    isplitl [Hrk]
    · iintro Hfx
      iapply dataOpen0 cfg dc cl g γt d J i0 D IC0 Out0 gic0 gout0 γo (config.snapDirOf cfg.DataDir') hnf
        (backendPath_child cfg) hdb $$ [Hfx Hrk]
      iframe Hfx
      ileft
      iexact Hrk
    isplitr
    · iexact HI0
    isplitr
    · iintro !> %_ %_ %_ %i'
      ihave H := HI1 $$ %i'
      iexact H
    isplitr
    · iexact Hstop
    isplitr
    · iexact Hrec
    isplitr
    · iintro %is %i1
      iapply (dataPathLaw_iff _ _ _ _ _).1
      iapply dataPathLawJ cfg dc cl g γt d J IC1 Out1 gic1 gout1 γo1 σ.base.index' j i1
    isplitl [Hpre]
    · ileft; iexact Hpre
    isplitl [Htake]
    · iexists ()
      isplitr
      · iintro !>; iexact Hsb
      iunfold bootRevTake at Htake
      iexact Htake
    iframe HLk HIr
  inext
  iintro %b %err ⟨Htt, Hb⟩ Hnc
  icases Hb with (%Herr | ⟨%Herr, ⟨%is, %i1, %h, Hok, %ha, Hpr⟩, HR', HQk, -, Hγm, #Hsdo⟩)
  · imodintro; iframe Hnc
    iapply HΦ
    iframe Htt
    ileft; ipureintro; exact Herr
  -- catch-up at `j = σ.b ≤ σ.commit` wrote nothing; the second one-shot shot at the first open's handle
  imod Robust.walRestartPostRA_settle a X γw γk γhw γhw2 γnm γds (token γtw) Ns o.Hs γ.cl σ i (metaTermOf D) D
    iprop(Br .closed ∗ £ 1) (fun Hs => Br (.shut Hs)) (brQa γ.cl σ Br) o o (walRestartHist o.Hs) md h ha
    ⟨rfl, rfl, rfl, rfl⟩ hNs $$ [Hpr Hnc] with ⟨Hnc, Hpr, HQa', #Hsy⟩
  · iframe HL Hnc
    iapply (Robust.walRestartPostR_RA a X γw γk γhw γhw2 γnm γds (token γtw) (brQa γ.cl σ Br) o md h).1
    iexact Hpr
  iunfold brQa at HQa'
  icases HQa' with ⟨%γH, %m0, %S, %γtk, HBr, Hv, -, -, -⟩
  -- the post's history rows at the restart's history (catch-up wrote nothing)
  have hpost : walNoDangling (walRestartHist o.Hs) ∧
      walOkFrom (walRestartHist o.Hs).length (walRestartHist o.Hs) :=
    ⟨walNoDangling_restartHist hm0, walOkFrom_len (by rw [walRead_restartHist, hσ]; rfl)
      ((walCommitLe_restartHist o.Hs).2 hcl0) (walCommitMono_restartHist hm0) (walIdxLe_restartHist.2 hidx0)⟩
  ihave #Hdv' := walDanglingValid_restartHist γ.cl (γ.snapLoc o.ic.1) o.Hs $$ Hdv
  imodintro; iframe Hnc
  iapply HΦ
  iframe Htt
  iright
  iframe HR' HQk Hγm Hsdo
  isplitr
  · ipureintro; exact Herr
  iexists is, i1, h, γH
  iframe Hok Hpr HBr Hsy Hdv'
  isplitr
  · ipureintro; exact ha
  isplitl [Hv]
  · iexists m0; iexact Hv
  ipureintro; exact hpost

include wal_sem os_sem ioutil_sem walpb_sem raftpb_sem inj in
/-- **`bootRestartK.law` at the stores' contract** (`compK`'s `Bt := bootRestartS`), from the callee specs.
(T+B1, H7-D10e 2026-12-09: `dataRen_step`'s `hTie`, open since D10 R1, is discharged.) (Until D10 it was vacuous: `bootRestartS`'s pre holds `dataOpenIn`, whose `kbStepI`/`kbSyncI` over `dataKB`
no resource satisfied, ledger "`dataKBStep.law` is refutable"; they are the client's since D10, `dataKBStep_holds`.) -/
theorem bootRestartS_holds
    (hC : ∀ [MemStorReg GF], bootRestartG.callees (GF := GF) (hG := hG))
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existNamed.law (GF := GF) (hG := hG))
    (hBack : bootRestartS.backend.law (GF := GF) (hG := hG)) :
    bootRestartK.law (GF := GF) (hG := hG)
      (fun R cfg U γ id N dir w => bootRestartS R cfg U γ id N dir w) := by
  intro R cfg U γ id N dir w
  iintro #Hpkg
  unfold bootRestartS
  isplitl
  · iapply bootRestartS.kept_holds hC hStep hEx hBack R cfg U γ id N dir w $$ Hpkg
  · iapply bootRestartS.recover_holds hC hStep hEx hBack R cfg U γ id N dir w $$ Hpkg

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
