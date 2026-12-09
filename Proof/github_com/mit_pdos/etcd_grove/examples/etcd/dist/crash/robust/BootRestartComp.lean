/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt-ASM; branch `robust-m4-bt-asm/2026-12-09`, not for landing).** The concrete contract
`Bt` of `compK` (`RestartComp.lean`): `bootstrap(cfg)`'s restart branch over the two stores, and its proof
`bootRestartS_holds : bootRestartK.law (bootRestartS …)` from the callee specs (defs tier: they are hypotheses; a
linking module applies it to the linked specs).

`bootRestartS R cfg U γ id N dir w := bootRestartS.kept … ∗ bootRestartS.recover …`, `bootstrapCrashContractK`'s two
cases (`CrashContractK.lean`) with the keep slot's rows replaced by the stores, each the instance of CORE's
`bootstrap.wp_restartKeptG`/`wp_restartRecoverG` (`BootRestartG.lean`) at
* the WAL store's lens `bootRestartG.lens_storeR` (`WalRestartLens.lean`): `Wt := walRW γw γk γhw`, `Sl :=` the store
  `walStore walStoreN γw (fun w => walRepR a γk γhw w ∗ X w) (token γtw)` (`X` the store's extra body, round 2) with `walAreaInv a`, phases `o`/`o.drop`, the result
  `walRestartPostH`; the backend's files forms `bootFwL`/`bootFwT` at it, `nt = false` (WAL3 round 2b: a crash may
  tear the WAL's tail; the torn law is the lent `wal.ValidSnapshotEntries.tornLawL.law`, a hypothesis of
  `bootRestartS.backend_of`; the torn tail `bootRestartG.tornTail_storeR`, proved), `Ph` the member's snapshot
  directory's bare handle, the revival's token `snapSaved γd`, its take `bootRevTake` a pre conjunct (the data store's,
  open: DATA-REC); the kept case takes `storage.snapOpensOk` (a revival recovers);
* the data store's modes (`DataRestartOpen.lean`): `md0 := dataMd … γo`, `Fx := dataFx`, `Qu0 := dataQu0`,
  `Qc0 = Qs := dataQc0`, the path laws `dataPathLaw0`/`dataPathLawJ` (`dataPathLaw` is CORE's `bootPathLaw`, the
  same text: definitional). The kept case needs no recovery: `Kp := True` and the snapshot opens' mode is `md0`'s
  (`bmJ` is read only by the recovery and the take, which `nt` and `σ.b ≤ i` exclude); the recover case takes
  `Kp := dataKp`, `bmJ := dataMd … γo1`, `dataRecLaw` at the WAL snapshot's pair (its premises, DATA-REC: `dbLive Ds`,
  `cl.idx D ≤ cl.idx Ds` and the client's payload move `dataKBRen cl D Ds`, in the recover case's pre).
The kept case's revival parameters stay trivial (`Kp := True`, `QuJ`/`QcJ`/`QrJ := True`, `bmJ := md0`'s mode): with
`nt = false` a torn WAL reaches the take there too, so they are open with the take (D13).
The pre is the custody's resources (code's WAL witness, `walFilesH`, the area's share, the stores' invariants,
`walAreaInv`, the data client's side) and the image's facts; the stores' names and states are bound inside the `□ ∀`
(`compK`'s `Bt` does not take them). The posts leave the data store at the open in flight (`dataKeptK`/`dataRecK`),
which the caller steps to `run true` (`dataPostRun`/`dataPostRec`, an update with two credits).

DATA's `sorry`s (D9b: `dataBkROpen_tok` under `dataRecLaw`, listed in SCAFFOLD.md "M4 Bt-DATA") are reached; this
file adds none. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartLens
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartVse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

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
    |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
      storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
      ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf Dj)) ∗
      (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
        Kp -∗ tagIno γo.db (md0.at i0).tagOf -∗
          openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
        bkRecParts cfg j Dj γo (md0.at i0).tagOf c2 s2 (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk))

/-- **The restart branch over the stores, the backend kept** (`bootstrapCrashContractK.kept` with the slot's rows
replaced by the WAL store at the phase `o` and the data store at `d`; see the file header). -/
def bootRestartS.kept (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (σ : StorContents) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (γd γm : GName) (cn : Nat)
      -- the WAL store: its area, names, code's phase and the phase's closed form
      (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γtw : GName) (o : WalRPh) (md : WalMeta)
      (c0 : StorContents) (H : List StorContents) (m : Nat)
      -- the data store: its names, abstract state, the backend file's claim, the open's mode
      (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino)
      (IC0 : backend.Data → backend.Data → IProp GF) (Out0 : backend.Data → IProp GF) (gic0 gout0 γo : GName),
    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      γ.cl.bootLen ≤ uint.nat i ∧ 0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      clusterVerLogOk L ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      M = ∅ ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 60 ∧
      -- the raft names (`bootContract`'s crashed case's ties)
      γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ γ.vs ≠ [] ∧ γ.vs.Nodup ∧ W64 0 ∉ γ.vs ∧ id ∈ γ.vs ∧
      srvBootLogOk γ.vs γ.boot ∧ id = bootGo.id cfg U ∧ bootGo.idRaftOk cfg U ∧
      (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) ∧
      -- the WAL store's phase: a saved WAL, undropped, read as `σ`, at the member's id and the member's directory
      o.w = .made md (c0 :: H) m ∧ o.dr = false ∧ walRead o.Hs = some σ ∧ o.ic.1 = id ∧
      a.dir = srvWalDirOf cfg.DataDir' ∧
      -- the WAL store's extra body (`compKeepX`'s lifecycle half): timeless, kept by the drop record
      (∀ w, Timeless (X w)) ∧ walDropStable X ∧
      -- the data store's backend at `D`
      d.db = some D⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        -- the WAL: code's witness, the store and the area's invariants, the code-held files, the area's share
        walRW γw γk γhw o ∗ walStore walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a ∗
        walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- the data client's side, the open's inputs, the client's certificate law
        dataClientR cfg dc cl g γt d J i0 ∗ dataOpenIn g cl IC0 Out0 gic0 gout0 γo ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC0 Out0 gic0 gout0 γo rfl cl.hKBt)) ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ cn ≤ uint.nat i + 1⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
          monoNatAuthOwn γm 1 cn) ∗
        -- the revival's take (the data store's, open: DATA-REC), at the kept case's recovery parameters
        bootRevTake cfg γ i σ.base.index' (snapSaved γd) (monoNatAuthOwn γm 1 cn) iprop(True)
          (dataQc0 cfg dc cl g γt d J i0 D γo) (dataMd g cl IC0 Out0 gic0 gout0 γo) i0 srvRowShare
          (some srvRowShare) (fun _ _ _ => dataMd g cl IC0 Out0 gic0 gout0 γo) (fun _ _ => iprop(True))
          (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ h : WalH GF, bootOkRK cfg γ id N dir σ o.Hs i L D M b (some i0) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ walRestartPostH X γw γhw (token γtw) o md h) ∗
          dataKeptK dc cl g γt d J i0 D γo ∗
          monoNatAuthOwn γm 1 cn ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1))) }})

/-- **The restart branch over the stores, the `.snap.db` recovery** (`bootstrapCrashContractK.recover` over the
stores; the data store's received image `j ↦ Ds`). -/
def bootRestartS.recover (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (σ : StorContents) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
      (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (γd γm : GName) (cn : Nat)
      (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γtw : GName) (o : WalRPh) (md : WalMeta)
      (c0 : StorContents) (H : List StorContents) (m : Nat)
      (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino)
      (IC0 IC1 : backend.Data → backend.Data → IProp GF) (Out0 Out1 : backend.Data → IProp GF)
      (gic0 gout0 γo gic1 gout1 γo1 : GName),
    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      metaIs D (i, metaTermOf D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ 0 < γ.cl.bootLen ∧
      γ.cl.bootLen = γ.boot.length ∧
      γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      clusterVerLogOk Ls ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧
      M = ∅ ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 60 ∧
      γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ γ.vs ≠ [] ∧ γ.vs.Nodup ∧ W64 0 ∉ γ.vs ∧ id ∈ γ.vs ∧
      srvBootLogOk γ.vs γ.boot ∧ id = bootGo.id cfg U ∧ bootGo.idRaftOk cfg U ∧
      (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) ∧
      o.w = .made md (c0 :: H) m ∧ o.dr = false ∧ walRead o.Hs = some σ ∧ o.ic.1 = id ∧
      a.dir = srvWalDirOf cfg.DataDir' ∧
      (∀ w, Timeless (X w)) ∧ walDropStable X ∧
      -- the data store's backend at `D`, and the WAL snapshot's image `Ds` live, its data index not below the
      -- backend's (`dataRecLaw`'s premises, DATA-REC; D13 (1a), applied by H7: the image's registry fact
      -- `dataRegAt` in the pre, in place of `d.snaps !! j = some Ds`)
      d.db = some D ∧ dbLive Ds ∧ cl.idx D ≤ cl.idx Ds⌝ -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        walRW γw γk γhw o ∗ walStore walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a ∗
        walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        -- the data client's side, both opens' inputs, the client's certificate laws
        dataClientR cfg dc cl g γt d J i0 ∗ dataOpenIn g cl IC0 Out0 gic0 gout0 γo ∗
        dataKp g cl IC1 Out1 gic1 gout1 γo1 ∗
        -- the client's payload move to the image (`dataRecLaw`'s, from the image's certificate)
        dataKBRen cl D Ds ∗
        -- (D13 (1a), applied by H7) the image `Ds` in the data component's registry at `j` (the snapshot take's)
        dataRegAt dc j Ds ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC0 Out0 gic0 gout0 γo rfl cl.hKBt)) ∗
        (□ ∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg))
          (.crash i cl.KBc IC1 Out1 gic1 gout1 γo1 rfl cl.hKBt)) ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ cn ≤ σ.b + 1⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
          monoNatAuthOwn γm 1 cn) ∗
        -- the revival's take (the data store's, open: DATA-REC), at the recovery's parameters
        bootRevTake cfg γ i σ.base.index' (snapSaved γd) (monoNatAuthOwn γm 1 cn) (dataKp g cl IC1 Out1 gic1 gout1 γo1)
          (dataQc0 cfg dc cl g γt d J i0 D γo) (dataMd g cl IC0 Out0 gic0 gout0 γo) i0 srvRowShare
          (some srvRowShare) (fun _ _ _ => dataMd g cl IC1 Out1 gic1 gout1 γo1)
          (fun j => dataQuJ dc cl g γt d J γo1 j) (fun j => dataQcJ cfg dc cl g γt d J γo1 j)
          (fun j Ds => dataQrJ dc cl g γt d J j Ds) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ (is i1 : Fs.Ino) (h : WalH GF), bootOkRK cfg γ id N dir σ o.Hs j Ls Ds M b (some i1) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ walRestartPostH X γw γhw (token γtw) o md h) ∗
          R' ∗ dataRecK dc cl g γt d J γo1 j ∗
          monoNatAuthOwn γm 1 cn ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1))) }})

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
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, _ | m⟩ <;> simp only [walAbsDrop] <;> split <;> simp [WalAbs.born]

/-- **`compKeepX`'s extra body survives the drop record** (the store's lifecycle half reads only the phase and
whether the WAL is born, which the drop keeps). -/
theorem compWalLife_dropStable (γwf γbn γpn : GName) : walDropStable (compWalLife (GF := GF) γwf γbn γpn) := by
  intro Hs w
  unfold compWalLife compWalLifeU
  rw [walAbsDrop_fresh, walAbsDrop_born]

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
  ∀ [MemStorReg GF] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γtw : GName)
    (o : WalRPh) (σ : StorContents) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
    o.dr = false → walRead o.Hs = some σ →
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) false
      (bootFwL (walRW γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
          walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs)
      (bootFwT (walRW γw γk γhw)
        iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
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
  intro _ a X _ γw γk γhw γtw o σ γd img Rm hdr hσ
  exact bootRestartG.backend_ofS (GF := GF) (hG := hG) hT (fun Fw FwT Phd Tk h => hRS Fw FwT Phd Tk h)
    (fun Fw FwT Phd Tk h => hBB Fw FwT Phd Tk h) a X γw γk γhw (token γtw) o σ hdr hσ γd img Rm

/-- DATA's `dataPathLaw` is CORE's `bootPathLaw` (the same text). -/
theorem dataPathLaw_iff (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i : Fs.Ino) (md : BModeF HasLC.hasLC GF)
    (Qk : IProp GF) : dataPathLaw cfg Qc i md Qk ⊣⊢ bootPathLaw cfg Qc i md Qk := by
  unfold dataPathLaw bootPathLaw dataPathRow bootPathRow
  exact .rfl

theorem backendPath_child (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    dataBkPath cfg = Fs.child (config.snapDirOf cfg.DataDir') go!"db" := by
  simp [dataBkPath, config.backendPathOf, Fs.child, slashB]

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
  iintro !> %σ %i %L %D %M %γd %γm %cn %a %X %γw %γk %γhw %γtw %o %md %c0 %H %m %dc %cl %g %γt %d %J %i0 %IC0
    %Out0 %gic0 %gout0 %γo %Hp Himg Hpair
  obtain ⟨Hbi, Hic, Hrf, Hbc, Hb0, Hbi', Hbl, Hbeq, Hcok, Hfnc, Hwd, Hdb, Hso, Hwb, Hst, Hvot, Hcv, Hit, HM, Hbnd,
    Hrb, Hvsb, Hpsne, Hpsnd, Hps0, Hidps, Hlog, Hid, HidOk, Hdir, ho, hdr, hσ, hoid, Hadir, hXt, hX, hdb⟩ := Hp
  subst hoid
  haveI := hXt
  haveI : ReceiptBoundLe GF (2 ^ 60) := ⟨Hrb⟩
  have hnf : cfg.UnsafeNoFsync' = false := Hcok.2.2.2.2.2.2
  have hc : 0 < σ.commit := Nat.lt_of_lt_of_le Hbl Hbc
  have hdir' : a.dir = cfg.DedicatedWALDir' := by rw [Hadir, Hwd]
  have hL := bootRestartG.lens_storeR (GF := GF) (hG := hG) hStep cfg a X hX γw γk γhw (token γtw) o σ md c0 H m ho hdr
    hσ hc Hrf hdir'
  have hcore := bootstrap.wp_restartKeptG (GF := GF) (hG := hG) hC false (X := Unit)
    (fun _ dd => snapDirInvB (config.snapDirOf dd) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)))
    (fun _ => snapSaved γd) walStoreN (walRW γw γk γhw) (walClosedRowsX a X) (fun _ => iprop(True))
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
      walAreaInv a) o o.drop o.iw
    (bootFwT (walRW γw γk γhw)
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
        walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
    cfg U γ o.ic.1 N dir γ.vs σ o.Hs i L D M a o.ic.2 (monoNatAuthOwn γm 1 cn) γd (srvImageM γ)
    (fun j => monoNatLbOwn γm (uint.nat j + 1)) TLink.triv (fun _ => iprop(True))
    _ (walRestartPostH X γw γhw (token γtw) o md) hL (fun _ => .rfl)
    (fun _ => hBack a X γw γk γhw γtw o σ γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) hdr hσ)
    (fun _ => bootRestartG.tornTail_storeR hC hStep a X hX γw γk γhw (token γtw) o σ md c0 H m ho hdr hσ Hrf)
    (dataFx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo) (dataMd g cl IC0 Out0 gic0 gout0 γo) i0
    (dataQu0 dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo)
    iprop(True) (dataKeptK dc cl g γt d J i0 D γo) srvRowShare (some srvRowShare)
    (fun _ _ _ => dataMd g cl IC0 Out0 gic0 gout0 γo) (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
    (fun _ _ _ => iprop(True)) srvRowShare_fracRest (dataMd_tagOf g cl IC0 Out0 gic0 gout0 γo i0)
    (dataFx_exist hEx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo D)
    rfl Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hbl Hbeq Hid HidOk Hdir
    ⟨Hbi, Hic, Hrf, Hbc, Hb0, Hbi', Hcok, Hfnc, Hwd, Hdb, Hwb, Hst, Hvot, Hcv, Hit, Hbnd, Hadir⟩
    (fun _ => Hso)
  ihave Hc := hcore $$ Hpkg Himg Hpair
  iintro %Φ
  ihave Hc2 := Hc $$ %Φ
  icases Hc2 with #Hc2
  iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hw, #Hst, #Hai, Hfh, Harea, #Htp, Hcl, Hin, #Hl0, Hdirs,
    ⟨%hsd, Hpre, Hγm⟩, Htake, Htok⟩ HΦ
  icases snapDirPre_bare _ _ _ _ $$ Hpre with ⟨#Hsb, Hpre⟩
  ihave HMc : memStorCells (GF := GF) M $$ []
  · rw [HM]; iapply memStorCells_empty
  ihave #HI0 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC0 Out0 gic0 gout0 γo $$ Hl0
  ihave #Hstop := dataStop cfg dc cl g γt d J i0 D γo
  ihave #Hpath := dataPathLaw0 cfg dc cl g γt d J i0 D IC0 Out0 gic0 gout0 γo
  iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Hcl Hin Hdirs Hpre Hγm Htake Htok]
  · iframe Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Htp Hdirs Htok Hγm
    isplitr
    · isplitr
      · iexact Hst
      · iexact Hai
    isplitl [Hcl Hin]
    · iunfold dataFx; iframe Hcl Hin
    isplitr
    · iintro Hfx
      iapply dataOpen0 cfg dc cl g γt d J i0 D IC0 Out0 gic0 gout0 γo (config.snapDirOf cfg.DataDir') hnf
        (backendPath_child cfg) hdb $$ Hfx
    isplitr
    · iexact HI0
    isplitr
    · iintro !> %_ %_ %_ %i'
      ihave H := HI0 $$ %i'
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
    simp only [TLink.triv]
    isplitr
    · itrivial
    iintro %_; itrivial
  inext
  iintro %b %err ⟨Htt, Hb⟩
  iapply HΦ
  iframe Htt
  icases Hb with (%Herr | ⟨%Herr, Hok, -, HQk, -, Hγm, #Hsdo⟩)
  · ileft; ipureintro; exact Herr
  iright
  iframe Hok HQk Hγm Hsdo
  ipureintro; exact Herr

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
  iintro !> %σ %i %D %j %Ls %Ds %M %R' %γd %γm %cn %a %X %γw %γk %γhw %γtw %o %md %c0 %H %m %dc %cl %g %γt %d %J %i0
    %IC0 %IC1 %Out0 %Out1 %gic0 %gout0 %γo %gic1 %gout1 %γo1 %Hp HpairD Himg Hpair
  obtain ⟨Hij, Hjb, Hmeta, Hrf, Hbc, Hbl, Hbeq, Hbb, Hb0, Hcok, Hfnc, Hwd, Hdb, Hso, Hwb, Hst, Hvot, Hcv, Hit,
    HDne, HM, Hbnd, Hrb, Hvsb, Hpsne, Hpsnd, Hps0, Hidps, Hlog, Hid, HidOk, Hdir, ho, hdr, hσ, hoid, Hadir, hXt, hX, hdb,
    hDs, hidx⟩ := Hp
  subst hoid
  haveI := hXt
  haveI : ReceiptBoundLe GF (2 ^ 60) := ⟨Hrb⟩
  have hnf : cfg.UnsafeNoFsync' = false := Hcok.2.2.2.2.2.2
  have hc : 0 < σ.commit := Nat.lt_of_lt_of_le Hbl Hbc
  have hdir' : a.dir = cfg.DedicatedWALDir' := by rw [Hadir, Hwd]
  have hL := bootRestartG.lens_storeR (GF := GF) (hG := hG) hStep cfg a X hX γw γk γhw (token γtw) o σ md c0 H m ho hdr
    hσ hc Hrf hdir'
  have hcore := bootstrap.wp_restartRecoverG (GF := GF) (hG := hG) hC false (X := Unit)
    (fun _ dd => snapDirInvB (config.snapDirOf dd) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)))
    (fun _ => snapSaved γd) walStoreN (walRW γw γk γhw) (walClosedRowsX a X) (fun _ => iprop(True))
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
      walAreaInv a) o o.drop o.iw
    (bootFwT (walRW γw γk γhw)
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
        walAreaInv a) o a o.ic.1 o.ic.2 σ o.Hs o.iw)
    cfg U γ o.ic.1 N dir γ.vs σ o.Hs i D j Ls Ds M R' a o.ic.2 (monoNatAuthOwn γm 1 cn) γd (srvImageM γ)
    (fun j => monoNatLbOwn γm (uint.nat j + 1)) TLink.triv (fun _ => iprop(True))
    _ (walRestartPostH X γw γhw (token γtw) o md) hL (fun _ => .rfl)
    (fun _ => hBack a X γw γk γhw γtw o σ γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) hdr hσ)
    (fun _ => bootRestartG.tornTail_storeR hC hStep a X hX γw γk γhw (token γtw) o σ md c0 H m ho hdr hσ Hrf)
    (dataFx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo) (dataMd g cl IC0 Out0 gic0 gout0 γo) i0
    (dataQu0 dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo) (dataQc0 cfg dc cl g γt d J i0 D γo)
    (dataKp g cl IC1 Out1 gic1 gout1 γo1) (dataRecK dc cl g γt d J γo1 j) srvRowShare (some srvRowShare)
    (fun _ _ _ => dataMd g cl IC1 Out1 gic1 gout1 γo1) (fun j => dataQuJ dc cl g γt d J γo1 j)
    (fun j => dataQcJ cfg dc cl g γt d J γo1 j) (fun j Ds => dataQrJ dc cl g γt d J j Ds)
    srvRowShare_fracRest (dataMd_tagOf g cl IC0 Out0 gic0 gout0 γo i0)
    (fun _ _ _ i => dataMd_tagOf g cl IC1 Out1 gic1 gout1 γo1 i)
    (dataFx_exist hEx cfg dc cl g γt d J i0 IC0 Out0 gic0 gout0 γo D)
    rfl Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk Hdir Hmeta Hbeq
    ⟨Hij, Hjb, Hrf, Hbc, Hbb, Hb0, Hcok, Hfnc, Hwd, Hdb, Hso, Hwb, Hst, Hvot, Hcv, Hit, HDne, Hbnd, Hadir⟩
  ihave Hc := hcore $$ Hpkg HpairD Himg Hpair
  iintro %Φ
  ihave Hc2 := Hc $$ %Φ
  icases Hc2 with #Hc2
  iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hw, #Hst, #Hai, Hfh, Harea, #Htp, Hsh, Hcl, Hin, HKp, HKB, #HrgJ, #Hl0, #Hl1, Hdirs,
    ⟨%hsd, Hpre, Hγm⟩, Htake, Htok⟩ HΦ
  icases snapDirPre_bare _ _ _ _ $$ Hpre with ⟨#Hsb, Hpre⟩
  ihave HMc : memStorCells (GF := GF) M $$ []
  · rw [HM]; iapply memStorCells_empty
  ihave #HI0 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC0 Out0 gic0 gout0 γo $$ Hl0
  ihave #HI1 := dataIcLaw γ.cl (bootP (storage.openLimit cfg)) g cl IC1 Out1 gic1 gout1 γo1 $$ Hl1
  ihave #Hstop := dataStop cfg dc cl g γt d J i0 D γo
  ihave #Hrec := dataRecLaw cfg dc cl g γt d J i0 D IC0 IC1 Out0 Out1 gic0 gout0 γo gic1 gout1 γo1 j Ds
    (config.snapDirOf cfg.DataDir') hnf (backendPath_child cfg) hdb hDs hidx $$ [$HKB $HrgJ]
  iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Hsh Hcl Hin HKp Hdirs Hpre Hγm Htake Htok]
  · iframe Hzap Hfg Hvoff Hro Hreg HMc Hw Hfh Harea Htp Hsh HKp Hdirs Htok Hγm
    isplitr
    · isplitr
      · iexact Hst
      · iexact Hai
    isplitl [Hcl Hin]
    · iunfold dataFx; iframe Hcl Hin
    isplitr
    · iintro Hfx
      iapply dataOpen0 cfg dc cl g γt d J i0 D IC0 Out0 gic0 gout0 γo (config.snapDirOf cfg.DataDir') hnf
        (backendPath_child cfg) hdb $$ Hfx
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
      iapply dataPathLawJ cfg dc cl g γt d J IC1 Out1 gic1 gout1 γo1 j i1
    isplitl [Hpre]
    · ileft; iexact Hpre
    isplitl [Htake]
    · iexists ()
      isplitr
      · iintro !>; iexact Hsb
      iunfold bootRevTake at Htake
      iexact Htake
    simp only [TLink.triv]
    isplitr
    · itrivial
    iintro %_; itrivial
  inext
  iintro %b %err ⟨Htt, Hb⟩
  iapply HΦ
  iframe Htt
  icases Hb with (%Herr | ⟨%Herr, Hok, HR', HQk, -, Hγm, #Hsdo⟩)
  · ileft; ipureintro; exact Herr
  iright
  iframe Hok HR' HQk Hγm Hsdo
  ipureintro; exact Herr

include wal_sem os_sem ioutil_sem walpb_sem raftpb_sem inj in
/-- **`bootRestartK.law` at the stores' contract** (`compK`'s `Bt := bootRestartS`), from the callee specs. -/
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
