/- Lean-first (no Rocq counterpart).

**Guarded restart WAL-to-bootstrap definitions and bridge lemmas (`RestartBootWiredDefsLinked`)**:
defines the clean post-release restart resource bundles (`bootRestPreH`, `bootRestPostPreH`,
`bootPoolPreH`, `mvccPreOpenWand`, `restartGateLive`, `bootOkRKPreH`, `bootContractRCQPreH`)
carried after immediate Interval 1A release (`etcdStorage_openM.of_parts_pre` +
`restartOpenGateInv_release` right after `X04.restart_backend_RtWired` returns) through
`bootstrapWALFromSnapshot`, `cluster.Finalize` (restart arm), `buildConfStateFromV3store`,
`bootstrapRaft`, and into `NewServer` / `start`:
* Exposes `Hit : uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0` directly in `bootContractRCQPreH` so
  `restartBootSeed_of_hit` discharges `restartBootSeed gBoot γA γrn` without touching
  `restartFactsLaw` or the raft seam (#92 7715330802).
* Preserves distinct `Pk := rtClaimRow` vs `Pkh := heldClaimRow` on `isBackendS ... Pk Pkh`,
  `monoNatLbOwn gBoot 0`, `bootSeal gBoot i`, `mvccPreOpenWand`, and `restartGateLive`.
* Provides `boot_storageRMP_of_poolPreH`, `ckHalf_of_quarter_and_lpQ`, `restartBootSeed_of_hit`,
  and `bootRestartG.okRKPreH`.

Linking tier (`*Linked`). -/
module

public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartStartBridgeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotRestartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBootPoolLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSnapshotName
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreezeHeld
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootRestartG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.ImageClass

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend storage
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The remaining half-image storage-open wand returned by `mvcc.api.etcdStorage_openM.of_parts_pre`
after splitting off `mvcc.preNewImageWit bk D` into `restartOpenGateInv_release`. -/
def mvccPreOpenWand (bk : mvcc.KBReal) (Pk : IProp GF) (D : Data) (L : mvcc.Log) (c : Int) (u : Bool)
    (Pr : GMap GoString BktData → IProp GF) : IProp GF :=
  iprop(□ (∀ γ b', mvcc.keySized γ bk.P b') ∗ mvcc.api.mvccImage D L c u ∗
    isBackend bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk bk.be Pr ∗ rdPool bk.γB bk.P bk.be ∗
    rdStock bk.γB bk.P bk.be ∗ dlInit bk.γB ∗ srSlot bk.γB bk.be ∗
    mvcc.api.mvccWReg bk.gx ∗ mvcc.rbUpdAllFor bk.γB Pr ∗ wbTok bk.γB ∗ wbTok bk.γB ∗
    □ (⧗ 1 ={⊤}=∗ wbTok bk.γB) ∗ mvcc.api.storageRest (mvcc.api.etcdStorage bk) ={⊤}=∗
    mvcc.prStamp bk.gx Pr ∗ mvcc.api.mvccStorageForPre bk Pk L c u D ∗ rdTok bk.γB bk.P bk.be ∗ rdTok bk.γB bk.P bk.be)

/-- Live Interval 2 restart gate bundle carried across `bootstrap(cfg)` into `NewServer(cfg)` after
immediate Interval 1A release: holds `restartOpenGateInv` (Arm 3, Stage 0), `restartLendInv`,
`γst (1/2) none`, `token γret`, `lw (1/8) none` (for `crPublish`), `lastWriteHalf`, and the caller's
remaining `ck (1/4)` (which combines with `crPublish`'s `lpQ` = `1/8` to form `apply.claimFrac38`). -/
def restartGateLive (γr : ReadNames) (γA : ApplyNames) (bk : mvcc.KBReal) (D : Data)
    (A0 : List EntryModel) (ρ lw : GName) (γs : KVSNames) : IProp GF :=
  iprop(∃ (π0 : ApplyPhys) (γpre γcl γst γret : GName),
    ⌜γA.ph = futPhys π0 bk.γB⌝ ∗
    restartOpenGateInv γr γA π0 bk.γB bk.P bk.gx ρ γpre γcl lw D A0 ∗
    dghostVar γpre DFrac.discard true ∗
    dghostVar γcl DFrac.discard (some (bk, γst, γret, γs) : GateRel) ∗
    restartLendInv γA ρ γret lw ∗
    dghostVar γst (DFrac.own (1 : Qp).half) (none : PrePubPhase) ∗
    token γret ∗
    dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
    lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half.half) (claimOfP bk.P D))

/-! ### 2. Distinct-`Pkh` guarded-restart `bootOkRKPreH` and `bootContractRCQPreH` -/

/-- Exact distinct-`Pkh` + `bootPoolPreH` + `mvccPreOpenWand` + `monoNatLbOwn gBoot 0` +
`restartGateLive` twin of `bootOkRK` (crash-mode restart with `hw := some h`, `t := some i0`),
exposing the active writer token name `ρ : GName` explicitly so `SnapshotRow.guarded p` and
`memberSelectedStoreAt ... ρ` share the exact same `ρ`. -/
def bootOkRKPreH (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (γr : ReadNames)
    (id : w64) (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64)
    (A : List EntryModel) (D : Data) (u : Bool) (M : GMap Loc MemStorNamesRec) (b : Loc) (i0 : Fs.Ino)
    (h : WalH GF) (γB : BNames) (gBoot : GName) (tag : Option Nat) (ρ lw : GName) (γs : KVSNames)
    (Lk : TLink GF) (Ir : BNames → IProp GF) (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (HkOk : ApplyNames → BParams → (Data → IProp GF) → Prop) (q : Qp) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  let TM : TMFam GF := crRestartTMt lw (fun _ => Ir) (fun _ _ _ => iprop(True)) γ.cl tag
  let TMh : ApplyNames → TMFam GF := fun γA =>
    heldClaimRow (rtMeta γ.cl tag) lw Ir (fun _ _ => iprop(True)) γA
  iprop(∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
      (bw : bootstrappedWAL) (bc : bootstrappedCluster) (bv : bootstrappedRaft) (cv : Config)
      (lok : GoInterfaceOk) (γsm : MemStorNames) (pv : List Peer) (ps : List w64)
      (rms : List Loc) (cid : w64) (cil : Loc) (γA : ApplyNames) (d : mvcc.KBReal),
    "Hb" ∷ b ↦ bs ∗ "Hsto" ∷ bs.storage' ↦ sto ∗ "Hbk" ∷ sto.backend' ↦ bk ∗
    "Hbw" ∷ sto.wal' ↦ bw ∗ "Hbc" ∷ bs.cluster' ↦ bc ∗ "Hbv" ∷ bs.raft' ↦ bv ∗
    "#Hprt" ∷ transport.peerRtOk bs.prt' ∗
    "Hwal" ∷ (wal.restartOkL cfg id cid bw.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp)) ∗
    "#Hss" ∷ snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
    "%Hraft" ∷ ⌜rnRestartCfg bv cv lok pv ∧ bv.heartbeat' = cfg.TickMs' * W64 1000000 ∧
      bv.lg' = cfg.Logger' ∧ cv.ID' = id ∧ ps ≠ [] ∧ ps.Nodup ∧ W64 0 ∉ ps ∧
      cv.ID' ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot⌝ ∗
    "Hc" ∷ bv.config' ↦ cv ∗ "#Hlok" ∷ isLogger lok ∗
    "#Hreg" ∷ memStorReg bv.storage' γsm ∗
    "Hrauth" ∷ memStorRegAuth (GMap.insert bv.storage' γsm.tuple M) ∗ "%HMn" ∷ ⌜M !! bv.storage' = none⌝ ∗
    "#Hmlock" ∷ memStorLock bv.storage' γsm ∗
    "Hrest" ∷ (∃ cs : ConfStateM, ⌜v3ConfStateIs D cs⌝ ∗ memStorRestarted bv.storage' γsm σ cs) ∗
    "%Hγsz" ∷ ⌜γsm.sz = true⌝ ∗
    "Hpeers" ∷ bv.peers' ↦* pv ∗
    "#Hcl" ∷ rnClusterOk bc.cl' ∗ "#Hrc" ∷ membership.isRaftCluster bc.cl' ∗
    "#Hrcd" ∷ srvClusterDir bc.cl' dir ∗
    "#Hcid" ∷ membership.clusterCid bc.cl' cid ∗ "%Hid" ∷ ⌜bc.nodeID' = id⌝ ∗
    "#Hclg" ∷ (∃ lgc : Loc, membership.rcLgAddr bc.cl' ↦□ lgc ∗ zapLoggerOk lgc) ∗
    "Hvcn" ∷ (∃ v : Loc, membership.rcVersionChangedAddr bc.cl' ↦ v) ∗
    "#Hrms" ∷ bc.remotes' ↦*□ rms ∗ "#Hrmsi" ∷ ([∗list] m ∈ rms, memberRO dir m) ∗
    "%Hrms0" ∷ ⌜rms = []⌝ ∗
    "#Hmembers" ∷ ⌜membersDirOk (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A).mem
      (ps.take (min (uint.nat i) γ.boot.length)) dir⌝ ∗
    "%Hclnn" ∷ ⌜bc.cl' ≠ null⌝ ∗
    "HclBe" ∷ clusterBeOnU bc.cl' d.be (membership.memUrls (memBoot γ.boot)) ∗
    -- (2026-12-22) with the apply thread's half of the version field
    "Hmem" ∷ (membership.clusterMem bc.cl' (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A).mem ∗
      membership.clusterVerTie bc.cl' (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A).bk) ∗
    "%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (ciSaved gBoot γ.cl γA) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hseal" ∷ bootSeal gBoot γA.m0.1 ∗ "#Hseal0" ∷ monoNatLbOwn gBoot 0 ∗
    "#Hcons" ∷ inv applyN (consInv γA TRow.triv Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩ lgh) ∗
    "Hthr" ∷ (∃ k : w64, applyThreadOpt γA (some q) ⟨k, γA.m0.1, W64 0, false⟩ ∗
      ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗ ciLoadSup γ.cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci σ.hs.Term' ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = true⌝ ∗
    "#HmetaSnap" ∷ srvMetaSnap γ.cl γA TM ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧ mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧ d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧
      d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hpool" ∷ (bootPoolPreH d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB' => batchLockInv γA (TM γA.ph γB' d.P iprop(True) (fun _ => iprop(True))))
        (fun γB' => batchLockInv γA (TMh γA γA.ph γB' d.P iprop(True) (fun _ => iprop(True))))
        (bootLeft N) d.be D (some i0) (Pr γA) Hk ∗ ⌜HkOk γA d.P Hk⌝) ∗
    "HpreW" ∷ mvccPreOpenWand { d with cm := true }
      (batchLockInv γA (TM γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
      D (kvModel γr.kv A) (crevOf γr.kv A) u (Pr γA) ∗
    "Hsnapshot" ∷ (⌜∃ voter, γ.vs = [voter]⌝ -∗
      □ mvccRegd {d with cm := true} -∗
      SnapshotPipe.observedBackend {d with cm := true} restore.bootImage) ∗
    "HgateL" ∷ restartGateLive γr γA { d with cm := true } D A ρ lw γs ∗
    "%Hm0" ∷ ⌜metaIs D γA.m0 ∧ γA.m0.1 = i ∧ metaRaftTermOf D = γA.rk0⌝ ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ (∃ J : Fs.Ino, bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) ∗
    "#Hbfile" ∷ bFile d.γB (config.backendPathOf cfg.DataDir') ∗
    "%HrDirs" ∷ ⌜cfg.DataDir'.length < 2 ^ 60⌝ ∗
    "%Hγo" ∷ ⌜d.γB = γB⌝)

/-- Guarded selected-restart `bootstrap(cfg)` contract (consuming `crLink.B` + `lw (1/2) none` +
`γs : KVSNames` and returning `Hit : uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0`, `bootSeal gBoot i`,
`monoNatLbOwn gBoot 0`, `bootOkRKPreH`, and `(tickets γA).Qb`). -/
def bootContractRCQPreH (K : RestartSeam GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames)
    (k0 : Nat) (tickets : ApplyNames → GName → RestartSeam GF := fun _ _ => K) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (ρ : ReqNames) (γil : GName) (γs : KVSNames) (Ir : BNames → IProp GF),
      ⌜restartNames ρo ρ ∧ ρ.rd.raft = ⟨γ, [], W64 0⟩⌝ -∗
      ({{ R ∗ K.Pb ∗ threadTok ∗ zapLoggerOk cfg.Logger' ∗
          (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
          ⌜EtcdVerifyOff (GF := GF)⌝ ∗
          bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ srvTermPos γ.cl ∗
          □ kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv ∗
          (crLink ρ.rd ρ.lw k0 γil).B ∗ dghostVar ρ.lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
          □ (∀ γB : BNames, Ir γB) }}
        (App (Val (@! bootstrap)) (Val #cfg))
      {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
          R ∗ threadTok ∗ ((⌜err ≠ GoInterface.nil⌝ ∗ K.Eb) ∨ ⌜err = GoInterface.nil⌝ ∗
            ∃ (γB : BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
              (A : List EntryModel) (D : Data) (mb : Membership) (u : Bool)
              (Hk : Data → IProp GF) (γA : ApplyNames) (gBoot : GName) (tag : Option Nat) (ρw : GName),
              ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
                γ.cl.bootLen ≤ σ.commit ∧ uint.nat i = A.length ∧ imageRestAtG ρo.rd.kv γ.boot i A D ∧
                imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
                (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                  ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
                (claimNum (dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                  go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk D) ∧
                (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))⌝ ∗
              srvRLogLb ⟨γ, [], W64 0⟩ A ∗
              mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
              (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
              confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
              bootSeal gBoot i ∗ monoNatLbOwn gBoot 0 ∗
              bootOkRKPreH cfg γ ρ.rd id N dir σ Hs i A D u ∅ b i0 h γB gBoot tag ρw ρ.lw γs (crLink ρ.rd ρ.lw k0 γil) Ir
                (fun γA => srvPrI ρ.rd k0 γA.ph.ls) Hk
                (fun δ _ _ => δ = γA) (1 : Qp).half.half ∗
              (∃ γpre : GName, ⌜srvHkRowPropIG γA.ph.bP ρ.rd k0 γA.m0.1 γpre Hk⌝ ∗
                dghostVar γpre DFrac.discard true) ∗
              (tickets γA ρw).Qb γB i0 h σ Hs i A D) }}))

instance bootContractRCQPreH_persistent (K : RestartSeam GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames)
    (k0 : Nat) (tickets : ApplyNames → GName → RestartSeam GF) :
    Persistent (bootContractRCQPreH (GF := GF) K R cfg U γ id N dir ρo k0 tickets) := by
  unfold bootContractRCQPreH; infer_instance

/-- `bootContractRCQPreH` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text (p2-su-err),
without the configuration's URLs and initial cluster: a restart's `bootstrap` reads none of them (it finds a WAL), so a start
that passes a nil map and no token (`embed.StartEtcd`) has it too (p2-su-mlaw). -/
def bootContractRCQPreHErr (Er : GoInterface → IProp GF) (K : RestartSeam GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames)
    (k0 : Nat) (tickets : ApplyNames → GName → RestartSeam GF := fun _ _ => K) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (ρ : ReqNames) (γil : GName) (γs : KVSNames) (Ir : BNames → IProp GF),
      ⌜restartNames ρo ρ ∧ ρ.rd.raft = ⟨γ, [], W64 0⟩⌝ -∗
      ({{ R ∗ K.Pb ∗ threadTok ∗ zapLoggerOk cfg.Logger' ∗
          (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
          ⌜EtcdVerifyOff (GF := GF)⌝ ∗
          memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ srvTermPos γ.cl ∗
          □ kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv ∗
          (crLink ρ.rd ρ.lw k0 γil).B ∗ dghostVar ρ.lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
          □ (∀ γB : BNames, Ir γB) }}
        (App (Val (@! bootstrap)) (Val #cfg))
      {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
          R ∗ threadTok ∗ ((Er err ∗ K.Eb) ∨ ⌜err = GoInterface.nil⌝ ∗
            ∃ (γB : BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
              (A : List EntryModel) (D : Data) (mb : Membership) (u : Bool)
              (Hk : Data → IProp GF) (γA : ApplyNames) (gBoot : GName) (tag : Option Nat) (ρw : GName),
              ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
                γ.cl.bootLen ≤ σ.commit ∧ uint.nat i = A.length ∧ imageRestAtG ρo.rd.kv γ.boot i A D ∧
                imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
                (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                  ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
                (claimNum (dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                  go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk D) ∧
                (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))⌝ ∗
              srvRLogLb ⟨γ, [], W64 0⟩ A ∗
              mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
              (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
              confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
              bootSeal gBoot i ∗ monoNatLbOwn gBoot 0 ∗
              bootOkRKPreH cfg γ ρ.rd id N dir σ Hs i A D u ∅ b i0 h γB gBoot tag ρw ρ.lw γs (crLink ρ.rd ρ.lw k0 γil) Ir
                (fun γA => srvPrI ρ.rd k0 γA.ph.ls) Hk
                (fun δ _ _ => δ = γA) (1 : Qp).half.half ∗
              (∃ γpre : GName, ⌜srvHkRowPropIG γA.ph.bP ρ.rd k0 γA.m0.1 γpre Hk⌝ ∗
                dghostVar γpre DFrac.discard true) ∗
              (tickets γA ρw).Qb γB i0 h σ Hs i A D) }}))

instance bootContractRCQPreHErr_persistent (Er : GoInterface → IProp GF) (K : RestartSeam GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames)
    (k0 : Nat) (tickets : ApplyNames → GName → RestartSeam GF) :
    Persistent (bootContractRCQPreHErr Er (GF := GF) K R cfg γ id N dir ρo k0 tickets) := by
  unfold bootContractRCQPreHErr; infer_instance

/-- `bootContractRCQPreH` from it, at `errNe`: the URLs are dropped. -/
theorem bootContractRCQPreH_of_err (K : RestartSeam GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames)
    (k0 : Nat) (tickets : ApplyNames → GName → RestartSeam GF) :
    bootContractRCQPreHErr (GF := GF) errNe K R cfg γ id N dir ρo k0 tickets ⊢
      bootContractRCQPreH K R cfg U γ id N dir ρo k0 tickets := by
  unfold bootContractRCQPreHErr bootContractRCQPreH
  iintro #H !> %ρ %γil %γs %Ir %h
  iintro !> %Φ ⟨HR, HP, Ht, Hl, Hg, Hv, -, Hrest⟩ HΦ
  iapply H $$ %ρ %γil %γs %Ir %h [HR HP Ht Hl Hg Hv Hrest] HΦ
  iframe HR HP Ht Hl Hg Hv Hrest

/-- And back, where the URLs are at hand. -/
theorem bootContractRCQPreHErr_of (K : RestartSeam GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames)
    (k0 : Nat) (tickets : ApplyNames → GName → RestartSeam GF) :
    bootCfgRO cfg U ∗ bootContractRCQPreH K R cfg U γ id N dir ρo k0 tickets ⊢
      bootContractRCQPreHErr (GF := GF) errNe K R cfg γ id N dir ρo k0 tickets := by
  unfold bootContractRCQPreHErr bootContractRCQPreH
  iintro ⟨#Hro, #H⟩ !> %ρ %γil %γs %Ir %h
  iintro !> %Φ ⟨HR, HP, Ht, Hl, Hg, Hv, Hrest⟩ HΦ
  iapply H $$ %ρ %γil %γs %Ir %h [HR HP Ht Hl Hg Hv Hrest] HΦ
  iframe HR HP Ht Hl Hg Hv Hro Hrest

/-! ### 3. Bridge lemmas for Part 2 (`boot_storageRMP_of_poolPreH`, `restartBootSeed_of_hit`, `ckHalf_of_quarter_and_lpQ`) -/

/-- I-B, I-L, I-S. Allocates `srvWTPool` and opens `mvccStorageForPre` from `bootPoolPreH` +
`mvccPreOpenWand` (the post-`confState` counterpart of `boot_storageRMP_preH`, keeping distinct
`Pk` / `Pkh` on `isBackendS ... Pk Pkh` and `isStopChansM ... Pk`). -/
theorem boot_storageRMP_of_poolPreH
    (N : Nat) (hrb : receiptBound GF ≤ N + 1)
    (bk : mvcc.KBReal) (hmeta : bk.P.has mvcc.metaBI) (Pk Pkh : BNames → IProp GF) (D : Data)
    (E₁ : apply.AEnv GF) (γbe : GName)
    (L : mvcc.Log) (c : Int) (u : Bool) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) :
    mvcc.api.mvccImage D L c u ∗
      bootPoolPreH bk.γB bk.P (fun _ => mvcc.api.mvccW bk.gx) Pk Pkh (bootLeft N) bk.be D t Pr Hk ∗
      mvccPreOpenWand bk (Pk bk.γB) D L c u Pr ∗
      mvcc.api.mvccWReg bk.gx ∗
      □ (∀ (γ' : BNames) (b' : Loc), mvcc.keySized γ' bk.P b') ∗
      dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey bk) ⊢ |={⊤}=>
    ∃ γp : WTNames,
      □ (∀ E : apply.AEnv GF, ⌜E.γbe = γbe⌝ -∗ srvWTPool E γp) ∗ srvWTAt γp.cnt (W64 0) ∗
      srvWTReg γp ∗ srvWTStockInv γp.cnt bk ∗
      (mvcc.rbUpdAllFor bk.γB Pr ={⊤}=∗
        mvcc.prStamp bk.gx Pr ∗ mvcc.api.mvccStorageForPre bk (Pk bk.γB) L c u D ∗ apply.bkRT bk ∗ apply.bkRT bk) ∗
      isBackendS bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pkh bk.γB) iprop(True) bk.be Pr Hk ∗
      isStopChansM bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) bk.be t Pr ∗
      plHook bk.γB func.nil ∗ rbOwn bk.γB (rbData bk.P D) ∗
      bkRPool bk.γB bk.P bk.be ∗ bOpen bk.γB rdOpen ∗
      (rdAuth bk.γB bk.P bk.be ∗ rbClaimToks bk.γB bk.P (fun n => ¬ membership.memberBkts n) ∗
        rbNoClaim bk.γB bk.P membership.memberBkts) ∗
      bOpen bk.γB (1 : Qp).half ∗ ownToks bk.γB.wb 5 ∗
      okCl bk.γB bk.P D := by
  iintro ⟨Him, Hpool, HopenW, Hreg, #Hsz, Hq⟩
  iunfold bootPoolPreH at Hpool
  icases Hpool with ⟨#HnBS, #HnSC, HK, HnH, HnRB, #HnPool, HrtM, HnRA, HnRT, HnDl, HnSr, HnTok, #HnNC, HnOk⟩
  ihave #HnB := isBackendS_isBackend bk.γB bk.P (mvcc.api.mvccW bk.gx) (Pk bk.γB) (Pkh bk.γB) iprop(True) bk.be Pr $$ HnBS
  iunfold bootLeft at HK
  icases HK with ⟨HnWb, Ho⟩
  icases (bOpen_one_pool bk.γB).1 $$ Ho with ⟨Ho, Hop, Hos⟩
  have hS := backend.rdStockN_val
  rw [show backend.rdStockN = ((backend.rdStockN - 2) + 1) + 1 by omega]
  icases (bigSepL_replicate_add _ ((backend.rdStockN - 2) + 1) 1).1 $$ Hos with ⟨Hos, HoA⟩
  icases (bigSepL_replicate_add _ (backend.rdStockN - 2) 1).1 $$ Hos with ⟨Hos, HoM⟩
  rw [List.replicate_one]
  icases BigSepL.bigSepL_cons.1 $$ HoA with ⟨HoA, -⟩
  icases BigSepL.bigSepL_cons.1 $$ HoM with ⟨HoM, -⟩
  rw [show N + 7 = N + (2 + 5) by omega]
  icases (ownToks_add (2 + 5) N bk.γB.wb).1 $$ HnWb with ⟨HwN, Hw7⟩
  icases (ownToks_add 5 2 bk.γB.wb).1 $$ Hw7 with ⟨Hw2, Hw5⟩
  icases (ownToks_add 1 1 bk.γB.wb).1 $$ Hw2 with ⟨Hwa, Hwb⟩
  let E₂ : apply.AEnv GF := { E₁ with γbe := γbe, BkTie := srvBkTie bk }
  imod srvWTPool_alloc E₂ N ⊤ hrb $$ [Hq HwN HrtM HoM] with
    ⟨%γp, #HpoolW, #Hat0, ⟨%d0, %Hd0, #Hstock⟩, Hrg⟩
  · iunfold srvWTStock
    iexists bk
    iframe Hq HwN
    isplitr; · ipureintro; rfl
    isplitl [HrtM HoM]
    · iunfold apply.bkRT; iframe HrtM HoM
    iunfold srvWTBk
    isplitr
    · iexists _, _, _; iexact HnB
    ipureintro; exact hmeta
  have hd0 : d0 = bk := srvBkTie_inj d0 bk Hd0.symm
  subst hd0
  ihave #Hsup := wbSupply_of_stock E₂ γp d0 $$ [$HpoolW $Hstock]
  ihave ⟨HbkP, HoX, HoB⟩ := bkRPool_intro d0.γB d0.P d0.be $$ [$HnPool $Hop]
  imodintro
  iexists γp
  iframe Hat0 Hrg Hstock HnBS HnSC HnH HnRB HbkP HoB HnRA HnTok HnNC Ho Hw5 HnOk
  isplitr
  · iintro !> %E %hE
    rw [srvWTPool_congr E E₂ γp hE]
    iexact HpoolW
  -- NewLessor first needs the entire lease bucket. Suspend the remaining
  -- storage construction until it has returned the bucket for protection.
  iintro #HU
  iunfold mvccPreOpenWand at HopenW
  imod HopenW $$ [Hsz Him HnB HnPool HnRT HnDl HnSr Hreg HU Hwa Hwb Hsup Hos]
    with ⟨#HprReg, Hsto, HrtA, HrtX⟩
  · rw [mvcc.api.etcdStorage_rest]
    iframe Hsz Him HnB HnPool HnRT HnDl HnSr Hreg HU Hsup Hos
    unfold wbTok
    iframe Hwa Hwb
  imodintro
  iunfold apply.bkRT; iframe HprReg Hsto HrtA HoA HrtX HoX

/-- I-L, I-B. Discharge `restartBootSeed gBoot γA γrn` directly from `Hit : uint.nat γA.m0.1 = 0 ∨ γrn.t0 ≠ W64 0`
(from WAL catch-up), `monoNatLbOwn gBoot 0`, `bootSeal gBoot γA.m0.1`, `uint.nat γA.m0.1 = γrn.a0.length`,
and `committedAtTerm γrn.node.cl srvClusterN γrn.t0 c ∗ ⌜(γrn.a0.length : Int) ≤ uint.Z c⌝`, without
modifying `restartFactsLaw` or the raft seam (#92 7715330802). -/
theorem restartBootSeed_of_hit (gBoot : GName) (γA : ApplyNames) (γrn : RNNames GF)
    (hlen : uint.nat γA.m0.1 = γrn.a0.length)
    (hit : uint.nat γA.m0.1 = 0 ∨ γrn.t0 ≠ W64 0) :
    monoNatLbOwn gBoot 0 ∗ bootSeal gBoot γA.m0.1 ∗
      (∃ c : w64, committedAtTerm γrn.node.cl srvClusterN γrn.t0 c ∗ ⌜(γrn.a0.length : Int) ≤ uint.Z c⌝) ⊢
      restartBootSeed gBoot γA γrn := by
  iintro ⟨#Hlb0, #Hseal, %c, #Hcat, %hle⟩
  iunfold restartBootSeed
  iframe Hlb0 Hseal
  isplitr
  · ipureintro; omega
  rcases hit with hz | htnz
  · ileft; ipureintro; omega
  · iright; iexists c; iframe Hcat
    ipureintro
    refine ⟨hle, fun _ => ?_⟩
    have h0 : uint.Z γrn.t0 ≠ 0 := fun h => htnz (by revert h; word)
    have hnn : 0 ≤ uint.Z γrn.t0 := by word
    omega

/-- I-L, I-S. Recombine the caller's remaining `ck (1/4)` from `restartGateLive` with `crPublish`'s
returned `lpQ` (`1/8`) into `apply.claimFrac38` (`3/8`, the apply thread's `claimHalf`). -/
theorem ckHalf_of_quarter_and_lpQ (γ : GName) (v : w64) :
    dghostVar (GF := GF) γ (DFrac.own (1 : Qp).half.half) v ∗
      dghostVar γ (DFrac.own lpQ) v ⊢
      dghostVar γ (DFrac.own apply.claimFrac38) v := by
  iintro ⟨Hq, H8⟩
  icombine Hq H8 as H38
  have hsum : (1 : Qp).half.half + lpQ = apply.claimFrac38 := by
    apply Subtype.ext
    show (1 : Rat) / 2 / 2 + ((1 : Rat) / 2 / 2 / 2) = 3 / 8
    grind
  rw [hsum]
  iexact H38

/-! ### 4. Assembly lemma `bootRestartG.okRKPreH` (twin of `bootRestartG.okRKQS`) -/

/-- I-B, I-L, I-S, I-W. Assemble `bootOkRKPreH` at the end of guarded `bootstrap(cfg)`. -/
theorem bootRestartG.okRKPreH [HasExt reflectExt] [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (γr : ReadNames)
    (id : w64) (N : Nat) (dir : w64 → List GoString)
    (σ : StorContents) (Hs : WalHist) (i : w64) (A : List EntryModel) (D : Data) (u : Bool)
    (M : GMap Loc MemStorNamesRec) (b : Loc) (bs : bootstrappedServer)
    (sto : bootstrappedStorage) (bk : bootstrappedBackend) (bw : bootstrappedWAL)
    (bc : bootstrappedCluster) (bv : bootstrappedRaft) (gBoot : GName) (tag : Option Nat)
    (ρ lw : GName) (γsNew : KVSNames) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cid : w64)
    (cs : ConfStateM) (ps : List w64) (h : WalH GF) (i0 : Fs.Ino)
    (hM : M !! bv.storage' = none)
    (hps : ps ≠ [] ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ id ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot)
    (hsort : membership.idsSorted (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A).mem
      (ps.take (min (uint.nat i) γ.boot.length)))
    (hdir : ∀ f ∈ ps.take (min (uint.nat i) γ.boot.length),
      ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A).mem.lookup f).map apply.MemberM.peerURLs = some (dir f))
    {U : w64 → Option (List GoString)} (hU : ∀ k us, U k = some us → us = dir k)
    (hUb : U = membership.memUrls (memBoot γ.boot))
    (hid : bc.nodeID' = id) (hrm : bc.remotes' = slice.nil) (hcs : v3ConfStateIs D cs)
    (hD : bootBackendDataR γA D) (hi : γA.m0.1 = i) (Lk : TLink GF)
    (Ir : BNames → IProp GF)
    (Pr : ApplyNames → GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF)
    (HkOk : ApplyNames → BParams → (Data → IProp GF) → Prop)
    (hHkOk : HkOk γA d.P Hk)
    (q : Qp) :
    let TM : TMFam GF := crRestartTMt lw (fun _ => Ir) (fun _ _ _ => iprop(True)) γ.cl tag
    let TMh : ApplyNames → TMFam GF := fun γA =>
      heldClaimRow (rtMeta γ.cl tag) lw Ir (fun _ _ => iprop(True)) γA
    letI : MemStorReg GF := ⟨γ.reg⟩
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.restartOkL cfg id cid bw.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuiltR cfg id σ cs bv ∗ memStorRegAuth M ∗
      bootClusterDoneR bc.cl' d.be cid (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A).mem U
        (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A).bk ∗
      bootBackendRowsRAtXQS cfg bk gBoot TM γA q cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk true ∗
      monoNatLbOwn gBoot 0 ∗
      bootPoolPreH d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB' => batchLockInv γA (TM γA.ph γB' d.P iprop(True) (fun _ => iprop(True))))
        (fun γB' => batchLockInv γA (TMh γA γA.ph γB' d.P iprop(True) (fun _ => iprop(True))))
        (bootLeft N) d.be D (some i0) (Pr γA) Hk ∗
      mvccPreOpenWand { d with cm := true }
        (batchLockInv γA (TM γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
        D (kvModel γr.kv A) (crevOf γr.kv A) u (Pr γA) ∗
      (⌜∃ voter, γ.vs = [voter]⌝ -∗
        □ mvccRegd {d with cm := true} -∗
        SnapshotPipe.observedBackend {d with cm := true} restore.bootImage) ∗
      restartGateLive γr γA { d with cm := true } D A ρ lw γsNew ∗
      ⌜cfg.DataDir'.length < 2 ^ 60⌝ ⊢
    |={⊤}=> bootSeal gBoot i ∗ monoNatLbOwn gBoot 0 ∗
      bootOkRKPreH cfg γ γr id N dir σ Hs i A D u M b i0 h d.γB gBoot tag ρ lw γsNew Lk Ir Pr Hk HkOk q := by
  intro TM TMh
  letI : MemStorReg GF := ⟨γ.reg⟩
  subst hUb
  obtain ⟨hne, hnd, hnz, hin, hvs, hlog⟩ := hps
  obtain ⟨hm0, hrk0⟩ := hD
  iintro ⟨Hb, Hsto, Hbk, Hbw, Hbc, Hbv, #Hprt, Hwal, Harea, #Hss, Hr, Hrauth, Hcl, Hbe, #Hseal0,
    Hpool, HpreW, Hsnapshot, HgateL, %Hdirs⟩
  iunfold bootClusterDoneR at Hcl
  iNamed Hcl
  icases Hmem with ⟨Hmem, Hvt⟩
  ihave ⟨Hmem, #Hmembers⟩ := hRows bc.cl' cid _ _ dir hsort (restModelAt_memIdsOk _ _ _ _) hdir $$ [Hmem]
  · iframe Hmem; iframe #
  icombine Hmem Hvt as Hmem
  ihave #Hrcd : srvClusterDir (GF := GF) bc.cl' dir $$ []
  · iunfold srvClusterDir; iexists _; iframe Hrcu; ipureintro; exact hU
  iunfold bootRaftBuiltR at Hr
  iNamed Hr
  iunfold bootBackendRowsRAtXQS at Hbe
  iNamed Hbe
  imod (memStorReg_register M bv.storage' γs hM) $$ Hrauth with ⟨Hrauth, #Hreg⟩
  ihave #Hrms : bc.remotes' ↦*□ ([] : List Loc) $$ []
  · rw [hrm]; iapply ownSlice_nil
  imodintro
  isplitr
  · rw [← hi]; iexact Hseal
  iframe Hseal0
  iunfold bootOkRKPreH
  iexists bs, sto, bk, bw, bc, bv, cv, lok, γs, [], ps, [], cid, cil, γA, d
  iunfold bootPathRow at Hpath
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hss Hc Hlok Hreg Hrauth Hmlock Hpeers Hcl Hrc Hcid Hclg Hvcn
    Hrms Hmembers HclBe Hmem HisCI HbtEnd Hseal Hseal0 Hcons Hbh Hthr Happ Hown Hrt HmetaB HhkAt
    HpreW Hsnapshot HgateL Hlate Hpath Hbfile Hrcd
  obtain ⟨hcfg, hhb, hlg, hcid⟩ := Hraft
  isplitr; · iexact Hprt
  isplitl [Hwal Harea]
  · isplitl [Hwal]; · iexact Hwal
    iexact Harea
  isplitr; · ipureintro; exact ⟨hcfg, hhb, hlg, hcid, hne, hnd, hnz, by rw [hcid]; exact hin, hvs, hlog⟩
  isplitr; · ipureintro; exact hM
  isplitl [Hrest]; · iexists cs; iframe Hrest; ipureintro; exact hcs
  isplitr; · ipureintro; exact Hγsz
  isplitr; · ipureintro; exact hid
  isplitr; · iapply BigSepL.bigSepL_nil.2; itrivial
  isplitr; · ipureintro; rfl
  isplitr; · ipureintro; exact Hclnn
  isplitr; · ipureintro; exact Hci
  isplitr; · ipureintro; exact HγB
  isplitr
  · iunfold srvMetaSnap; iexact HmetaSnap
  isplitr; · ipureintro; exact Hbe
  isplitl [Hpool]
  · isplitl [Hpool]; · iexact Hpool
    ipureintro; exact hHkOk
  isplitr; · ipureintro; exact ⟨hm0, hi, hrk0⟩
  isplitr; · ipureintro; exact Hdirs
  ipureintro; rfl

end defs

end Perennial.EtcdGrove.etcd_dist.Skel
