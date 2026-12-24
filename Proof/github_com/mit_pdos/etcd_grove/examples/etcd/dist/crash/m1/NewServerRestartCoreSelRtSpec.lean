/- Lean-first (no Rocq counterpart).

**Saved-CI selected-owner `NewServer(cfg)` core specification (`NewServer.specRCoreSelRt`)**:
minimal defs-tier counterpart of `NewServerRestartCoreSpec.lean` for `NewServerRestartCoreSelRt.lean`,
avoiding any `NewServerImageLaw4Sel` / `FacadeImage` imports in the proof file.

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvPrI

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex

section coreSpecRt
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The lent mode carries the held-lock family through the stop channels. -/
def srvSnapResLRt (lent : Option (SrvLent GF)) (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster)
    (ai : w64)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  match lent with
  | none => srvSnapRes s E γA cl
  | some L => iprop(∃ (i J : Fs.Ino) (d : mvcc.KBReal) (al : Loc) (dd : GoString),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvStopChansM (some i) cl γA d TMs TMh ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
      srvAlarmStoreAddr s ↦□ al ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗ L.pathAt s E.γbe E.γlv d.γB dd J ∗
      L.offAt E.γbe ∗ backend.bFile d.γB (config.backendPathOf dd) ∗ L.Tk d.γB i J ai)

/-- **Saved-CI twin of `srvSnapOwnL`** threading `TMs` into `srvSnapResLRt`. -/
def srvSnapOwnLRt (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames)
    (ai : w64)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  match lent with
  | none => iprop(∃ (γm : GName) (c : Nat), srvSnapRO s ci E γr γm ∗ ⌜c ≤ uint.nat ai + 1⌝ ∗
      monoNatAuthOwn γm 1 c ∗ srvSnapResLRt none s E γA γr.raft.raft.cl ai TMs TMh)
  | some L => iprop(srvSnapROL L.Rm s ci E γr ∗ ⌜γr.kv.lm = .revocable → L.rowOk E.lpRow γr⌝ ∗
      srvSnapResLRt (some L) s E γA γr.raft.raft.cl ai TMs TMh)

/-- **Saved-CI twin of `srvBuiltRestartRL`** threading `TMs` into `srvSnapOwnLRt`. -/
def srvBuiltRestartRLRt (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (γn : RNNames GF) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName)
    (qo : Option Qp := none)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  iprop(∃ P : List EntryModel, ⌜P <+: γn.a0 ∧ lastTermIs P at₀⌝ ∗
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
      rnSnapOnceR γn.node.reg γn.node.cl γn.key ms γn.γs (W64 P.length) at₀ γr.raft γn.k0 γn.a0 γr.cursor γn.nl γn.snap0) ∗
    rnLoopTok γn P ∗ rnApplyTok γn P ∗
    applyBuiltR C s γ ci b E γr k0 ai₀ c₀ x₀ γn.a0 (W64 P.length) γn.t0 lw qo Chan be ∗
    srvSnapOwnLRt lent s ci E γr γ (ai₀ + W64 γn.a0.length) TMs TMh)

/-- **Saved-CI twin of `srvBuiltRCL`** threading `TMs` to `srvBuiltRestartRLRt` (`HBr`) as well as
`srvFieldsBuilt` (`#Hfb`). Definitionally identical to `srvBuiltRCL` at default `TMs := @metaTMR _ _ _ _ _ γr.raft.raft.cl`. -/
def srvBuiltRCLRt (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (MS : IProp GF := srvMetaSnap γr.raft.raft.cl γ)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl TRow.triv Lk CIP ∗
    "#Hlp" ∷ srvLatePub ρ.lw γr E ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuilt s γ ci γr.raft.raft.cl TM E γr.kv γr.raft.raft ρ.lw v PrW TMs HkS
      (SrvLent.tmhOpt lent TMs TMh)) ∗
    "#Hreqb" ∷ (∃ v : ReqFields, srvReqBuiltM s E ρ v) ∗
    "#Hrdb" ∷ (∃ v : ReadFields, srvReadBuilt s E v) ∗
    "#Hrunb" ∷ (∃ v : RunFields, srvRunBuilt s v) ∗
    "Hcrun" ∷ (∃ c : GoInterface, srvCompactorAddr s ↦□ c ∗ compactorRun s E c) ∗
    "#Hsab" ∷ srvApplyAllBuilt s γr ∗
    "#Hai" ∷ srvAppliedInvM s E γr ∗
    "#Hkvi" ∷ srvKVInvsC C s E γr ∗
    "#Hti" ∷ inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    "#Hci'" ∷ srvCommittedInv s γr ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    "%HEr" ∷ ⌜Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0)⌝ ∗
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    "Hwth" ∷ srvWalAt lent γn s (1 : Qp).half γr ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    "%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    "%Hmidc" ∷ ⌜γn.id ∈ γr.raft.raft.cfg⌝ ∗
    "#HmetaSnap" ∷ MS ∗
    "HBr" ∷ srvBuiltRestartRLRt lent C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ ρ.lw qo TMs Chan be TMh ∗
    "Hsend" ∷ Er.S ∗
    "Hrdone" ∷ rnWorkerStartTok Er γn (srvRAddr s) ∗
    "#HNR" ∷ □ (|==> idCred ρ.ids 1) ∗
    "#Hcv" ∷ clusterVersionOk s ∗
    "#Hcci" ∷ context.isClosedchanInit ∗
    "#Hwci" ∷ waitClosecInit ∗
    "%Hbound" ∷ ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    "#Hrvkb" ∷ srvRevokeBuilt s E ∗
    "Hw" ∷ (∃ w : GoInterface, srvWAddr s ↦ w) ∗
    "Haw" ∷ (∃ aw : GoInterface, srvApplyWaitAddr s ↦ aw) ∗
    "Htpp" ∷ srvTpPend s E.authMode ∗
    "Hdone" ∷ (∃ c : Loc, srvDoneAddr s ↦ c) ∗
    "Hstop" ∷ (∃ c : Loc, srvStopAddr s ↦ c) ∗
    "Hstopping" ∷ (∃ c : Loc, srvStoppingAddr s ↦ c) ∗
    "Hctx" ∷ (∃ c : GoInterface, srvCtxAddr s ↦ c) ∗
    "Hcancel" ∷ (∃ c : GoFunc, srvCancelAddr s ↦ c) ∗
    "Hread" ∷ (∃ r : Loc, srvReadAddr s ↦ r) ∗
    "Hlc" ∷ ((∃ n : Loc, srvLeaderChangedAddr s ↦ n) ∗ srvLeaseStartOwn s) ∗
    "Hsc" ∷ (∃ n : w64, srvSnapCountAddr s ↦ n) ∗
    "Hscu" ∷ (∃ n : w64, srvSnapCatchUpAddr s ↦ n ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z n⌝) ∗
    "Hwg" ∷ srvWgAddr s ↦ (zero_val sync.WaitGroup) ∗
    "HwgMu" ∷ srvWgMuAddr s ↦ (zero_val sync.RWMutex) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hnot" ∷ (∃ x : Loc × NeedNames, ghostVar γr.notifier 1 x) ∗
    "Hlr" ∷ srvLgReader s ∗
    "Hlrl" ∷ srvLgReader s ∗
    "Hfcr" ∷ (∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n) ∗
    "HWB" ∷ srvWTBudget E ∗
    "Hwtok" ∷ idWaitTok ρ.ids)

theorem srvBuiltRCLRt_default (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF) (Lk : TLink GF) (PrW : GMap GoString backend.BktData → IProp GF) (qo : Option Qp)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF) (MS : IProp GF)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (TMh : ApplyNames → TMFam GF := fun _ => @metaTMR _ _ _ _ _ γr.raft.raft.cl) :
    srvBuiltRCLRt lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo
        (@metaTMR _ _ _ _ _ γr.raft.raft.cl) HkS CIP MS Chan be TMh =
      srvBuiltRCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo
        (@metaTMR _ _ _ _ _ γr.raft.raft.cl) HkS CIP MS Chan be TMh := by
  cases lent <;> rfl

/-- **Saved-CI selected-owner `NewServer(cfg)` at a crash-aware restart** (I-B, I-L, I-S, I-W, I-F, I-CU):
exact saved-CI twin of `NewServer.specRCoreSel` consuming `bootContractRCQ` at
`(CIPs := ciSaved, TMs := rtMeta, Sel := fun i _ k => ∃ g tag, bootSeal g i ∗ k g tag,
Pr := srvPrI, LkP := ∃ lw γl, Lk = writerLink (srvLink γ lw) ..., HkOk := srvHkRowPropI, qo := some (1/4))`,
and returning `gBoot`, `tag`, `bootSeal gBoot γA.m0.1`, `dghostVar γil DFrac.discard true`, `γA.rd = true`, and
`srvBuiltRCL` at `(Lk := writerLink ..., PrW := srvPrI ..., qo := some (1/4), TMs := rtMeta γ.cl tag,
HkS := savedHookQ (1/4), CIP := ciSavedAt gBoot γ.cl, MS := srvMetaSnap γ.cl γA (rtMeta γ.cl tag))`. -/
abbrev NewServer.specRCoreSelRt : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    (γl : GName) (γa : auth.AuthNames)
    (R : IProp GF) (K : RestartSeam GF) (tickets : ApplyNames → RestartSeam GF),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false → ρ.rd.kv.au = false →
  ρ.rd.kv.lg = false →
  ρ.rd.kv.lm ≠ .revocable →
  ρ.rd.kv.log0 = [[], []] →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
  E₀.Nx = srvApi.kvNx ρ.rd →
  threadBound GF ≤ backend.rdPoolN →
  receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  γ.boot.length ≤ 2 ^ 60 →
  ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
  (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
  netDirOk dir →
  peerURLsDir dir id U.peer →
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  (∀ γA, RestartSeam.bind.law (K.withTickets (tickets γA)) cfg.DataDir') →
  RestartSeam.cb.law K →
  RestartSeam.hn.law K →
  NodeStartSpecRK (GF := GF) (hG := hG) γ id K.Sd K.Pr K.Qo →
  letI : MemStorReg GF := ⟨γ.reg⟩
  let γro : ReadNames := { ρo.rd with raft := ⟨γ, [], W64 0⟩ }
  {{ "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      "#Hboot" ∷ bootContractRCQ K R cfg U γ id N dir ρo (!ρ.rd.kv.au)
        (fun γA => etcd_dist.Skel.srvPrI γro γ.boot.length γA.ph.ls)
        (fun Lk => iprop(⌜∃ lw γl, Lk = etcd_dist.Skel.writerLink (srvLink γ lw) γro γ.boot.length γl⌝))
        (fun γA P Hk =>
          (⊢ iprop(□ (∀ (S : backend.Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
            □ etcd_dist.Skel.ilCertI γro γ.boot.length (uint.nat γA.m0.1) (backend.rbData P S) mm.1 -∗ □ Hk S))) ∧
          (⊢ iprop(□ (∀ (st1 st' : backend.BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S))))
        (some (1 : Qp).half.half) tickets
        (CIPs := fun g γA => ciSaved g γ.cl γA)
        (TMs := etcd_dist.Skel.rtMeta γ.cl)
        (Sel := fun i _ k => iprop(∃ g tag, bootSeal g i ∗ k g tag)) ∗
      "HR" ∷ R ∗ "HPb" ∷ K.Pb ∗
      "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      "Hfacts" ∷ (∀ γA : ApplyNames, restartFactsLaw (K.withTickets (tickets γA)) cfg γ id) ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
      "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
      "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
      "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
      "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      "Hids" ∷ idShare ρ.ids ∗
      "Hwtok" ∷ idWaitTok ρ.ids ∗
      "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
      "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
      "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
      "Hlw" ∷ srvLateFresh ρ ∗
      "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
      "#Hcodec" ∷ encoding.json.codecDirect ∗
      "#Hnet" ∷ netHttpOk γn id ∗
      "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (gBoot : GName) (tag : Option Nat) (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
          (E : apply.AEnv GF) (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH GF) (k0 : Nat)
          (γil : GName),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            mvcc.api.mvccLeases E.γ = γl ∧
            γrn.wal.h = h ∧ γrn.id = id ∧
            k0 = min (uint.nat γA.m0.1) γ.boot.length ∧
            γA.rd = true ∧ uint.nat γA.m0.1 = A'.length ∧
            γrn.a0 = A'⌝ ∗
          dghostVar γil DFrac.discard true ∗
          bootSeal gBoot γA.m0.1 ∗
          (∃ c : w64, committedAtTerm γrn.node.cl srvClusterN γrn.t0 c ∗ ⌜(γrn.a0.length : Int) ≤ uint.Z c⌝) ∗
          K.Qo γrn ∗ K.Qs i0 h ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          srvBuiltRCLRt (some ((K.withTickets (tickets γA)).modeAt srv γrn.commit0)) (.on γa) srv γA ci TM E ρ ρ.rd k0
            (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk) true)
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N (rnWalTokLK γrn (srvRAddr srv))
            (etcd_dist.Skel.writerLink (srvLink γ ρ.lw) ρ.rd γ.boot.length γil)
            (etcd_dist.Skel.srvPrI ρ.rd γ.boot.length γA.ph.ls)
            (some (1 : Qp).half.half)
            (TMs := etcd_dist.Skel.rtMeta γ.cl tag)
            (HkS := savedHookQ (1 : Qp).half.half)
            (CIP := ciSavedAt gBoot γ.cl)
            (MS := srvMetaSnap γ.cl γA (etcd_dist.Skel.rtMeta γ.cl tag)) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
          srvCorruptRaw srv E dir ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          srvServeSlots γn τ ∗
          (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
            ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
              ls.length = recs.length⌝ ∗
            lease.srvInvAt srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ srvAuthStoreOn srv E.authMode E.RD ∗
          srvStop.keepL srv cfg E γrn γk K.RD) }}

end coreSpecRt

end EtcdGrove
end Perennial
