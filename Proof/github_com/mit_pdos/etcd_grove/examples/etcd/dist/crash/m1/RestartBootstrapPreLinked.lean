/- Carry the selected writer from the guarded backend open through the restart
   branch of bootstrap. The gate releases before WAL recovery and the caller
   receives the same writer in both the ticket and the live gate. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartWalPreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBootWiredDefsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCallerLinked
@[expose] public section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
-- (perf, 2026-12-16) the unused-variables linter walked this file's long proofs for seconds on the build's critical path
set_option linter.unusedVariables false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
section walkPreH
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [inj : go.BasicIntoValInj]

structure RestartHypsPreH
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF) : Prop where
  wExist : walR.Exist.spec R cfg
  wUnsaved : walR.Unsaved.spec R cfg
  wDirW : walR.dirW.spec R cfg
  wOpen : walR.open.spec R W cfg
  wToC : walR.toC.law R W WOc γ.cl cfg id
  wRows : walR.rows.law W WOc CU cfg id γ.cl
  dDirs : ∃ (M S : GName → GName → IProp GF),
    dataR.touchDir.spec R cfg M ∧ dataR.bootstrapSnapshot.spec cfg M S ∧
      dataR.bootstrapBackend.specRtWired R W cfg γ γ.boot.length S true (1 : Qp).half.half QdAt
  dProbe : ∀ ρw γA, dataR.memberWritable.spec { DM with Qd := QdAt ρw γA } cfg
  dSnapDir : ∀ (ρw : GName) (γA : ApplyNames) (γd γf : GName) (γB : backend.BNames) (i : Fs.Ino) (D : backend.Data),
    QdAt ρw γA γd γf γB i D ⊢ QdAt ρw γA γd γf γB i D ∗
      ∃ γs : GName, ⌜γ.snapLoc id = some γs⌝ ∗
        snapDirInvH (config.snapDirOf cfg.DataDir') γs (srvImageM γ) (DM.Rm γd γf)

/-- `RestartHypsPreH` with predicates of the errors: `E` of those the walk wraps, `Er` of those it returns (p2-su-err). -/
structure RestartHypsPreHErr (E Er : GoInterface → IProp GF)
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF) : Prop where
  wExist : walR.Exist.spec R cfg
  wUnsaved : walR.Unsaved.spec R cfg
  wDirW : walR.dirW.spec R cfg
  wOpen : walR.open.spec R W cfg
  wToC : walR.toC.law R W WOc γ.cl cfg id
  wRows : walR.rows.law W WOc CU cfg id γ.cl
  dDirs : ∃ (M S : GName → GName → IProp GF),
    dataR.touchDir.specErr E R cfg M ∧ dataR.bootstrapSnapshot.spec cfg M S ∧
      dataR.bootstrapBackend.specRtWiredErr Er R W cfg γ γ.boot.length S true (1 : Qp).half.half QdAt
  dProbe : ∀ ρw γA, dataR.memberWritable.specErr E { DM with Qd := QdAt ρw γA } cfg
  dSnapDir : ∀ (ρw : GName) (γA : ApplyNames) (γd γf : GName) (γB : backend.BNames) (i : Fs.Ino) (D : backend.Data),
    QdAt ρw γA γd γf γB i D ⊢ QdAt ρw γA γd γf γB i D ∗
      ∃ γs : GName, ⌜γ.snapLoc id = some γs⌝ ∗
        snapDirInvH (config.snapDirOf cfg.DataDir') γs (srvImageM γ) (DM.Rm γd γf)

theorem RestartHypsPreH.toErr {R : ImgR GF} {W : RestartWI GF} {DM : RestartDM GF}
    {WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF} {CU : Robust.WalAbs → w64 → Prop}
    {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {γ : SrvRaft} {id : w64}
    {QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF}
    (h : RestartHypsPreH R W DM WOc CU cfg γ id QdAt) : RestartHypsPreHErr fmtErrorOk errNe R W DM WOc CU cfg γ id QdAt where
  wExist := h.wExist
  wUnsaved := h.wUnsaved
  wDirW := h.wDirW
  wOpen := h.wOpen
  wToC := h.wToC
  wRows := h.wRows
  dDirs := h.dDirs
  dProbe := h.dProbe
  dSnapDir := h.dSnapDir

set_option maxHeartbeats 6000000 in
/-- `bootstrap.wp_proofRestartWalkPreH` for any predicate of the error (p2-su-err), and any URLs, initial cluster and token in the
configuration (p2-su-mlaw): the member id and the voters are the caller's. -/
theorem bootstrap.wp_proofRestartWalkPreHErr (E : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] (Er : GoInterface → IProp GF) [hA : ErrAny Er] (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) [HasExt reflectExt]
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF)
    (hC : letI : MemStorReg GF := ⟨γ.reg⟩; walkR.calleesErr T E Er (GF := GF) (hG := hG))
    (hFinPr : finalizePreHSpecErr Er (GF := GF) (hG := hG))
    (H : RestartHypsPreHErr E Er R W DM WOc CU cfg γ id QdAt)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (ρ : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf γil : GName)
    (γsNew : srvApi.KVSNames) (Ir : backend.BNames → IProp GF)
    (hρRaft : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hPin : RestartTmp.kvPin γ ρ.rd.kv)
    (Hvs : γ.vs = ps) (Hpss : ps.Pairwise (fun a b => uint.Z a < uint.Z b))
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (HidR : id ≠ W64 18446744073709551615 ∧ id ≠ W64 18446744073709551614)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hcok : bootCfgOk cfg) (HT : T cfg.PeerTLSInfo') (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (HdbOk : storage.dbOpensOk)
    (Hbnd : threadBound GF ≤ backend.rdPoolN)
    (HN : N + 7 + bootWB ≤ backend.wbInit) :
    let Lk := crLink (GF := GF) ρ.rd ρ.lw γ.boot.length γil
    let q := (1 : Qp).half.half
    letI : MemStorReg GF := ⟨γ.reg⟩
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        R.CodeW hG.goose_localGS γw γf ∗ R.CodeD hG.goose_localGS γd γf ∗ W.sdAt γw γd γf ∗
        memberReceipt R hG.goose_localGS γw γd ∗
        threadTok ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ memStorCells (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ dghostVar ρ.lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ □ (∀ γB : backend.BNames, Ir γB) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
            (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool)
            (Hk : backend.Data → IProp GF) (γA : ApplyNames) (gBoot : GName) (tag : Option Nat) (ρw : GName),
            ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ γ.cl.bootLen ≤ σ.commit ∧
              uint.nat i = A.length ∧ imageRestAtOn ρ.rd.kv γ.boot i A A D ∧
              imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
              (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
              (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρ.rd.kv A ∧ mvcc.svKeyOk D)⌝ ∗
            srvRLogLb ⟨γ, [], W64 0⟩ A ∗
            mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u ∗
            (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
            confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
            bootSeal gBoot i ∗ monoNatLbOwn gBoot 0 ∗
            bootOkRKPreH cfg γ ρ.rd id N dir σ Hs i A D u ∅ b i0 h γB gBoot tag ρw ρ.lw γsNew Lk Ir
              (fun δ => srvPrI ρ.rd γ.boot.length δ.ph.ls) Hk (fun δ _ _ => δ = γA) q ∗
            (∃ γpre : GName, ⌜srvHkRowPropIG γA.ph.bP ρ.rd γ.boot.length γA.m0.1 γpre Hk⌝ ∗
              dghostVar γpre DFrac.discard true) ∗
            ⌜i = metaIdx D⌝ ∗ (∃ w : Loc, W.WOh γw w h σ Hs i) ∗ QdAt ρw γA γd γf γB i0 D ∗
            memStorCells (∅ : GMap Loc MemStorNamesRec)) }} := by
  intro Lk q
  letI : MemStorReg GF := ⟨γ.reg⟩
  let rd := true
  let TMs := fun r : Option Nat => rtClaimRow γ.cl r ρ.lw Ir (fun _ _ => iprop(True))
  have Hk0 : ρ.rd.kv.c0 = W64 0 := hPin.1
  haveI : Persistent (W.sdAt γw γd γf) := W.sdAt_persistent γw γd γf
  haveI : Persistent (memberReceipt R hG.goose_localGS γw γd) := by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  wp_start as ⟨Hcw, Hcd, #Hsd0, #Hrcpt, Htok, #Hzlg, Hfg, Hvoff, Hrauth, HMc, #Htp, HLB, HlwGate, #HIr, #Hsrl, #Hkv⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iassumption
  ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hzlg
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_auto_lc 8
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hC.hUint as %f0 -
    wp_apply hC.hBytes as %hs -
    wp_apply hC.hStr as %f1 -
    wp_apply hC.hInt as %f2 -
    wp_apply hC.hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hC.hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  -- (2) `TouchDirAll(cfg.DataDir)`
  obtain ⟨M, S, hTouch, hSnap, hBoot⟩ := H.dDirs
  have hT0 := hTouch γd γf .data
  simp only [DataDirSel.path, DataDirSel.ready] at hT0
  wp_apply hT0 $$ [Hcd] as %terr Ht
  · iframe Hcd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hcd⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (by decide) (by decide))
      $$ [$Hasl $Hte] as %e0 He0
    iapply HΦ
    iframe Htok
    ileft; iexact He0
  subst Heq
  wp_auto
  -- (3) `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  have hT1 := hTouch γd γf .member
  simp only [DataDirSel.path, DataDirSel.ready] at hT1
  wp_apply hT1 $$ [Hcd] as %terr Ht
  · iframe Hcd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hcd⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (by decide) (by decide))
      $$ [$Hasl $Hte] as %e0 He0
    iapply HΦ
    iframe Htok
    ileft; iexact He0
  subst Heq
  wp_auto
  -- (4) `bootstrapSnapshot(cfg)`
  wp_apply (hSnap γd γf) $$ [Hcd] as %ss ⟨#Hss, Hcd⟩
  · iframe Hcd; try iframe #
  -- (5) `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1 HT) as %prt %perr Hprt
  icases Hprt with (He | ⟨%Heq, #HprtOk⟩)
  · ihave %Hne := hA.ne _ $$ He
    obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; iexact He
  subst Heq
  wp_auto
  -- (6) `wal.Exist(cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  wp_apply (H.wExist γw γf) $$ [Hcw] as %hb ⟨%Hhb, Hcw⟩
  · iframe Hcw
  subst Hhb
  wp_auto
  -- (8) `wal.Unsaved(cfg.Logger, cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
  · iframe DedicatedWALDirF
  wp_apply (H.wUnsaved γw γf) $$ [Hcw] as %ub %uerr ⟨%Hub, Hcw⟩
  · iframe Hcw; try iframe #
  try wp_auto
  wp_join at next with [unsaved uerr]
  · cases uerr with
    | nil =>
      have Hubf : ub = false := by
        cases ub
        · rfl
        · exact absurd ⟨rfl, rfl⟩ Hub
      subst Hubf
      wp_auto
      wp_join_done
    | ok ue =>
      wp_auto
      wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
      · iframe DedicatedWALDirF
      wp_apply hC.hStr as %f1 -
      wp_apply hC.hErr as %f2 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hC.hWarn
      · iexact Hzlg
      wp_join_done
  -- Open the guarded backend and release its pre-image gate before WAL recovery.
  ihave Hlc12 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc1 $Hlc2]
  ihave Hlc34 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc3 $Hlc4]
  ihave Hlc56 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc5 $Hlc6]
  ihave Hlc78 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc7 $Hlc8]
  ihave Hlc14 := (lc_split (n := 2) (m := 2)).2 $$ [$Hlc12 $Hlc34]
  ihave Hlc58 := (lc_split (n := 2) (m := 2)).2 $$ [$Hlc56 $Hlc78]
  ihave HlcBoot := (lc_split (n := 4) (m := 4)).2 $$ [$Hlc14 $Hlc58]
  have hread : readNamesAt γ ρ = ρ.rd := by
    unfold readNamesAt
    rw [← hρRaft]
  have hOpen := hBoot ρ N γw γd γf ρ.lw γil Ir HN
  simp only [hread] at hOpen
  wp_apply hOpen $$ [Hfg Hvoff HlcBoot Hcd Hcw Hsd0 HLB HlwGate] as %bkl %berr Hb
  · iframe Hfg Hvoff HlcBoot Hcd Hcw Hsd0 HLB HlwGate; iframe #
    ipureintro; exact ⟨⟨Hcok, Hns, HdbOk⟩, hPin⟩
  icases Hb with (He | Hb)
  · ihave %Hne := hA.ne _ $$ He
    obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; iexact He
  icases Hb with ⟨%Heq, Hcw, %gBoot, %bk, %γA, %π0, %cil, %d, %Dn, %i0, %r, %so, %A, %u,
    %Hk, %ρw, %γpre, %γcl, %Rhk, Hbk, %Hbk0, Hsnap, %Hshape, Hrec, %HsoLe, Hwbt, Hlast,
    #Hgate, Hpre, Hcl, #Hrhk, Hlw1, Hlw2, Hlw3, HrowsG, HnewG, %hHkOk, HMR,
    #Hdb, #Hprov, HSD, %Himg, #HLb, #Hmv, #Hpair, Hconf, Hobs, HQd⟩
  subst Heq
  obtain ⟨HbeT, HbD, Hm0eq, hγA, hdP⟩ := Hbk0
  obtain ⟨HiA, HI, HstOk, Hclaim, Hst, Hvot, Hcvl, Hcvi, Hrm⟩ := Himg
  let TMh := heldClaimRow (rtMeta γ.cl r) ρ.lw Ir (fun _ _ => iprop(True)) γA
  let PkR := fun γB : backend.BNames =>
    batchLockInv γA (TMs r γA.ph γB d.P iprop(True) (fun _ => iprop(True)))
  let PkhR := fun γB : backend.BNames =>
    batchLockInv γA (TMh γA.ph γB d.P iprop(True) (fun _ => iprop(True)))
  let PrR := srvPrI (GF := GF) ρ.rd γ.boot.length γA.ph.ls
  let bkR : mvcc.KBReal := {d with cm := true}
  iunfold bootBackendRowsRXQSG at HrowsG
  iNamed HrowsG
  iunfold bootBackendNewInMSelTMGH at HnewG
  icases HnewG with ⟨HpostG, Hck⟩
  iunfold backend.newPostKMGInH at HpostG
  icases HpostG with ⟨#HBSG, #HSCG, HK, Hview, Hhook, Hrb, Hrd, Hdl, Hfk, Hsr, HclaimTok, Hok⟩
  icases mvcc.api.etcdStorage_openM.reserve_preForStamped bkR (PkR d.γB) Dn PrR Hbe.2.1 Hbe.2.2.2.2.2.2.1 rfl $$ [Hview Hfk] with ⟨Hwit, HpreW⟩
  · isplitl [Hview]; · iExactEq Hview; rfl
    iExactEq Hfk; rfl
  icases dghostVar_split γA.ph.ck (claimOfP d.P Dn) (DFrac.own (1 : Qp).half.half)
    (DFrac.own (1 : Qp).half.half) $$ [Hck] with ⟨HckG, HckKeep⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hck
  ihave HckG' : dghostVar (futPhys π0 d.γB).ck (DFrac.own (1 : Qp).half.half)
      (kvClaim ρ.rd.kv A) $$ [HckG]
  · rw [← hγA, ← Hclaim.1, ← claimOfP_KB d Dn]
    iexact HckG
  ihave #HgateB : restartOpenGateInv ρ.rd γA π0 bkR.γB bkR.P bkR.gx ρw γpre γcl ρ.lw Dn A $$ []
  · iExactEq Hgate; rfl
  ihave HckB : dghostVar (futPhys π0 bkR.γB).ck (DFrac.own (1 : Qp).half.half) (kvClaim ρ.rd.kv A) $$ [HckG']
  · iExactEq HckG'; rfl
  imod restartOpenGateInv_release ρ.rd γA π0 bkR ρw γpre γcl ρ.lw γsNew Dn A ⊤ CoPset.subseteq_top
    $$ [$HgateB $Hpre $Hcl $Hwit $HckB $Hlw1 $Hlw2] with ⟨%γst, %γret, #HpreDisc, #HclDisc, #Hlend, Hst0, Hret⟩
  ihave HgateL : restartGateLive ρ.rd γA bkR Dn A ρw ρ.lw γsNew $$ [Hst0 Hret Hlw3 Hlast HckKeep]
  · iunfold restartGateLive
    iexists π0, γpre, γcl, γst, γret
    iframe HgateB HpreDisc HclDisc Hlend Hst0 Hret Hlw3 Hlast
    isplitr; · ipureintro; exact hγA
    iExactEq HckKeep; rfl
  ihave HpreCert : iprop(∃ γpre' : GName, ⌜srvHkRowPropIG γA.ph.bP ρ.rd γ.boot.length γA.m0.1 γpre' Hk⌝ ∗
      dghostVar γpre' DFrac.discard true) $$ []
  · iexists γpre
    iframe HpreDisc
    ipureintro; rw [HγB.2.2.2.1]; exact hHkOk
  let Gr := restartPreGate (GF := GF) d.P Dn γpre
  ihave #HG := restartPreGate_release d.P Dn γpre $$ HpreDisc
  ihave #HBSG0 : backend.isBackendSG Gr d.γB d.P (mvcc.api.mvccW d.gx) (PkR d.γB) (PkhR d.γB) iprop(True) d.be PrR Hk $$ []
  · iExactEq HBSG; rfl
  ihave #HSCG0 : backend.isStopChansMG Gr d.γB d.P (mvcc.api.mvccW d.gx) (PkR d.γB) d.be (some i0) PrR $$ []
  · iExactEq HSCG; rfl
  ihave #HGr : iprop(□ ∀ S, Gr S) $$ []
  · iintro !>; iExactEq HG; rfl
  ihave #HBS := backend.isBackendSG_release Gr d.γB d.P (mvcc.api.mvccW d.gx) (PkR d.γB)
    (PkhR d.γB) iprop(True) d.be PrR Hk $$ HBSG0 HGr
  ihave #HSC := backend.isStopChansMG_release Gr d.γB d.P (mvcc.api.mvccW d.gx) (PkR d.γB)
    d.be (some i0) PrR $$ HSCG0 HGr
  -- Use the guard release for the actual backend selected by recovery.
  have hbk : {bootKB d.γB d.be d.gx (storage.openLimit cfg) with cm := true} = bkR := by
    have hbt : d.BT = bootBT := congrArg backend.BParams.BT hdP
    have hmax : d.hookMax = 4 := congrArg backend.BParams.hookMax hdP
    have hlim : d.limit = storage.openLimit cfg := congrArg backend.BParams.limit hdP
    simp only [bkR, bootKB, hbt, hmax, hlim]
  ihave Hsnapshot : iprop(⌜∃ voter, γ.vs = [voter]⌝ -∗
      □ mvcc.api.mvccRegd bkR -∗ backend.SnapshotPipe.observedBackend bkR restore.bootImage) $$ [Hobs]
  · iintro %hok #Hreg
    ihave Huse := Hobs $$ %hok
    iunfold snapshotAtOpen at Huse
    ihave #Huse := Huse
    ihave #Hbackend := backend.isBackendS_isBackend d.γB d.P _ _ _ _ d.be PrR $$ HBS
    rw [← hbk]
    iapply Huse $$ %d.be [] []
    · iintro !>; iExactEq Hreg; rfl
    iExactEq Hbackend; unfold PkR TMs; rw [hdP]; rfl
  ihave Hnew : bootRestPreH d.γB d.P (fun _ => mvcc.api.mvccW d.gx) PkR PkhR (bootLeft N)
      d.be Dn (some i0) (fun _ => PrR) (fun _ => Hk) $$ [HK Hhook Hrb Hrd Hdl Hsr HclaimTok Hok]
  · iunfold bootRestPreH
    iframe HBS HSC HK Hhook Hrb Hrd Hdl Hsr HclaimTok Hok
  ihave #HRhk := Hrhk $$ HpreDisc
  ihave Hrows : bootBackendRowsRXQS cfg bk gBoot (TMs r) γA q cil d γ.cl
      (iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J))
      Lk true $$ [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRXQS
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hseal Hcons HbootM HbootRT0 HhkAt Hbfile
    isplitr; · ipureintro; exact Hci
    isplitr
    · icases Hbh with ⟨%lgh, #Hbh0⟩
      iexists lgh
      iapply storage.isBackendHooksG_release Rhk bk.beHooks' _ lgh $$ Hbh0 HRhk
    isplitr; · ipureintro; exact HγB
    isplitr
    · iintro !> %π %γB %P %D %h Hk Hf
      icases HmetaSnap $$ %π %γB %P %D %h Hk Hf with ⟨Hk, Hf, Hw⟩
      iframe Hk Hf
      iintro %Ir' %Q' %W %b #Hb Hsl
      iapply Hw $$ %(fun _ => iprop(True)) %(Ir γB) %(fun _ => iprop(True)) %W %b [] Hsl
      ihave HbG := EtcdGrove.backend.isBackendG_of_true $$ Hb
      iExactEq HbG; rfl
    ipureintro; exact Hbe
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  wp_apply (H.wDirW γw γf) $$ [Hcw] as %werr ⟨%Hwe, Hcw⟩
  · iframe Hcw; try iframe #
  subst Hwe
  wp_auto
  wp_apply hC.hInfo
  · iexact Hzlg
  ihave Hnew : bootWalPreH (TMs r) PkhR N γA d Dn (some i0) PrR Hk $$ [Hnew]
  · iunfold bootWalPreH
    iexact Hnew
  wp_apply (etcdserver.bootstrapWALFromSnapshot.wp_proofWalFromSnapRQSPreH R W WOc CR CU cfg id γ H.wOpen H.wToC hCU H.wRows hC.hBCSSlot hC.hInfo hC.hIDStrP hC.hStr
      hC.hUint64 hC.hGCh hC.hGTh hC.hSRT Hfnc Hns N bkl bk so γw γd γf r gBoot (TMs r) γA q cil d Dn i0
      (iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) Lk PkhR (rd := true)
      HbD Hm0eq (walkR.on_membersDecode d HI) Hshape HsoLe PrR Hk)
    $$ [Hbk Hsnap Hrec Hcw Hrows Hnew HMR HSD]
    as %bwl ⟨%v, %h, %σ, %Hs, %cid, Hbw, %Hv, Hbk, Hrows, Hnew, HrOk, Harea, HRR, %Hσ, HWOh, -⟩
  · iframe Hbk Hsnap Hrec Hcw Hrows Hnew HMR HSD Hsrl; iframe #
  iunfold bootWalPreH at Hnew
  obtain ⟨Hvlg, Hvhw⟩ := Hv
  obtain ⟨Hrf, Hb0, Hbi, Hic, Hit, HbLc⟩ := Hσ
  icases bootBackendRowsRAtXQS_pure cfg bk gBoot (TMs r) γA q cil d γ.cl σ.hs.Term' _ Lk $$ Hrows with ⟨Hrows, %Hbe⟩
  obtain ⟨Hbe1, HbeM, HbeR, HbeC⟩ := Hbe
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iunfold walRecRows at HRR
  icases HRR with ⟨⟨%co, Hsnap⟩, #Hmeta, #Hhs, #Hez⟩
  try wp_auto
  -- (18) `bootstrapCluster(cfg, bwal, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hProbe : runProbeErr E cfg (QdAt ρw γA γd γf d.γB i0 Dn) := by
    iintro %Φ Hpre Hpost
    iapply (H.dProbe ρw γA γd γf d.γB i0 Dn) $$ Hpre
    inext
    iintro %e ⟨He, Hq⟩
    iapply Hpost
    iframe He
    iright; iexact Hq
  have hClusT := hC.hClus cfg _ (hC.hWith cfg _ hProbe) bwl prt (DFrac.own 1) v DFrac.discard
    (snapshotMetadata.mk id cid) Hbwnn Hvhw
  wp_apply hClusT $$ [HQd Hbw] as %c %cerr ⟨Hbw, -, Hc⟩
  · iframe HQd Hbw Hmeta; try iframe #
    ipureintro; exact ⟨Hlen, Hwne⟩
  icases Hc with (He | ⟨%Heq, HQd, %bc, Hc, %Hbc, Hcb⟩)
  · ihave %Hne := hA.ne _ $$ He
    obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootRestPreH at Hnew
    icases Hnew with ⟨#HB, #HSCclose, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ PrR $$ HB
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx)
        (PkR d.γB)
        PrR d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSCclose; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; iexact He
  subst Heq
  obtain ⟨Hbcid, Hbcrm⟩ := Hbc
  wp_auto
  -- (19) `bootstrapStorage(cfg, backend, bwal, cluster)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hStorT := hC.hStor cfg bkl bwl c Hbwnn
  wp_apply hStorT as %sl Hs
  · iframe #
  -- (20) `cluster.Finalize(cfg, s)` at `(TMs r, PrR, Hk)`
  have Himgok : membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P Dn))
      (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem :=
    walkR.on_clusterImageOk_mem d.P HI (schema.kb_RB d _ (by decide)) (schema.kb_RB d _ (by decide))
      (schema.kb_RB d _ (by decide)) (ms := (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem)
      (by rw [Hk0]; exact Hcvi)
  have Hfo := restMemAt_finalizeOk ps γ.boot A id (min (uint.nat (metaIdx Dn)) γ.boot.length) Hst Hlog Hpsnd Hidps
  have hFinT := hFinPr cfg c sl bc (bootstrappedStorage.mk bkl bwl) bk v d (fun _ => mvcc.api.mvccW d.gx)
      PkR PkhR N Dn (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) id cid (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem
      (membership.memUrls (memBoot γ.boot)) (some i0) (fun _ => PrR) (fun _ => Hk)
      Hvhw ⟨HbeT, Himgok, Hfo.1, Hfo.2.1, Hfo.2.2, Hvot⟩
      Hbe1 HbeM HbeR HbeC
  wp_apply hFinT $$ [Hc Hs Hbk Hbw Hnew Hwbt Hcb] as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, #HnNC, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt Hcb; try iframe #
    iapply srvPrI_rbUpdS_memBkts ρ.rd γ.boot.length γA.ph.ls (backend.rbData d.P Dn)
  rw [walkR.on_withMemBkts HI] at *
  icases Hfin with (He | ⟨%Heq, Hdone⟩)
  · ihave %Hne := hA.ne _ $$ He
    obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold bootRestPostPreH at Hnew
    icases Hnew with ⟨#HB, #HSCclose, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ PrR $$ HB
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx)
        (PkR d.γB)
        PrR d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSCclose; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; iexact He
  subst Heq
  -- (2026-12-22) the version field's tie at the rest model's buckets, as the image's
  ihave Hdone := bootClusterDoneR_bk (bk' := (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).bk) (fun hv => by
    have h := walkR.on_clusterVerIn d.P HI (schema.kb_RB d _ (by decide)) (min (uint.nat (metaIdx Dn)) γ.boot.length) hv
    rw [Hk0] at h; exact h) $$ Hdone
  try wp_auto
  -- (22-25) conf state from backend members at `(TMs r, PrR, Hk)`
  icases snapCC_meta_open v.snapshot' _ $$ Hsnap with ⟨%pm, %Hsnn, Hsmeta, Hsm, Hsclose⟩
  rw [show decide (v.snapshot' = null) = false from decide_eq_false Hsnn]
  try wp_auto
  rw [Hbe1]
  wp_apply (confState_wpPreH hC.hBCS Hbnd cfg.Logger' d (fun _ => mvcc.api.mvccW d.gx)
      PkR PkhR N Dn (some i0)
      (walkR.on_membersDecode d HI) HbeM HbeR (fun _ => PrR) (fun _ => Hk))
    $$ [Htok Hnew] as %csv ⟨Htok, Hnew, %keys, ⟨%Hkeys, %Hknd, %Hcsv⟩, Hvs, Hls⟩
  · iframe Htok Hnew; try iframe #
    ipureintro; exact Hlgnn
  icases smCC_setCS pm _ $$ Hsm with ⟨%pc, %Hpmnn, Hpc, Hset⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hslnn⟩
  iStructNamedSuffix Hbw "W"
  iStructNamedSuffix Hs "S"
  wp_auto
  ihave Hcs0 := csOwn_of_struct cs_ptr csv.Voters' csv.Learners' _ _ ⊤ $$ [cs Hvs Hls]
  · isplitl [cs]
    · rw [← Hcsv]; iexact cs
    iframe Hvs Hls
  imod Hcs0
  icases csOptCC_of_ownCSM cs_ptr _ $$ Hcs0 with ⟨%cc, Hcc, %Hccm⟩
  ihave Hsm := Hset $$ %cs_ptr %(some cc) Hpc Hcc
  wp_apply (hC.hGI pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; simp only [smOptCC]; iexact Hsm
  wp_apply hC.hUint64 as %f0 -
  wp_apply (hC.hGT pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; iexact Hsm
  wp_apply hC.hUint64 as %f1 -
  ihave Hsm : smPtsCC pm (DFrac.own 1) (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) $$ [Hsm]
  · simp only [smOptCC]; iexact Hsm
  iunfold smPtsCC at Hsm
  icases Hsm with ⟨%pc', %pi, %pt, %-, Hpc, Hcc, Hpi, Hoi, Hpt, Hot, Hpb⟩
  wp_auto
  wp_apply (hC.hCSS pc' (DFrac.own 1) (some cc)) $$ [Hcc] as %str Hcc
  · iframe #; iexact Hcc
  wp_apply hC.hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hC.hInfo
  · iexact Hzlg
  ihave Hsm : smPtsCC pm (DFrac.own 1) ⟨some cc, some σ.base.index', some σ.base.term', []⟩
    $$ [Hpc Hcc Hpi Hoi Hpt Hot Hpb]
  · iunfold smPtsCC
    iexists pc', pi, pt
    isplitr
    · ipureintro; exact Hpmnn
    iframe
  ihave Hsnap := Hsclose $$ %(SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) Hsmeta Hsm
  ihave Hsa := snapArg_of_cc v.snapshot' cc σ Hccm.2 $$ Hsnap
  ihave Hbw : (bwl ↦ v : IProp GF) $$ [lgW haveWALW wW stW entsW meta'W snapshotW]
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (sl ↦ bootstrappedStorage.mk bkl bwl : IProp GF) $$ [backendS walS]
  · iapply typedPointsto_combine _ _ _ Hslnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  -- (26) `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hRaftT := hC.hRaft cfg ⟨[], [], ∅, fun _ => []⟩ c bwl bc v (DFrac.own 1) (DFrac.own 1) DFrac.discard (snapshotMetadata.mk id cid) σ
    cc.model (DFrac.own 1) DFrac.discard (fun h => by rw [Hvhw] at h; cases h)
  simp only [Hvhw, ↓reduceIte] at hRaftT
  iapply wp_fupd
  wp_apply hRaftT $$ [Hbw Hsa] as %rl ⟨Hbw, %bv, Hr, Hraft, -, -, -⟩
  · iframe Hbw Hmeta Hsa Hhs Hez; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hcok.2.2.2.2.1, fun h => Hps0 (h ▸ Hidps), ?_, ?_⟩
      · exact HidR.1
      · exact HidR.2
    ipureintro
    refine ⟨Hrf.1, by have := Hrf.2.1; omega, Hb0⟩
  have hsort := restMemAt_idsSorted γ.boot A ps (min (uint.nat (metaIdx Dn)) γ.boot.length) Hst Hlog Hpsnd Hpss
  have hcs : v3ConfStateIs Dn cc.model := by
    rw [Hccm.1]
    exact v3ConfStateIs_of_keys Dn (backend.rbData d.P Dn) (walkR.on_membersDecode d HI)
      (rbData_members d Dn) keys Hkeys Hknd
  icases bootRaftBuiltR_fresh ∅ _ _ _ _ _ $$ HMc Hraft with ⟨%hM, HMc, Hraft⟩
  ihave Hrows : bootBackendRowsRAtXQS cfg bk gBoot (TMs r) γA q cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk true
    $$ [Hrows]
  · simp only [bootPathRow]; iexact Hrows
  ihave HpreOpen : mvccPreOpenWand bkR (PkR d.γB) Dn (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u PrR $$ [HpreW]
  · iunfold mvccPreOpenWand
    iapply HpreW $$ %(kvModel ρ.rd.kv A) %(crevOf ρ.rd.kv A) %u
  ihave Hok := bootRestartG.okRKPreH hC.hRows cfg γ ρ.rd id N dir σ Hs (metaIdx Dn) A Dn u ∅ _ _
    (bootstrappedStorage.mk bkl bwl) bk v bc bv gBoot r ρw ρ.lw γsNew γA cil d cid cc.model ps h i0
    hM ⟨Hpsne, Hpsnd, Hps0, Hidps, Hvs, Hlog⟩ hsort (restMemAt_dir γ.boot A ps _ dir Hst Hlog Hpsnd Hdir)
    (memBootUrls_dir ps γ.boot dir Hlog Hdir) rfl Hbcid Hbcrm
    hcs HbD Hm0eq Lk Ir (fun δ => srvPrI ρ.rd γ.boot.length δ.ph.ls) Hk
    (fun δ _ _ => δ = γA) rfl q
    $$ [«$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew HpreOpen Hsnapshot HgateL]
  · iframe «$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew HpreOpen Hsnapshot HgateL
    iframe Hss HprtOk Hseal0
    ipureintro; exact Hlen
  imod Hok with ⟨#HsealD, -, Hok⟩
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; rfl
  icases Hconf with ⟨%mb, Hca, Hrw⟩
  iexists d.γB, i0, h, σ, Hs, metaIdx Dn, A, Dn, mb, u, Hk, γA, gBoot, r, ρw
  iframe HsealD Hseal0 Hok HpreCert HLb Hmv Hpair Hca Hrw HQd HMc
  isplitr
  · ipureintro
    exact ⟨Hbi, Hic, Hit, HbLc, HiA, HI, HstOk, Hrm, Hclaim⟩
  isplitr
  · ipureintro; rfl
  iexists v.w'; iexact HWOh

theorem bootstrap.wp_proofRestartWalkPreH [HasExt reflectExt]
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF)
    (hC : letI : MemStorReg GF := ⟨γ.reg⟩; walkR.callees (GF := GF) (hG := hG))
    (hFinPr : finalizePreHSpec (GF := GF) (hG := hG))
    (H : RestartHypsPreH R W DM WOc CU cfg γ id QdAt)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (ρ : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf γil : GName)
    (γsNew : srvApi.KVSNames) (Ir : backend.BNames → IProp GF)
    (hρRaft : ρ.rd.raft = ⟨γ, [], W64 0⟩) (hPin : RestartTmp.kvPin γ ρ.rd.kv)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (HdbOk : storage.dbOpensOk)
    (Hbnd : threadBound GF ≤ backend.rdPoolN)
    (HN : N + 7 + bootWB ≤ backend.wbInit) :
    let Lk := crLink (GF := GF) ρ.rd ρ.lw γ.boot.length γil
    let q := (1 : Qp).half.half
    letI : MemStorReg GF := ⟨γ.reg⟩
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        R.CodeW hG.goose_localGS γw γf ∗ R.CodeD hG.goose_localGS γd γf ∗ W.sdAt γw γd γf ∗
        memberReceipt R hG.goose_localGS γw γd ∗
        threadTok ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ memStorCells (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ dghostVar ρ.lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ □ (∀ γB : backend.BNames, Ir γB) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ kvInv ⟨γ, [], W64 0⟩ ρ.rd.kv }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
            (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool)
            (Hk : backend.Data → IProp GF) (γA : ApplyNames) (gBoot : GName) (tag : Option Nat) (ρw : GName),
            ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ γ.cl.bootLen ≤ σ.commit ∧
              uint.nat i = A.length ∧ imageRestAtOn ρ.rd.kv γ.boot i A A D ∧
              imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
              (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
              (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρ.rd.kv A ∧ mvcc.svKeyOk D)⌝ ∗
            srvRLogLb ⟨γ, [], W64 0⟩ A ∗
            mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u ∗
            (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
            confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
            bootSeal gBoot i ∗ monoNatLbOwn gBoot 0 ∗
            bootOkRKPreH cfg γ ρ.rd id N dir σ Hs i A D u ∅ b i0 h γB gBoot tag ρw ρ.lw γsNew Lk Ir
              (fun δ => srvPrI ρ.rd γ.boot.length δ.ph.ls) Hk (fun δ _ _ => δ = γA) q ∗
            (∃ γpre : GName, ⌜srvHkRowPropIG γA.ph.bP ρ.rd γ.boot.length γA.m0.1 γpre Hk⌝ ∗
              dghostVar γpre DFrac.discard true) ∗
            ⌜i = metaIdx D⌝ ∗ (∃ w : Loc, W.WOh γw w h σ Hs i) ∗ QdAt ρw γA γd γf γB i0 D ∗
            memStorCells (∅ : GMap Loc MemStorNamesRec)) }} := by
  intro Lk q
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ ⟨Hpkg, H1, H2, H3, H4, H5, H6, H7, H8, -, H⟩ HΦ
  iapply (bootstrap.wp_proofRestartWalkPreHErr fmtErrorOk errNe (fun _ => True) R W DM WOc CU CR cfg γ id QdAt (letI : MemStorReg GF := ⟨γ.reg⟩; walkR.callees.toErr hC) hFinPr H.toErr hCU ρ N dir ps γw γd γf γil γsNew Ir hρRaft hPin Hvs
    (by rw [Hvs.symm.trans Hvsb]; exact bootGo.ps_lt U _ (by rw [← Hvs.symm.trans Hvsb]; exact Hpsnd)) Hpsne Hpsnd Hps0 Hidps Hlog
    (by rw [Hid]; exact HidOk) Hdir Hcok trivial Hfnc Hns Hwd Hlen HdbOk Hbnd HN) $$ [Hpkg H1 H2 H3 H4 H5 H6 H7 H8 H] HΦ
  iframe Hpkg H1 H2 H3 H4 H5 H6 H7 H8 H
end walkPreH
end Perennial.EtcdGrove.etcd_dist.Skel
