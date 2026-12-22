/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Proof of `bootstrapBackend.specFirstExistSel`** (`bootstrapBackend(cfg, false)`
in selected-owner pending-guard mode):
* Mirrors `bootstrapBackend.wp_proofFirstExist` (`bootstrapBackend.lean`) using `storage.OpenBackend.specIn`,
  `consistentIndex.SetBackend.specNC` + `ci_swap_bootR_E` + caller `SwapAu0`, `wp_apply (lc := 3) wp_with_defer`,
  `wp_ci_getAtQ`, and `bootMetaAt_gateQ` at `q = 1/4`.
* Leaves `bootstrapBackend.lean` and `bootstrapBackend.specFirstExist` completely untouched.
Proof tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistSelDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section proofFirstExistSel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

private theorem openOutM_congrR {path : GoString} {γ γ' : BNames} {P P' : BParams}
    {W W' Pk Pk' : BNames → IProp GF} {nf : Bool}
    {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino}
    {md : BModeF HasLC.hasLC GF} {Pr Pr' : BNames → GMap GoString BktData → IProp GF}
    {Hk Hk' : BNames → Data → IProp GF}
    (hγ : γ = γ') (hP : P = P') (hW : W γ = W' γ') (hPk : Pk γ = Pk' γ')
    (hPr : Pr γ = Pr' γ') (hHk : Hk γ = Hk' γ') :
    storage.openOutM path γ P W Pk nf Qo i0 md Pr Hk ⊢
      storage.openOutM path γ' P' W' Pk' nf Qo i0 md Pr' Hk' := by
  subst hγ; subst hP
  cases md with
  | plain => simp only [storage.openOutM]; exact .rfl
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    simp only [storage.openOutM]
    rw [hW, hPk, hPr, hHk]

open Fs in
private theorem firstSel_wp_syncBackendDir_out (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk }} := by
  iintro %Φ ⟨#Hpkg, Hout⟩ HΦ
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · cases md with
    | plain =>
      isimp only [storage.openOutM, backend.bPath, onFs_none hfs] at Hout
      icases Hout with ⟨Hf, -⟩; iexfalso; iexact Hf
    | crash KB IC Out gic gout γt gq hc1 hc2 =>
      isimp only [storage.openOutM, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩; iexfalso; iexact Hf
  obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
  have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
  imod osLogLb_0 with #Hlb
  cases md with
  | plain =>
    isimp only [storage.openOutM, backend.bPath, onFs_some hfs, backend.nameAtF] at Hout
    icases Hout with ⟨⟨%i, Hbi, %R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩, Hopt⟩
    obtain ⟨hpath, hb, hi, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutM, backend.bPath, onFs_some hfs, backend.nameAtF]
    iframe Hopt; iexists i; iframe Hbi
    iexists R, config.snapDirOf cfg.DataDir', b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hn; ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, Hqo, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF]
    iframe Hck Hqo Hino
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp; ipureintro; exact ⟨hpath, hb, hfit⟩

open Fs in
private theorem firstSel_wp_syncBackendDir_outL (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qo Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk ∗ bootSyncLaw md Qo Qs }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qs i0 md Pr Hk }} := by
  cases md with
  | plain =>
    iintro %Φ ⟨#Hpkg, Hout, -⟩ HΦ
    wp_apply (firstSel_wp_syncBackendDir_out hSBD cfg hdd (Qo := Qo)) $$ [$Hpkg $Hout] as Hout
    iapply HΦ; simp only [storage.openOutM]; iexact Hout
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    iintro %Φ ⟨#Hpkg, Hout, Hlaw⟩ HΦ
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · isimp only [storage.openOutM, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩; iexfalso; iexact Hf
    obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
    isimp only [bootSyncLaw, hfs] at Hlaw
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, ⟨%oc, Hqo⟩, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    imod Hlaw $$ Hqo with ⟨%n, #Hlb, Hw⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc n hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, #Hcm⟩
    iapply HΦ
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF]
    iframe Hck Hino
    isplitl [Hw]
    · iexists oc; iapply Hw $$ Hcm
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp; ipureintro; exact ⟨hpath, hb, hfit⟩

/-- Generic `SetBackend.specNC` boot-swap combinator (local copy to keep Proof tier disjoint from `BootstrapBackendVseSel`). -/
private theorem firstSel_wp_ci_swapBoot_au (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt x : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hp' : s'.p = π'.m0.1) (Lk : TLink GF := TLink.triv)
    (P_in P_out : IProp GF) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootTok γ ∗ ghostVar γ.mt (1 : Qp).half x ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗ P_in ∗
        (P_in -∗ |NC={⊤ \ ↑ciN, E_swap}=>
          applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
          (ghostVar γ.cur (1 : Qp).half.half π' ={E_swap, ⊤ \ ↑ciN}=∗ P_out))) -∗
      (applyThreadQ (γ.withPh π') (1 : Qp).half.half s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗
        bootTok γ ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ P_out -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Htok, Hx, Hown, Hrt, Hmt, Hls, Htc, #Hidx, Hpin, Hswap⟩ HΦ
  iapply (hSBNC ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Htok Hx Hmt Hls Htc Hpin Hswap]
  · iframe Hpkg Hci Hown Hrt
  iintro Hnc
  imod Hswap $$ Hpin Hnc with ⟨Hnc, Hst, Hwr', Hclose⟩
  imod (ci_swap_bootR_E E_swap hE_swap γ s s' π' j γc
      iprop(|={E_swap, ⊤ \ ↑ciN}=> ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())
      x hk' hps' hok hle hp' Lk)
    $$ Hinv Htok Hx Hst Hmt Hwr' Hls Htc Hidx [HΦ Hclose] with ⟨%k0, Hk, Hkback⟩
  · iintro Hst' #Hreg' Hfs' Htok
    icases (applyThread_splitQ (γ.withPh π') s').1 $$ Hst' with ⟨HstQ, HcurQ⟩
    imod Hclose $$ HcurQ with Hpout
    imodintro
    iintro Hown Hrt
    iapply HΦ
    iframe HstQ Hreg' Hfs' Htok Hown Hrt Hpout
  imodintro
  iframe Hnc
  iexists k0
  iframe Hk
  iintro Hk0
  imod Hkback $$ Hk0 with Hres
  imod Hres with Hres
  imodintro; iexact Hres

set_option maxRecDepth 100000 in
/-- I-B, I-F, I-L. Proof of `bootstrapBackend.specFirstExistSel`. -/
theorem bootstrapBackend.wp_proofFirstExistSel
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specIn (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) rd)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirstExistSel (GF := GF) (hG := hG) E_swap rd := by
  intro _ _ cfg N cl Lk Ir Q Pr HkOk Fx mf D0 Qc0 Qo0 Qs0 Qo0Out Qs0Out xb hdd hcfg hN hdbo hQm hEx
  wp_start as ⟨#Hzlg, Hfg, #Hvoff, #Htp, ⟨%hpre, Hfx, HnewF, #HolL, HQ, Hlaw, #Hswap0⟩, HLB, HIr⟩
  wp_auto
  wp_apply (lc := 3) wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hEx $$ [$Hfupkg $Hfx] as %beE ⟨Hfx, %hbeE⟩
  (try wp_auto)
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  icases ghostVar_halves γmt0 _ $$ Hmt0 with ⟨Hmt0a, Hmt0b⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D0)) with ⟨%γck0, Hck0⟩
  imod (lsOwn_alloc (GF := GF) (uint.nat (W64 0))) with ⟨%γls0, Hls0, HlsP⟩
  imod (srvLockQ_alloc (GF := GF) (W64 0)) with ⟨%γq0, Hq0, -⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := rd) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmt0, γwr0, γpd0, (W64 0, W64 0), γmt0, γmt0, γmt0, none, γck0, γls0, γq0, γmt0, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HesPkg4 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HmS := bootstrapBackend.metaSnap.rowsAt hMS cl γ0 hγrd Lk $$ [$Hinv $HesPkg4]
  have hm0 : metaIs D0 π0.m0 := bkPreImage_metaIsSel hpre
  have hsv0 : mvcc.svKeyOk D0 := bkImage.svKeyOk_of_preImage hpre
  have hr0 : metaRaftTermOf D0 = π0.rk0 := bkPreImage_rkSel hpre
  ihave #Hpr0 : iprop(⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair (GF := GF) cl π0.m0.1 π0.m0.2) $$ []
  · ileft; ipureintro; rfl
  ihave Hcreate := snap_create (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γ0 π0 (bootP (storage.openLimit cfg)) D0
    (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir) (Q := Q) $$ HmS Hpr0 Hinv Hpd0 Hmt0a Hck0 HlateW HIr HQ
  ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hhooks := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γ0 π0 cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := Ir) (Q := Q)
    (hQ := hQm)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv]
  iunfold bootOpenLawRP at HolL
  imod HolL $$ %γ0 %π0 %gx %bh %cil %cfg.Logger' [] Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCI0 Htp Hinv Hhooks
    with ⟨%Hk, %hHk, #HhkR, #Hcert, #Hseed⟩
  · ipureintro; exact hm0
  -- Split `applyThread γ0` to lend `Hcu0` and deposit `Hwr0` into `mf γ0 π0`
  iunfold applyThread at Hst
  icases Hst with ⟨Hs0, Hcu0⟩
  iunfold curOwn at Hcu0
  wp_apply (hOB cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D0
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (fun γ => iprop(snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) D0 Ir Q γ ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γ (bootP (storage.openLimit cfg)) W
            (batchLockInv (γ0.withPh (futPhys π0 γ)) (metaTMR cl (futPhys π0 γ) γ (bootP (storage.openLimit cfg)) Ir' Q'))
            b (Pr (γ0.withPh (futPhys π0 γ))) -∗
          metaSlot γ (bootP (storage.openLimit cfg)) b -∗
          applyMetaAt (γ0.withPh (futPhys π0 γ)) γ (bootP (storage.openLimit cfg)) b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)))
      (mf γ0 π0) (Qc0 γ0 π0) (Qo0 γ0 π0)
      (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk) $$ [Hfx Hlc1 HnewF Hcu0 Hwr0 Hcreate Hfg Hq0 HlsP]
    as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfx Hlc1 HnewF Hcu0 Hwr0]
    · iapply HnewF $$ Hfx Hlc1 %γ0 %π0 Hinv Hcu0 Hwr0
    iunfold storage.openPreR
    iframe Hfg HhkR Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iintro %i0 %γ ⟨Hhk, Hhkc, Hbf⟩
    imod Hcert $$ %i0 %γ Hq0 with ⟨Hq0, Hic⟩
    ihave #HesPkg5 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAt hMS cl γ0 hγrd Lk (Pr (γ0.withPh (futPhys π0 γ))) $$ [$Hinv $HesPkg5]
    icases HmSP $$ %(futPhys π0 γ) %γ %(bootP (storage.openLimit cfg)) %D0 [] Hhk Hbf with ⟨Hhk, Hbf, HmW⟩
    · ipureintro; exact ⟨hciK, hm0, hr0, rfl, rfl, rfl⟩
    imod Hcreate $$ Hq0 %γ [Hhk Hhkc Hbf] with ⟨HW, HPk, HK, Hhl⟩
    · iframe Hhk Hhkc Hbf
    ihave HPr := Hseed $$ %γ [HlsP]
    · iExactEq HlsP; rfl
    imodintro
    iframe HW HPk Hic HPr Hhl
    try dsimp only
    iframe HK HmW
  (try wp_auto)
  iunfold backend.newPostKMIn at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ _ _ $$ HnBS
  icases HnK with ⟨HnK, HmetaN⟩
  iunfold snapOpenK at HnK
  icases HnK with ⟨HnCls, HnCk, -, %jf, %γcf, Htcf, #Hidxf⟩
  generalize hnb : (!beE) = nb
  ihave Hlaw0 := Hlaw $$ %γ0 %π0
  wp_join iprop("Hpath" ∷ storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      cfg.UnsafeNoFsync' (bootQoS beE (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
      (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
      "err" ∷ err_ptr ↦ GoInterface.nil)
    with [Hpath Hlaw0 err] as ⟨Hpath, err⟩
  · have hbe : beE = true := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbe
    iframe err
    have hq : bootQoS true (Qo0 γ0 π0) (Qs0 γ0 π0) = Qo0 γ0 π0 := by funext x; rfl
    rw [hq]
    iexact Hpath
  · have hbe : beE = false := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbe
    wp_apply (firstSel_wp_syncBackendDir_outL hSBD cfg hdd) $$ [$Hpkg $Hpath $Hlaw0] as Hpath
    (try wp_auto)
    wp_join_done
  -- `ci.SetBackend(be)` via `SetBackend.specNC` + `Hswap0`, leaving `applyThreadQ (γ0.withPh π') (1/4)`
  let π' := futPhys π0 γB
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  wp_apply (firstSel_wp_ci_swapBoot_au hSBNC E_swap hE_swap (srvCIP cl γ0.reg γ0.dn) γ0 cil
      ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, W64 0, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl
      ⟨by simp [ciEff, π', π0], by simp [ciEff, π', π0]⟩ (by simp [ciEff, hγm0, π', π0])
      (by first | rfl | simp [π', π0]) Lk
      iprop(storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          cfg.UnsafeNoFsync' (bootQoS beE (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
          (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
        ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState))
      (storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        cfg.UnsafeNoFsync' (bootQoS beE (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
        (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))
    $$ [Hown Hrt0 Hmt0b Hls' Htcf Hbtok HmtP Hpath Hs0] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0, Hpath⟩
  · iframe HisCI0 Hinv Hown Hrt0 Hls' Htcf Hidxf Hbtok HmtP Hpath Hs0
    isplitl [Hmt0b]; · iexact Hmt0b
    iintro ⟨Hp, Hs⟩
    iapply Hswap0 $$ %γ0 %π0 %γB %io %gx %Hk %beE Hinv Hp Hs
  (try wp_auto)
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  wp_apply (hBT γB (bootP (storage.openLimit cfg)) _ _ _ b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB γB (bootP (storage.openLimit cfg)) _ _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaN $$ HnB Hsl
  wp_apply (wp_ci_getAtQ (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) (γ0.withPh π')
      (1 : Qp).half.half cil γB (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, W64 0, W64 0, false⟩
      rfl (Lk := Lk) (M := bootTok γ0) (hM := lkMoveK_boot (γ0.withPh π') Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr
    · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
    ileft; ipureintro; intro _; simp [π', π0]
  imod boot_end (Rw := TRow.triv) γ0 (Lk := Lk) $$ Hinv Hbtok with #HbtEnd
  ihave #HbtEnd : bootEnded (GF := GF) (γ0.withPh π') $$ []
  · rw [show bootEnded (GF := GF) (γ0.withPh π') = bootEnded γ0 from rfl]; iexact HbtEnd
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded (γ0.withPh π') ⟨W64 0, W64 0, W64 0, false⟩ =
      ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ := by
    simp [stLoaded, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  wp_if_destruct
  · (try wp_auto)
    iunfold metaSlot at Hsl
    icases Hsl with ⟨HrdM, HoM⟩
    ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
    · iframe HnRd HrdM
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
      bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iexists _, γ0, π0, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
    iframe «$r0»
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, bootKB_P_eq γB b gx (storage.openLimit cfg),
        ⟨bkPreImage_metaIsSel hpre, bkPreImage_rkSel hpre,
        mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dgetSel hpre]; rfl), fun n _ => bkPreImage_lookupSel hpre n,
        bkPreImage_lookupSel hpre _⟩, hbeE⟩
    isplitr
    · ipureintro; exact hHk
    ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
      (W := fun _ => mvcc.api.mvccW gx)
      (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
      (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
      (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
      (Pk' := fun γB' => batchLockInv (γ0.withPh π')
        (metaTMR cl (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
      (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
    isplitl [Hst Happ Hown Hrt HwReg Hpath]
    · iunfold bootBackendRowsQ
      iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
      isplitr
      · ipureintro; rfl
      isplitr
      · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      isplitr
      · iexists cfg.Logger'; iexact Hbh
      isplitr
      · iintro Hsl
        iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
        iunfold applyMetaAt
        isplitr
        · ipureintro; exact Hbq
        isplitl [Hsl]
        · iExactEq Hsl; rfl
        iexact Hmeta
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
      isplitr
      · iexact HmS
      ipureintro
      exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
    isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk HwbL HoAB HnCk]
    · iunfold bootBackendNewM
      isplitr [HnCk]
      rotate_left
      · rw [bootKB_P_eq]
        iExactEq HnCk
        rfl
      iunfold backend.newPostKM
      rw [bootKB_P_eq]
      ihave HnRB : backend.rbOwn (GF := GF) γB (backend.rbData (bootP (storage.openLimit cfg)) D0) $$ [HnRB]
      · iunfold backend.rbOwn; iapply backend.rbOwnIn_part $$ HnRB
      iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
      iunfold bootLeft
      iframe HwbL HoAB
    iunfold backend.wbTok
    iframe Hwb2 Hlc2 Hlc3
  · -- `beExist`: `Size`, `SizeInUse`, `Validate` (using `bootMetaAt_gateQ`)
    ihave #HmSz := backend.metricsInv_of_isBackend γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b _ $$ HnB
    wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
    wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) _ b) $$ [$Hbpkg $HnB] as %s2 -
    (try wp_auto)
    wp_apply hI64 as %f1 -
    wp_apply hHB as %str1 -
    wp_apply hStr as %f2 -
    wp_apply hI64 as %f3 -
    wp_apply hHB as %str2 -
    wp_apply hStr as %f4 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl2 -
    wp_auto
    wp_apply hInfo
    · iexact Hzlg
    (try wp_auto)
    ihave #HinvA : inv applyN (consInv (GF := GF) (γ0.withPh π') TRow.triv Lk) $$ []
    · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
    ihave Hst : applyThreadQ (GF := GF) (γ0.withPh π') (1 : Qp).half.half
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ $$ [Hst]
    · iexact Hst
    ihave #HmV := bootMetaAt_gateQ (γ0.withPh π') (1 : Qp).half.half γB (bootP (storage.openLimit cfg)) b _
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
    · iunfold bootMetaAt
      isplitr
      · ipureintro; first | rfl | exact Hbq
      iexact Hmeta
    iunfold isMetaBackend at HmV
    icases HmV with ⟨%bi, %Hbi, #HRTx⟩
    cases Hbi
    wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
    wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γ0.withPh π').m0)
        iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
          applyThreadQ (γ0.withPh π') (1 : Qp).half.half ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩))
      $$ [$Hschpkg $Hzlg $Hrtx $Hsl $Hst] as %ev ⟨Hsl, Hst⟩
    · iapply pureMeta_viewOpen
    (try wp_auto)
    cases ev with
    | ok ei =>
      (try wp_auto)
      wp_apply hZE as %fe -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl3 -
      wp_auto
      wp_apply hErr
      · iexact Hzlg
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
        (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
      wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        iprop(True) _ _ b iprop(True) iprop(True) ((mf γ0 π0).at io).tagOf) $$ [Hop1] as %ec2 -
      · iframe HnBS HnSC Hop1 Hcr2
      (try wp_auto)
      iapply HΦ
      ileft
      ipureintro
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · first | exact hbeE.2 rfl | exact hbeE.2 Hif | (cases beE <;> simp_all)
    | nil =>
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨HrdM, HoM⟩
      ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
      · iframe HnRd HrdM
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
        bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iexists _, γ0, π0, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
      iframe «$r0»
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, bootKB_P_eq γB b gx (storage.openLimit cfg),
          ⟨bkPreImage_metaIsSel hpre, bkPreImage_rkSel hpre,
          mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dgetSel hpre]; rfl), fun n _ => bkPreImage_lookupSel hpre n,
          bkPreImage_lookupSel hpre _⟩, hbeE⟩
      isplitr
      · ipureintro; exact hHk
      ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
        (W := fun _ => mvcc.api.mvccW gx)
        (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
        (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
        (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
        (Pk' := fun γB' => batchLockInv (γ0.withPh π')
          (metaTMR cl (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
      isplitl [Hst Happ Hown Hrt HwReg Hpath]
      · iunfold bootBackendRowsQ
        iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
        isplitr
        · ipureintro; rfl
        isplitr
        · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
        isplitr
        · iexists cfg.Logger'; iexact Hbh
        isplitr
        · iintro Hsl
          iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
          iunfold applyMetaAt
          isplitr
          · ipureintro; exact Hbq
          isplitl [Hsl]
          · iExactEq Hsl; rfl
          iexact Hmeta
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
        isplitr
        · iexact HmS
        ipureintro
        exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
      isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk HwbL HoAB HnCk]
      · iunfold bootBackendNewM
        isplitr [HnCk]
        rotate_left
        · rw [bootKB_P_eq]
          iExactEq HnCk
          rfl
        iunfold backend.newPostKM
        rw [bootKB_P_eq]
        ihave HnRB : backend.rbOwn (GF := GF) γB (backend.rbData (bootP (storage.openLimit cfg)) D0) $$ [HnRB]
        · iunfold backend.rbOwn; iapply backend.rbOwnIn_part $$ HnRB
        iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
        iunfold bootLeft
        iframe HwbL HoAB
      iunfold backend.wbTok
      iframe Hwb2 Hlc2 Hlc3

set_option maxRecDepth 100000 in
/-- Guarded twin of `bootstrapBackend.wp_proofFirstExistSel` proving `bootstrapBackend.specFirstExistSelG`. -/
theorem bootstrapBackend.wp_proofFirstExistSelG
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.specG (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specInG (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.specG (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.specG (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAtG (GF := GF) rd)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.specG (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.specG (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirstExistSelG (GF := GF) (hG := hG) E_swap rd := by
  intro _ _ R G_f cfg N cl Lk Ir Q Pr HkOk Fx mf D0 Qc0 Qo0 Qs0 Qo0Out Qs0Out xb hdd hcfg hN hdbo hQm hEx
  wp_start as ⟨#Hzlg, Hfg, #Hvoff, #Htp, ⟨%hpre, Hfx, HnewF, #HolL, #HcmG, HQ, Hlaw, #Hswap0⟩, HLB, HIr⟩
  wp_auto
  wp_apply (lc := 3) wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hEx $$ [$Hfupkg $Hfx] as %beE ⟨Hfx, %hbeE⟩
  (try wp_auto)
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH R cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  icases ghostVar_halves γmt0 _ $$ Hmt0 with ⟨Hmt0a, Hmt0b⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D0)) with ⟨%γck0, Hck0⟩
  imod (lsOwn_alloc (GF := GF) (uint.nat (W64 0))) with ⟨%γls0, Hls0, HlsP⟩
  imod (srvLockQ_alloc (GF := GF) (W64 0)) with ⟨%γq0, Hq0, -⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := rd) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmt0, γwr0, γpd0, (W64 0, W64 0), γmt0, γmt0, γmt0, none, γck0, γls0, γq0, γmt0, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HesPkg4 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HmS := bootstrapBackend.metaSnap.rowsAt (bootstrapBackend.metaSnap.lawAt_of_lawAtG hMS) cl γ0 hγrd Lk $$ [$Hinv $HesPkg4]
  have hm0 : metaIs D0 π0.m0 := bkPreImage_metaIsSel hpre
  have hsv0 : mvcc.svKeyOk D0 := bkImage.svKeyOk_of_preImage hpre
  have hr0 : metaRaftTermOf D0 = π0.rk0 := bkPreImage_rkSel hpre
  ihave #Hpr0 : iprop(⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair (GF := GF) cl π0.m0.1 π0.m0.2) $$ []
  · ileft; ipureintro; rfl
  ihave Hcreate := snap_create (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γ0 π0 (bootP (storage.openLimit cfg)) D0
    (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir) (Q := Q) $$ HmS Hpr0 Hinv Hpd0 Hmt0a Hck0 HlateW HIr HQ
  ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootOpenLawRPG at HolL
  imod HolL $$ %γ0 %π0 %gx %bh %cil %cfg.Logger' [] Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCI0 Htp Hinv
    with ⟨%Hk, %hHk, #HhkR, #Hcert, #Hseed⟩
  · ipureintro; exact hm0
  iunfold applyThread at Hst
  icases Hst with ⟨Hs0, Hcu0⟩
  iunfold curOwn at Hcu0
  wp_apply (hOB (G_f γ0 π0) cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D0
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (fun γ => iprop(snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) D0 Ir Q γ ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackendG (G_f γ0 π0 γ) γ (bootP (storage.openLimit cfg)) W
            (batchLockInv (γ0.withPh (futPhys π0 γ)) (metaTMR cl (futPhys π0 γ) γ (bootP (storage.openLimit cfg)) Ir' Q'))
            b (Pr (γ0.withPh (futPhys π0 γ))) -∗
          metaSlot γ (bootP (storage.openLimit cfg)) b -∗
          applyMetaAt (γ0.withPh (futPhys π0 γ)) γ (bootP (storage.openLimit cfg)) b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)))
      (mf γ0 π0) (Qc0 γ0 π0) (Qo0 γ0 π0)
      (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk) $$ [Hfx Hlc1 HnewF Hcu0 Hwr0 Hcreate Hfg Hq0 HlsP]
    as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfx Hlc1 HnewF Hcu0 Hwr0]
    · iapply HnewF $$ Hfx Hlc1 %γ0 %π0 Hinv Hcu0 Hwr0
    iunfold storage.openPreRG
    iframe Hfg HhkR Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iintro %i0 %γ ⟨Hhk, Hhkc, Hbf⟩
    imod Hcert $$ %i0 %γ Hq0 with ⟨Hq0, Hic⟩
    ihave #HesPkg5 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAtG hMS cl γ0 hγrd Lk (Pr (γ0.withPh (futPhys π0 γ))) $$ [$Hinv $HesPkg5]
    icases HmSP $$ %(futPhys π0 γ) %γ %(bootP (storage.openLimit cfg)) %D0 [] Hhk Hbf with ⟨Hhk, Hbf, HmW⟩
    · ipureintro; exact ⟨hciK, hm0, hr0, rfl, rfl, rfl⟩
    imod Hcreate $$ Hq0 %γ [Hhk Hhkc Hbf] with ⟨HW, HPk, HK, Hhl⟩
    · iframe Hhk Hhkc Hbf
    icases Hseed $$ %γ [HlsP] with ⟨HPr, HG⟩
    · iExactEq HlsP; rfl
    imodintro
    iframe HW HPk Hic HPr HG Hhl
    try dsimp only
    iframe HK
    iintro %Ir' %Q' %W %b' Hb Hsl
    iapply HmW $$ %(G_f γ0 π0 γ) %Ir' %Q' %W %b' Hb Hsl
  (try wp_auto)
  iunfold backend.newPostKMGIn at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnB := backend.isBackendSG_isBackendG (G_f γ0 π0 γB) _ _ _ _ _ _ _ _ $$ HnBS
  icases HnK with ⟨HnK, HmetaN⟩
  iunfold snapOpenK at HnK
  icases HnK with ⟨HnCls, HnCk, -, %jf, %γcf, Htcf, #Hidxf⟩
  generalize hnb : (!beE) = nb
  ihave Hlaw0 := Hlaw $$ %γ0 %π0
  wp_join iprop("Hpath" ∷ storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      cfg.UnsafeNoFsync' (bootQoS beE (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
      (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
      "err" ∷ err_ptr ↦ GoInterface.nil)
    with [Hpath Hlaw0 err] as ⟨Hpath, err⟩
  · have hbe : beE = true := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbe
    iframe err
    have hq : bootQoS true (Qo0 γ0 π0) (Qs0 γ0 π0) = Qo0 γ0 π0 := by funext x; rfl
    rw [hq]
    iexact Hpath
  · have hbe : beE = false := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbe
    wp_apply (firstSel_wp_syncBackendDir_outL hSBD cfg hdd) $$ [$Hpkg $Hpath $Hlaw0] as Hpath
    (try wp_auto)
    wp_join_done
  let π' := futPhys π0 γB
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  wp_apply (firstSel_wp_ci_swapBoot_au hSBNC E_swap hE_swap (srvCIP cl γ0.reg γ0.dn) γ0 cil
      ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, W64 0, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl
      ⟨by simp [ciEff, π', π0], by simp [ciEff, π', π0]⟩ (by simp [ciEff, hγm0, π', π0])
      (by first | rfl | simp [π', π0]) Lk
      iprop(storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          cfg.UnsafeNoFsync' (bootQoS beE (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
          (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
        ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState))
      (storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        cfg.UnsafeNoFsync' (bootQoS beE (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
        (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))
    $$ [Hown Hrt0 Hmt0b Hls' Htcf Hbtok HmtP Hpath Hs0] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0, Hpath⟩
  · iframe HisCI0 Hinv Hown Hrt0 Hls' Htcf Hidxf Hbtok HmtP Hpath Hs0
    isplitl [Hmt0b]; · iexact Hmt0b
    iintro ⟨Hp, Hs⟩
    iapply Hswap0 $$ %γ0 %π0 %γB %io %gx %Hk %beE Hinv Hp Hs
  (try wp_auto)
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  wp_apply (hBT (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) _ _ _ b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) _ _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · isplitl [Hwb1]
    · iunfold backend.wbTok; iexact Hwb1
    · iintro !> %st Hg; iapply HcmG $$ %γ0 %π0 %γB %st Hg
  (try wp_auto)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaN $$ HnB Hsl
  wp_apply (wp_ci_getAtQ (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) (γ0.withPh π')
      (1 : Qp).half.half cil γB (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, W64 0, W64 0, false⟩
      rfl (Lk := Lk) (M := bootTok γ0) (hM := lkMoveK_boot (γ0.withPh π') Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr
    · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
    ileft; ipureintro; intro _; simp [π', π0]
  imod boot_end (Rw := TRow.triv) γ0 (Lk := Lk) $$ Hinv Hbtok with #HbtEnd
  ihave #HbtEnd : bootEnded (GF := GF) (γ0.withPh π') $$ []
  · rw [show bootEnded (GF := GF) (γ0.withPh π') = bootEnded γ0 from rfl]; iexact HbtEnd
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded (γ0.withPh π') ⟨W64 0, W64 0, W64 0, false⟩ =
      ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ := by
    simp [stLoaded, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  wp_if_destruct
  · (try wp_auto)
    iunfold metaSlot at Hsl
    icases Hsl with ⟨HrdM, HoM⟩
    ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
    · iframe HnRd HrdM
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
      bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iexists _, γ0, π0, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
    iframe «$r0»
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, bootKB_P_eq γB b gx (storage.openLimit cfg),
        ⟨bkPreImage_metaIsSel hpre, bkPreImage_rkSel hpre,
        mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dgetSel hpre]; rfl), fun n _ => bkPreImage_lookupSel hpre n,
        bkPreImage_lookupSel hpre _⟩, hbeE⟩
    isplitr
    · ipureintro; exact hHk
    ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
      (W := fun _ => mvcc.api.mvccW gx)
      (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
      (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
      (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
      (Pk' := fun γB' => batchLockInv (γ0.withPh π')
        (metaTMR cl (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
      (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
    isplitl [Hst Happ Hown Hrt HwReg Hpath]
    · iunfold bootBackendRowsQG
      iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
      isplitr
      · ipureintro; rfl
      isplitr
      · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      isplitr
      · iexists cfg.Logger'; iexact Hbh
      isplitr
      · iintro Hsl
        iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
        iunfold applyMetaAt
        isplitr
        · ipureintro; exact Hbq
        isplitl [Hsl]
        · iExactEq Hsl; rfl
        iexact Hmeta
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
      isplitr
      · iexact HmS
      ipureintro
      exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
    isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk HwbL HoAB HnCk]
    · iunfold bootBackendNewMG
      isplitr [HnCk]
      rotate_left
      · rw [bootKB_P_eq]
        iExactEq HnCk
        rfl
      iunfold backend.newPostKMG
      rw [bootKB_P_eq]
      ihave HnRB : backend.rbOwn (GF := GF) γB (backend.rbData (bootP (storage.openLimit cfg)) D0) $$ [HnRB]
      · iunfold backend.rbOwn; iapply backend.rbOwnIn_part $$ HnRB
      iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
      iunfold bootLeft
      iframe HwbL HoAB
    iunfold backend.wbTok
    iframe Hwb2 Hlc2 Hlc3
  · ihave #HmSz := backend.metricsInv_of_isBackendG (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg))
      (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b _ $$ HnB
    wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
    wp_apply (hSIU (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) _ b) $$ [$Hbpkg $HnB] as %s2 -
    (try wp_auto)
    wp_apply hI64 as %f1 -
    wp_apply hHB as %str1 -
    wp_apply hStr as %f2 -
    wp_apply hI64 as %f3 -
    wp_apply hHB as %str2 -
    wp_apply hStr as %f4 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl2 -
    wp_auto
    wp_apply hInfo
    · iexact Hzlg
    (try wp_auto)
    ihave #HinvA : inv applyN (consInv (GF := GF) (γ0.withPh π') TRow.triv Lk) $$ []
    · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
    ihave Hst : applyThreadQ (GF := GF) (γ0.withPh π') (1 : Qp).half.half
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ $$ [Hst]
    · iexact Hst
    ihave #HmV := bootMetaAt_gateQ (γ0.withPh π') (1 : Qp).half.half γB (bootP (storage.openLimit cfg)) b _
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
    · iunfold bootMetaAt
      isplitr
      · ipureintro; first | rfl | exact Hbq
      iexact Hmeta
    iunfold isMetaBackend at HmV
    icases HmV with ⟨%bi, %Hbi, #HRTx⟩
    cases Hbi
    wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
    wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γ0.withPh π').m0)
        iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
          applyThreadQ (γ0.withPh π') (1 : Qp).half.half ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩))
      $$ [$Hschpkg $Hzlg $Hrtx $Hsl $Hst] as %ev ⟨Hsl, Hst⟩
    · iapply pureMeta_viewOpen
    (try wp_auto)
    cases ev with
    | ok ei =>
      (try wp_auto)
      wp_apply hZE as %fe -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl3 -
      wp_auto
      wp_apply hErr
      · iexact Hzlg
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      ihave #Hcr2 := backend.commitReq_trueG (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg))
        (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
      wp_apply (hClose (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        iprop(True) _ _ b iprop(True) iprop(True) ((mf γ0 π0).at io).tagOf) $$ [Hop1] as %ec2 -
      · iframe HnBS HnSC Hop1 Hcr2
      (try wp_auto)
      iapply HΦ
      ileft
      ipureintro
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · first | exact hbeE.2 rfl | exact hbeE.2 Hif | (cases beE <;> simp_all)
    | nil =>
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨HrdM, HoM⟩
      ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
      · iframe HnRd HrdM
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
        bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iexists _, γ0, π0, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
      iframe «$r0»
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, bootKB_P_eq γB b gx (storage.openLimit cfg),
          ⟨bkPreImage_metaIsSel hpre, bkPreImage_rkSel hpre,
          mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dgetSel hpre]; rfl), fun n _ => bkPreImage_lookupSel hpre n,
          bkPreImage_lookupSel hpre _⟩, hbeE⟩
      isplitr
      · ipureintro; exact hHk
      ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
        (W := fun _ => mvcc.api.mvccW gx)
        (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
        (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
        (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
        (Pk' := fun γB' => batchLockInv (γ0.withPh π')
          (metaTMR cl (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
      isplitl [Hst Happ Hown Hrt HwReg Hpath]
      · iunfold bootBackendRowsQG
        iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
        isplitr
        · ipureintro; rfl
        isplitr
        · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
        isplitr
        · iexists cfg.Logger'; iexact Hbh
        isplitr
        · iintro Hsl
          iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
          iunfold applyMetaAt
          isplitr
          · ipureintro; exact Hbq
          isplitl [Hsl]
          · iExactEq Hsl; rfl
          iexact Hmeta
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
        isplitr
        · iexact HmS
        ipureintro
        exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
      isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk HwbL HoAB HnCk]
      · iunfold bootBackendNewMG
        isplitr [HnCk]
        rotate_left
        · rw [bootKB_P_eq]
          iExactEq HnCk
          rfl
        iunfold backend.newPostKMG
        rw [bootKB_P_eq]
        ihave HnRB : backend.rbOwn (GF := GF) γB (backend.rbData (bootP (storage.openLimit cfg)) D0) $$ [HnRB]
        · iunfold backend.rbOwn; iapply backend.rbOwnIn_part $$ HnRB
        iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
        iunfold bootLeft
        iframe HwbL HoAB
      iunfold backend.wbTok
      iframe Hwb2 Hlc2 Hlc3

set_option maxRecDepth 100000 in
/-- Guarded TM/CP/gBoot-parameterized twin of `bootstrapBackend.wp_proofFirstExistSelG` proving
`bootstrapBackend.specFirstExistSelGTM`: allocates `bootCursor gBoot 0` at the existing CI allocation,
runs `NewConsistentIndex` at `CP gBoot greg gdn`, keeps the actual zero/load `wp_ci_getAtQ` case,
and seals `bootSeal gBoot (W64 0)` at `finish_cursor`. -/
theorem bootstrapBackend.wp_proofFirstExistSelGTM
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.specG (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specInG (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.specG (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.specG (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) rd)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.specG (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.specG (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirstExistSelGTM (GF := GF) (hG := hG) E_swap rd := by
  intro _ _ R G_f cfg N cl CP TM Lk Ir Q Pr HkOk Fx mf D0 Qc0 Qo0 Qs0 Qo0Out Qs0Out xb hdd hcfg hN hdbo hQm hEx
  wp_start as ⟨#Hzlg, Hfg, #Hvoff, #Htp, ⟨%hpre, Hfx, HnewF, HcrLaw, #HolL, #HcmG, HQ, Hlaw, #Hswap0⟩, HLB, HIr⟩
  wp_auto
  wp_apply (lc := 3) wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hEx $$ [$Hfupkg $Hfx] as %beE ⟨Hfx, %hbeE⟩
  (try wp_auto)
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (begin_cursor (GF := GF)) with ⟨%gBoot, Hcur⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  wp_apply (hNCI GoInterface.nil (CP gBoot greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH R cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  icases ghostVar_halves γmt0 _ $$ Hmt0 with ⟨Hmt0a, Hmt0b⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D0)) with ⟨%γck0, Hck0⟩
  imod (lsOwn_alloc (GF := GF) (uint.nat (W64 0))) with ⟨%γls0, Hls0, HlsP⟩
  imod (srvLockQ_alloc (GF := GF) (W64 0)) with ⟨%γq0, Hq0, -⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := rd) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmt0, γwr0, γpd0, (W64 0, W64 0), γmt0, γmt0, γmt0, none, γck0, γls0, γq0, γmt0, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HesPkg4 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HmS_TM := bootstrapBackend.metaSnap.rowsAt_TM (bootstrapBackend.metaSnap.lawAt_TM_of_lawAtG_TM hMS) TM γ0 hγrd Lk $$ [$Hinv $HesPkg4]
  ihave #HmSAll : iprop(□ ∀ TM' : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF,
      srvMetaSnap cl γ0 TM') $$ []
  · iintro !> %TM'
    iunfold srvMetaSnap
    iapply (bootstrapBackend.metaSnap.rowsAt_TM (bootstrapBackend.metaSnap.lawAt_TM_of_lawAtG_TM hMS) TM' γ0 hγrd Lk)
    iframe Hinv HesPkg4
  have hm0 : metaIs D0 π0.m0 := bkPreImage_metaIsSel hpre
  have hsv0 : mvcc.svKeyOk D0 := bkImage.svKeyOk_of_preImage hpre
  have hr0 : metaRaftTermOf D0 = π0.rk0 := bkPreImage_rkSel hpre
  ihave #Hpr0 : iprop(⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair (GF := GF) cl π0.m0.1 π0.m0.2) $$ []
  · ileft; ipureintro; rfl
  ihave Hcreate := HcrLaw $$ %γ0 %π0 %gx [] HmS_TM Hpr0 Hinv Hpd0 Hmt0a Hck0 HlateW HIr HQ
  · ipureintro; exact ⟨rfl, rfl, by rw [hγci]⟩
  ihave #HisCI0 : isCI cil γ0.ci (CP gBoot γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootOpenLawRPGTM at HolL
  imod HolL $$ %gBoot %γ0 %π0 %gx %bh %cil %cfg.Logger' [] Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCI0 Htp Hinv
    with ⟨%Hk, %hHk, #HhkR, #Hcert, #Hseed⟩
  · ipureintro; exact hm0
  iunfold applyThread at Hst
  icases Hst with ⟨Hs0, Hcu0⟩
  iunfold curOwn at Hcu0
  wp_apply (hOB (G_f γ0 π0) cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D0
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (fun γ => iprop(snapOpenKR_TM TM γ0 π0 (bootP (storage.openLimit cfg)) D0 Ir Q (fun _ _ => iprop(True)) γ ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackendG (G_f γ0 π0 γ) γ (bootP (storage.openLimit cfg)) W
            (batchLockInv (γ0.withPh (futPhys π0 γ)) (TM (futPhys π0 γ) γ (bootP (storage.openLimit cfg)) Ir' Q'))
            b (Pr (γ0.withPh (futPhys π0 γ))) -∗
          metaSlot γ (bootP (storage.openLimit cfg)) b -∗
          applyMetaAt (γ0.withPh (futPhys π0 γ)) γ (bootP (storage.openLimit cfg)) b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)))
      (mf γ0 π0) (Qc0 γ0 π0) (Qo0 γ0 π0)
      (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk) $$ [Hfx Hlc1 HnewF Hcu0 Hwr0 Hcreate Hfg Hq0 HlsP]
    as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfx Hlc1 HnewF Hcu0 Hwr0]
    · iapply HnewF $$ Hfx Hlc1 %γ0 %π0 Hinv Hcu0 Hwr0
    iunfold storage.openPreRG
    iframe Hfg HhkR Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iintro %i0 %γ ⟨Hhk, Hhkc, Hbf⟩
    imod Hcert $$ %i0 %γ Hq0 with ⟨Hq0, Hic⟩
    ihave #HesPkg5 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAtG_TM hMS TM γ0 hγrd Lk (Pr (γ0.withPh (futPhys π0 γ))) $$ [$Hinv $HesPkg5]
    icases HmSP $$ %(futPhys π0 γ) %γ %(bootP (storage.openLimit cfg)) %D0 [] Hhk Hbf with ⟨Hhk, Hbf, HmW⟩
    · ipureintro; exact ⟨hciK, hm0, hr0, rfl, rfl, rfl⟩
    imod Hcreate $$ Hq0 %γ [Hhk Hhkc Hbf] with ⟨HW, HPk, HK, Hhl⟩
    · iframe Hhk Hhkc Hbf
    icases Hseed $$ %γ [HlsP] with ⟨HPr, HG⟩
    · iExactEq HlsP; rfl
    imodintro
    iframe HW HPk Hic HPr HG Hhl
    try dsimp only
    iframe HK
    iintro %Ir' %Q' %W %b' Hb Hsl
    iapply HmW $$ %(G_f γ0 π0 γ) %Ir' %Q' %W %b' Hb Hsl
  (try wp_auto)
  iunfold backend.newPostKMGIn at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnB := backend.isBackendSG_isBackendG (G_f γ0 π0 γB) _ _ _ _ _ _ _ _ $$ HnBS
  icases HnK with ⟨HnK, HmetaN⟩
  iunfold snapOpenKR_TM at HnK
  icases HnK with ⟨HnCls, HnCk, -, %jf, %γcf, Htcf, #Hidxf⟩
  generalize hnb : (!beE) = nb
  ihave Hlaw0 := Hlaw $$ %γ0 %π0
  wp_join iprop("Hpath" ∷ storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      cfg.UnsafeNoFsync' (bootQoS beE (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
      (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
      "err" ∷ err_ptr ↦ GoInterface.nil)
    with [Hpath Hlaw0 err] as ⟨Hpath, err⟩
  · have hbe : beE = true := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbe
    iframe err
    have hq : bootQoS true (Qo0 γ0 π0) (Qs0 γ0 π0) = Qo0 γ0 π0 := by funext x; rfl
    rw [hq]
    iexact Hpath
  · have hbe : beE = false := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbe
    wp_apply (firstSel_wp_syncBackendDir_outL hSBD cfg hdd) $$ [$Hpkg $Hpath $Hlaw0] as Hpath
    (try wp_auto)
    wp_join_done
  let π' := futPhys π0 γB
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  wp_apply (firstSel_wp_ci_swapBoot_au hSBNC E_swap hE_swap (CP gBoot γ0.reg γ0.dn) γ0 cil
      ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, W64 0, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl
      ⟨by simp [ciEff, π', π0], by simp [ciEff, π', π0]⟩ (by simp [ciEff, hγm0, π', π0])
      (by first | rfl | simp [π', π0]) Lk
      iprop(storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          cfg.UnsafeNoFsync' (bootQoS beE (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
          (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
        ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState))
      (storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        cfg.UnsafeNoFsync' (bootQoS beE (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
        (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))
    $$ [Hown Hrt0 Hmt0b Hls' Htcf Hbtok HmtP Hpath Hs0] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0, Hpath⟩
  · iframe HisCI0 Hinv Hown Hrt0 Hls' Htcf Hidxf Hbtok HmtP Hpath Hs0
    isplitl [Hmt0b]; · iexact Hmt0b
    iintro ⟨Hp, Hs⟩
    iapply Hswap0 $$ %γ0 %π0 %γB %io %gx %Hk %beE Hinv Hp Hs
  (try wp_auto)
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  wp_apply (hBT (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) _ _ _ b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) _ _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · isplitl [Hwb1]
    · iunfold backend.wbTok; iexact Hwb1
    · iintro !> %st Hg; iapply HcmG $$ %γ0 %π0 %γB %st Hg
  (try wp_auto)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaN $$ HnB Hsl
  -- Actual zero/load case at `CP gBoot γ0.reg γ0.dn`: `π'.m0.1 = 0`, no `latePublished` or `srvRtCert` needed
  wp_apply (wp_ci_getAtQ (Rw := TRow.triv) hCIg (CP gBoot γ0.reg γ0.dn) (γ0.withPh π')
      (1 : Qp).half.half cil γB (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, W64 0, W64 0, false⟩
      rfl (Lk := Lk) (M := bootTok γ0) (hM := lkMoveK_boot (γ0.withPh π') Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr
    · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
    ileft; ipureintro; intro _; simp [π', π0]
  -- Seal `bootCursor gBoot 0` at `boot_end`, producing `bootSeal gBoot (W64 0)`
  imod finish_cursor γ0 Lk gBoot $$ Hinv Hbtok [Hcur] with ⟨#HbtEnd, #Hseal⟩
  · rw [hγm0]; iexact Hcur
  ihave #Hseal0 : bootSeal (GF := GF) gBoot (W64 0) $$ []
  · iExactEq Hseal; rw [hγm0]
  ihave #HbtEnd : bootEnded (GF := GF) (γ0.withPh π') $$ []
  · rw [show bootEnded (GF := GF) (γ0.withPh π') = bootEnded γ0 from rfl]; iexact HbtEnd
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded (γ0.withPh π') ⟨W64 0, W64 0, W64 0, false⟩ =
      ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ := by
    simp [stLoaded, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  wp_if_destruct
  · (try wp_auto)
    iunfold metaSlot at Hsl
    icases Hsl with ⟨HrdM, HoM⟩
    ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
    · iframe HnRd HrdM
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
      bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iexists gBoot, _, γ0, π0, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
    iframe «$r0» Hseal0
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, bootKB_P_eq γB b gx (storage.openLimit cfg),
        ⟨bkPreImage_metaIsSel hpre, bkPreImage_rkSel hpre,
        mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dgetSel hpre]; rfl), fun n _ => bkPreImage_lookupSel hpre n,
        bkPreImage_lookupSel hpre _⟩, hbeE⟩
    isplitr
    · ipureintro; exact hHk
    ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
      (W := fun _ => mvcc.api.mvccW gx)
      (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
      (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
      (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
      (Pk' := fun γB' => batchLockInv (γ0.withPh π')
        (TM (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
      (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
    isplitl [Hst Happ Hown Hrt HwReg Hpath]
    · iunfold bootBackendRowsQGTM
      iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
      isplitr
      · ipureintro; rfl
      isplitr
      · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      isplitr
      · iexists cfg.Logger'; iexact Hbh
      isplitr
      · iintro Hsl
        iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
        iunfold applyMetaAt
        isplitr
        · ipureintro; exact Hbq
        isplitl [Hsl]
        · iExactEq Hsl; rfl
        iexact Hmeta
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
      isplitr
      · imodintro; iintro %TM'; iunfold srvMetaSnap; ihave #H := HmSAll $$ %TM'; iunfold srvMetaSnap at H; iExactEq H; rfl
      ipureintro
      exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
    isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk HwbL HoAB HnCk]
    · iunfold bootBackendNewMGTM
      isplitr [HnCk]
      rotate_left
      · rw [bootKB_P_eq]
        iExactEq HnCk
        rfl
      iunfold backend.newPostKMG
      rw [bootKB_P_eq]
      ihave HnRB : backend.rbOwn (GF := GF) γB (backend.rbData (bootP (storage.openLimit cfg)) D0) $$ [HnRB]
      · iunfold backend.rbOwn; iapply backend.rbOwnIn_part $$ HnRB
      iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
      iunfold bootLeft
      iframe HwbL HoAB
    iunfold backend.wbTok
    iframe Hwb2 Hlc2 Hlc3
  · ihave #HmSz := backend.metricsInv_of_isBackendG (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg))
      (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b _ $$ HnB
    wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
    wp_apply (hSIU (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) _ b) $$ [$Hbpkg $HnB] as %s2 -
    (try wp_auto)
    wp_apply hI64 as %f1 -
    wp_apply hHB as %str1 -
    wp_apply hStr as %f2 -
    wp_apply hI64 as %f3 -
    wp_apply hHB as %str2 -
    wp_apply hStr as %f4 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl2 -
    wp_auto
    wp_apply hInfo
    · iexact Hzlg
    (try wp_auto)
    ihave #HinvA : inv applyN (consInv (GF := GF) (γ0.withPh π') TRow.triv Lk) $$ []
    · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
    ihave Hst : applyThreadQ (GF := GF) (γ0.withPh π') (1 : Qp).half.half
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ $$ [Hst]
    · iexact Hst
    ihave #HmV := bootMetaAt_gateQ (γ0.withPh π') (1 : Qp).half.half γB (bootP (storage.openLimit cfg)) b _
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
    · iunfold bootMetaAt
      isplitr
      · ipureintro; first | rfl | exact Hbq
      iexact Hmeta
    iunfold isMetaBackend at HmV
    icases HmV with ⟨%bi, %Hbi, #HRTx⟩
    cases Hbi
    wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
    wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γ0.withPh π').m0)
        iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
          applyThreadQ (γ0.withPh π') (1 : Qp).half.half ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩))
      $$ [$Hschpkg $Hzlg $Hrtx $Hsl $Hst] as %ev ⟨Hsl, Hst⟩
    · iapply pureMeta_viewOpen
    (try wp_auto)
    cases ev with
    | ok ei =>
      (try wp_auto)
      wp_apply hZE as %fe -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl3 -
      wp_auto
      wp_apply hErr
      · iexact Hzlg
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      ihave #Hcr2 := backend.commitReq_trueG (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg))
        (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
      wp_apply (hClose (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        iprop(True) _ _ b iprop(True) iprop(True) ((mf γ0 π0).at io).tagOf) $$ [Hop1] as %ec2 -
      · iframe HnBS HnSC Hop1 Hcr2
      (try wp_auto)
      iapply HΦ
      ileft
      ipureintro
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · first | exact hbeE.2 rfl | exact hbeE.2 Hif | (cases beE <;> simp_all)
    | nil =>
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨HrdM, HoM⟩
      ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
      · iframe HnRd HrdM
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
        bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iexists gBoot, _, γ0, π0, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
      iframe «$r0» Hseal0
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, bootKB_P_eq γB b gx (storage.openLimit cfg),
          ⟨bkPreImage_metaIsSel hpre, bkPreImage_rkSel hpre,
          mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dgetSel hpre]; rfl), fun n _ => bkPreImage_lookupSel hpre n,
          bkPreImage_lookupSel hpre _⟩, hbeE⟩
      isplitr
      · ipureintro; exact hHk
      ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
        (W := fun _ => mvcc.api.mvccW gx)
        (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
        (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
        (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
        (Pk' := fun γB' => batchLockInv (γ0.withPh π')
          (TM (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
      isplitl [Hst Happ Hown Hrt HwReg Hpath]
      · iunfold bootBackendRowsQGTM
        iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
        isplitr
        · ipureintro; rfl
        isplitr
        · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
        isplitr
        · iexists cfg.Logger'; iexact Hbh
        isplitr
        · iintro Hsl
          iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
          iunfold applyMetaAt
          isplitr
          · ipureintro; exact Hbq
          isplitl [Hsl]
          · iExactEq Hsl; rfl
          iexact Hmeta
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
        isplitr
        · imodintro; iintro %TM'; iunfold srvMetaSnap; ihave #H := HmSAll $$ %TM'; iunfold srvMetaSnap at H; iExactEq H; rfl
        ipureintro
        exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
      isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk HwbL HoAB HnCk]
      · iunfold bootBackendNewMGTM
        isplitr [HnCk]
        rotate_left
        · rw [bootKB_P_eq]
          iExactEq HnCk
          rfl
        iunfold backend.newPostKMG
        rw [bootKB_P_eq]
        ihave HnRB : backend.rbOwn (GF := GF) γB (backend.rbData (bootP (storage.openLimit cfg)) D0) $$ [HnRB]
        · iunfold backend.rbOwn; iapply backend.rbOwnIn_part $$ HnRB
        iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
        iunfold bootLeft
        iframe HwbL HoAB
      iunfold backend.wbTok
      iframe Hwb2 Hlc2 Hlc3

end proofFirstExistSel

end EtcdGrove
end Perennial
