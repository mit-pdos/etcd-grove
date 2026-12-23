/- Specialize storage.OpenBackend to the single-voter restart. The
constructor returns the observer with its other client resources. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotRestartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCallerLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode Fs backend storage mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist.Skel

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The same parameters are used at boot and at registration. The live
store enables compaction and records the address returned by New. -/
theorem withMembers_boot (hcommit : mvccImage_commit.law (GF := GF))
    (gx : GName) (lim id : w64) (γr : ReadNames) (k0 : Nat) (ls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Pk Pkh K : BNames → IProp GF) (Hk : BNames → Data → IProp GF) (D : Data)
    (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt gq : GName) (ht : ∀ Dl Dn, Timeless (KB Dl Dn)) :
    let md : BModeF HasLC.hasLC GF := .crash KB IC Out gic gout γt gq rfl ht
    let Pr := srvPrI (GF := GF) γr k0 ls
    handsOffCommit (bootP lim) (fun _ => mvccW gx) Pk Pkh
      (fun γ => iprop(K γ ∗ srvRaftLogInv γr.raft ∗ monoNatLbOwn ls 1 ∗ ⌜snapshotMembers D⌝))
      (fun γ => iprop(K γ ∗ snapshotAtOpen {bootKB γ null gx lim with cm := true} (Pk γ) Pr))
      md D (fun _ => Pr) Hk := by
  intro md Pr i0 γ path hn
  exact withMembers_handoff hcommit {bootKB γ null gx lim with cm := true} id γr k0 ls hc hv
    path hn (Pk γ) (Pkh γ) (K γ) (Hk γ) D i0 KB IC Out gic gout γt gq ht

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]

/-- Carry the handoff through the constructor and the opening goroutine. -/
theorem storage.wp_OpenBackendInGHWith :
    storage.OpenBackend.specInGHWith (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofInGHWith config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
    _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration zap.Logger.wp_Info
    (storage.newBackend.wp_proofInGHWith backend.wp_DefaultBackendConfig config.ServerConfig.wp_BackendPath
      zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration
      (backend.New.wp_proofInGHWith (backend.newBackend.wp_proofInGHWith
        backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize backend.zap.wp_NewNop
        backend.zap.wp_String backend.zap.wp_Error backend.zap.Logger.wp_Panic
        backend.wp_newBatchTxBuffered backend.backend.wp_runG bbolt.wp_Open)))

open backend.SnapshotPipe

/-- Retain exactly the original opener post, plus a persistent observer
available once bootstrap releases the pre-registration guard and registers
the live MVCC store. The prefix bound is available from the reader half
allocated before the seed wand takes it. -/
theorem storage.OpenBackend.wp_snapshotRestart
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface)
    (gx : GName) (id : w64) (γr : ReadNames) (k0 : Nat) (ls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (G : BNames → Data → IProp GF) (Pk Pkh K : BNames → IProp GF)
    (Hk : BNames → Data → IProp GF) (D : Data)
    (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt gq : GName) (ht : ∀ Dl Dn, Timeless (KB Dl Dn))
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ) :
    let md : BModeF HasLC.hasLC GF := .crash KB IC Out gic gout γt gq rfl ht
    let Pr := fun _ : BNames => srvPrI (GF := GF) γr k0 ls
    let W := fun _ : BNames => mvccW (GF := GF) gx
    let P := bootP (storage.openLimit cfg)
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
        storage.openPreRGH G cfg h P D W Pk Pkh K md Pr Hk ∗
        srvRaftLogInv γr.raft ∗ monoNatLbOwn ls 1 }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h))
    {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
        RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
        newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
        bFile γ (config.backendPathOf cfg.DataDir') ∗
        openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗
        □ (□ (∀ S : Data, G γ S) -∗ □ mvccRegd {bootKB γ b gx (storage.openLimit cfg) with cm := true} -∗
          observedBackend {bootKB γ b gx (storage.openLimit cfg) with cm := true} restore.oneVoterImage) }} := by
  intro md Pr W P
  let lim := storage.openLimit cfg
  let K0 := fun γ => iprop(K γ ∗ srvRaftLogInv γr.raft ∗ monoNatLbOwn ls 1 ∗ ⌜snapshotMembers D⌝)
  let K1 := fun γ => iprop(K γ ∗ snapshotAtOpen {bootKB γ null gx lim with cm := true} (Pk γ) (Pr γ))
  have ha := withMembers_boot (GF := GF) mvccApi_mvccImage_commit_law_holds gx lim id γr k0 ls hc hv
    Pk Pkh K Hk D KB IC Out gic gout γt gq ht
  iintro %Φ ⟨#Hpkg, Hfile, Hpre, #Hlog, #Hlb⟩ HΦ
  iapply storage.wp_OpenBackendInGHWith G cfg h P D W Pk Pkh K1 md Qc Qo Pr Hk hrel K0 ha
    $$ [Hfile Hpre]
  · iframe Hpkg Hfile
    iunfold storage.openPreRGH at Hpre
    icases Hpre with ⟨%Hc, #Hzl, #Hg, #Hh, Hmk, %Hvoff⟩
    iunfold storage.openPreRGH
    iframe Hzl Hg Hh
    isplitr
    · ipureintro; exact Hc
    isplitl [Hmk]
    · iintro %i0 %γ Hseed
      imod Hmk $$ %i0 %γ Hseed with ⟨HW, HPk, HK, Hic, Hpr, HG, Hlaw⟩
      imod snapshotMembers_reader (bootKB γ null gx lim) D id γr k0 ls hc hv ⊤ (by simp)
        $$ [Hpr] with ⟨Hpr, %hs⟩
      · iframe Hlog Hlb
        iExactEq Hpr; rfl
      imodintro
      unfold K0
      iframe HW HPk HK Hlog Hlb Hic HG Hlaw
      isplitr
      · ipureintro; exact hs
      iExactEq Hpr; rfl
    ipureintro; exact Hvoff
  inext
  iintro %b %γ %i0 ⟨Hnew, Hhk, Hfile, Hout⟩
  iapply HΦ
  iframe Hhk Hfile Hout
  iunfold newPostKMGInH at Hnew
  icases Hnew with ⟨#HB, Hstop, ⟨HK, Hobs⟩, Hrest⟩
  isplitl [Hstop HK Hrest]
  · iunfold newPostKMGInH; iframe HB Hstop HK Hrest
  iunfold snapshotAtOpen at Hobs
  ihave #Huse := Hobs
  iintro !> #HG #Hreg
  ihave #Hg := isBackendSG_isBackendG (G γ) γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) $$ HB
  ihave #Hbe := isBackendG_release (G γ) γ P (W γ) (Pk γ) b (Pr γ) $$ Hg HG
  iapply Huse $$ %b [] []
  · iintro !>; iExactEq Hreg; rfl
  iExactEq Hbe; rfl

end Perennial.EtcdGrove
