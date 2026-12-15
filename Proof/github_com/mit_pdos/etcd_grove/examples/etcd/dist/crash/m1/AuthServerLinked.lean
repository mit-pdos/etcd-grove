/- Assemble the authenticated gRPC table at the member's current process.
   Replies use the original client address and its stable authorization history. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthRegistrationLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistOffLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokIssuerCommitted
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeLeaseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeAdminLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthWatchEntLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth.MainServe
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__BcryptCost
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Net authon go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [ExtSemantics netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]

variable [_root_.Perennial.net.Assumptions]

/-- What the authenticated table needs from the running member. -/
abbrev Serve_dist.RegisteredOn : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF) (γa : auth.AuthNames)
    (hau : ρ.kv.au = true) (hM : E.authMode = .on γa)
    (hk : kvCongr ρ.rd.kv Γ.kv) (hh : ρ.rd.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets) (hlp : leasePeersOk),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗
      server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ srvAuthStoreOn s E.authMode E.RD ∗
      stableHist (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa ∗
      □ (srvTLSId s -∗ False) ∗ R1Upd γa Γ.cl ∗
      etcdstart.srvPeerCtl γn s mid ∗
      etcdstart.grpcUpMAt ρ.kv.au s E ρ ρ.rd none gs lis a cid mid' R ⊢ |={⊤}=>
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ ⌜grpcSrvNodup c⌝ ∗
      grpcServes (etcdSvcOn (GF := GF) Γ mid) c.ics c.sics c.regs c.sregs

theorem Serve_dist.specAtOn_of_registered (lm : lease.Mode)
    (reg : Serve_dist.RegisteredOn (GF := GF) (hG := hG)) :
    Serve_dist.specAtMode (GF := GF) (hG := hG) true lm := by
  have wp_ServeAt : etcdstart.Serve.specAt (GF := GF) (hG := hG) :=
    etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds
  intro hTB hRB π s a ρ E₀ lg γn mid Γ γl K hA hlmN hlp _
  wp_start_folded as ⟨Hz, %Hp, Hm, #HpinΓ, #Ha⟩
  obtain ⟨Hms, Hbuq, Hfit, HL, Hcg⟩ := Hp
  have ⟨hkv, hh, hai, hr, hc, hcl⟩ := Hcg
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  iunfold server.memberUpAt at Hm
  icases Hm with ⟨%E, %cfg, %γw, %Hpm, #Hpool, #Hrev, -, #HreqM, #HrdM, Hauth, Hgo, Hlg, Hrr, Hwb, #Hsf, Hbemu,
    Hpc, #Hlr, -, #Hcca⟩
  simp only [Bool.cond_true, serveLink, serveAuthLink]
  icases Hauth with ⟨#Hlb, #Hstore, #Hreg, ⟨%γa, %HEa, #Hhist, #Hlive⟩, -⟩
  obtain ⟨-, Hau, -, Hlg', Htos, Hwpi, -, Hmto⟩ := Hpm
  iunfold server.memberRegistry at Hreg
  ihave #Hregistry := Hreg $$ %γa %HEa
  ihave #Hupd := tokRegistry_R1Upd ρ.rd.raft γa Γ.cl hai hcl $$ Hregistry
  ihave #Htls : iprop(□ (srvTLSId s -∗ False)) $$ []
  · iintro !> Htls
    iapply srvTLSId_false s $$ [$Htls $Hcca]
  have Hany : E.authMode ≠ .any := by rw [HEa]; intro h; cases h
  ihave #Hpv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.rd.kv none $$ []
  · rw [Hau]; iunfold kvWlIsM; ipureintro; rfl
  iunfold etcdAddrAtW at Ha
  icases Ha with ⟨%σ, #Hga⟩
  ihave ⟨%P, %P', #Hap⟩ := grpcAddrAt_proto a (etcdSvcW (GF := GF) Γ none mid) $$ Hga
  subst Hlg'
  wp_apply (wp_ServeAt s a P P' E { ρ with wait := γw } ρ.rd none cfg (fun _ _ _ => iprop(True)))
    $$ [Hz Hwb Hlg Hbemu Hgo Hrr Hpc] as %err -
  · iframe Hz Hwb Hlg Hbemu Hgo
    iframe #
    isplitr
    · ipureintro; exact ⟨Htos, Hwpi, Hms, Hbuq, Hany, Htb, Hmto⟩
    iintro %gs %lis %cid %mid' %R Hup
    imod reg s a {ρ with wait := γw} E cfg mid Γ γn gs lis cid mid' R γa Hau HEa hkv hh hr.symm hc
        HL Hms hlp $$ [Hpc Hup] with ⟨%c, %svcs, Hnew, Hlis, %Hnd, Hsv⟩
    · iframe Hpc Hup; iframe #
    imodintro
    isplitl [Hnew Hlis Hsv]
    · iexists etcdSvcW (GF := GF) Γ none mid
      iapply grpcServeTok_at
      iunfold grpcServeTokAt
      iexists c, svcs
      isplitl [Hnew Hlis]
      · ileft; iframe Hnew Hlis
      isplitr; · ipureintro; exact Hnd
      isplitr; · ileft; ipureintro; exact Hfit
      isplitr
      · iexists inferInstance, π, σ
        iexact Hga
      have hs : etcdSvcW (GF := GF) Γ none mid = etcdSvcOn Γ mid := by
        funext name; simp [etcdSvcW, hA]
      rw [hs]; iexact Hsv
    itrivial
  iapply HΦ
  ipureintro; trivial

end Perennial.EtcdGrove.etcd_dist
