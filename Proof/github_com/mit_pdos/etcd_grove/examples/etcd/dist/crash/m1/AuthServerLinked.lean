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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]

variable [_root_.Perennial.net.Assumptions]

/-- The member's token registry and current lessor discharge authenticated service registration. -/
theorem Serve_dist.specAtOn_live [HasExt reflectExt] (lm : lease.Mode) :
    Serve_dist.specAtMode (GF := GF) (hG := hG) true lm := by
  have wp_ServeAt : etcdstart.Serve.specAt (GF := GF) (hG := hG) :=
    etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds
  intro hTB hRB π s a ρ E₀ lg γn mid Γ γl K wt hA hlmN hlp _
  wp_start_folded as ⟨Hz, %Hp, Hm, #HpinΓ, #Ha⟩
  obtain ⟨Hms, Hfit, HL, Hcg⟩ := Hp
  have ⟨hkv, hh, hai, hr, hc, hcl⟩ := Hcg
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  iunfold server.memberUpAt at Hm
  icases Hm with ⟨%E, %cfg, %γw, %Hpm, #Hpools, #Hrev, -, #HreqM, #HrdM, Hauth, Hgo, Hlg, Hrr, Hwb, #Hsf, Hbemu,
    Hpc, #Hlr, -, #Hcca⟩
  ihave ⟨#Hpool, #Hv⟩ := (srvReqPools_never s E ρ.rd).1 $$ []
  · iExactEq Hpools; rfl
  ihave #Hsvs := srvServes_intro s E HL $$ Hv
  simp only [Bool.cond_true, serveLink, serveAuthLink]
  icases Hauth with ⟨#Hlb, #Hstore, #Hreg, -, ⟨%γa, %HEa, #Hhist, #Hlive⟩, -, -⟩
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
    · ipureintro; exact ⟨⟨Htos.1, Htos.2.1⟩, Hwpi, Hms, Hany, Htb, Hmto⟩
    iintro %gs %lis %cid %mid' %R Hup
    imod Serve_dist.servesOnAt s a {ρ with wait := γw} E cfg mid Γ γn gs lis cid mid' R γa Hau HEa hkv hh hr.symm hc
        HL Hms hlp $$ [Hpc Hup] with ⟨%c, %svcs, Hnew, Hlis, %Hnd, Hsv⟩
    · iframe Hpc Hup; iframe #
    imodintro
    isplitl [Hnew Hlis Hsv]
    · iexists etcdSvcW (GF := GF) Γ none mid
      iapply grpcServeTok_at
      iunfold grpcServeTokAt
      iexists c, svcs, false
      isplitl [Hnew]; · iexact Hnew
      isplitl [Hlis]; · iexact Hlis
      isplitr; · ipureintro; exact Hnd
      isplitr; · ipureintro; exact Or.inl Hfit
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
