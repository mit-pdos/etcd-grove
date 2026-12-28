/- A member restarted with a fresh lessor serves the original
lease table at its client address. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseServeAtLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistOffLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [ExtSemantics netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions]

theorem Serve_dist.specAtOffActive_holds [HasExt reflectExt] (lm : lease.Mode) (hm : lm ≠ .none) :
    Serve_dist.specAtMode (GF := GF) (hG := hG) false lm := by
  have wp_ServeAt : etcdstart.Serve.specAt (GF := GF) (hG := hG) :=
    etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds
  intro hTB hRB π s a ρ E₀ lg γn mid Γ γl K wt hA hlmN hlp _
  wp_start_folded as ⟨Hz, %Hp, Hm, #HpinΓ, #Ha⟩
  obtain ⟨Hms, Hfit, HL, Hcg⟩ := Hp
  have Hcg := Hcg.basic
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  iunfold server.memberUpAt at Hm
  icases Hm with ⟨%E, %cfg, %γw, %Hpm, #Hpools, #Hrev, -, #HreqM, #HrdM, Hauth, Hgo, Hlg, Hrr, Hwb, #Hsf, Hbemu,
    Hpc, #Hlr, -, #Hcca⟩
  ihave ⟨#Hpool, #Hv⟩ := (srvReqPools_never s E ρ.rd).1 $$ []
  · iExactEq Hpools; rfl
  ihave #Hsvs := srvServes_intro s E HL $$ Hv
  -- (#98 srvd-off, 2026-12-19) `servesOff_with` takes the process fact
  ihave Hpc := etcdstart.srvPeerCtl_procOk γn s mid $$ Hpc
  have hn : Γ.kv.lm ≠ .none := by rw [hlmN]; exact hm
  have hpub : decide (Γ.kv.lm ≠ .none) = true := decide_eq_true hn
  simp only [hpub, Bool.cond_false, Bool.cond_true, serveLink]
  icases Hauth with ⟨#Hlb, -, #Hlink, -⟩
  obtain ⟨-, Hau, ⟨γa, HEa⟩, Hlg', Htos, Hwpi, -, Hmto⟩ := Hpm
  have Hany : E.authMode ≠ .any := by rw [HEa]; intro h; cases h
  ihave #Hpv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- (FIT (A) step 2) the member's pin, from the cluster's (its KV names `kvCongr` to the view's)
  ihave #Hpin : kvWlIs ρ.rd.kv none $$ []
  · rw [kvWlIs_congr Hcg.wlg, ← kvWlIsM_false, ← hA]; iexact HpinΓ
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.rd.kv none $$ []
  · rw [Hau, kvWlIsM_false]; iexact Hpin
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
    have leases := leaseEnts_active_at s E {ρ with wait := γw} Γ mid Hcg Hau hn hlp HL
    imod Serve_dist.servesOff_with Serve_dist.kvNRim_law_of Hms s a {ρ with wait := γw} E cfg mid Γ none γn
        gs lis cid mid' R hA Hau Hcg HL _ leases (kaReadyAt_memberLeaseReady s E {ρ with wait := γw} Γ mid) $$ [Hrr Hpc Hup] with ⟨%c, %svcs, Hnew, Hlis, %Hnd, Hsv⟩
    · iframe Hrr Hpc Hup
      iframe #
      iunfold etcdAddrAtW
      iexists σ
      iexact Hga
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
      iexact Hsv
    itrivial
  iapply HΦ
  ipureintro; trivial

theorem Serve_dist.specAtOffMono_holds [HasExt reflectExt] :
    Serve_dist.specAtMode (GF := GF) (hG := hG) false .mono :=
  Serve_dist.specAtOffActive_holds .mono (by decide)

theorem Serve_dist.specAtOffRevocable_holds [HasExt reflectExt] :
    Serve_dist.specAtMode (GF := GF) (hG := hG) false .revocable :=
  Serve_dist.specAtOffActive_holds .revocable (by decide)
