/- The live generation serves the cluster's selected service. Its local
wait registry and lessor may change after a crash. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintServiceCallsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseServeAtLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net CorruptionCheck
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [clientSem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

private theorem leaseEntriesAtMember (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hk : kvCongr ρ.rd.kv Γ.kv) (hau : ρ.kv.au = false)
    (hp : leasePeersOk) (hl : srvLevels (GF := GF)) :
    ServesLeaseAt s E ρ Γ mid iprop(server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ serveLeaseLink Γ mid E) := by
  by_cases hn : Γ.kv.lm = .none
  · intro A sics regs sregs il im iu hA Hrb HT hnd
    have hlm : ρ.rd.kv.lm = Γ.kv.lm := hk.2.2.2.2.2.2.2.2.1
    have eq : etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm =
        etcdLeaseSvc (mvcc.api.mvccLeases E.γ) Γ.kv Γ.kv.lm := by
      rw [hn]; exact etcdLeaseSvc_none_indep _ _ _
    rw [eq]
    iintro ⟨#Hp, #Hs, #Hreq, #Hrd, #Ha, ⟨#Hlr, -⟩, #Hb, #Hrp, #Hlu, #Hil, #Him, #Hiu⟩
    ihave #Hlr := server.memberLeaseReady_reader s E ρ.rd Γ.kv.lm $$ Hlr
    iunfold server.memberLeaseAt at Hlr
    rw [ite_eq_left hn]
    ihave #Hlr := etcdstart.srvLeaseRd_N s E Γ.kv.lm $$ Hlr
    iapply (leaseEnts_served s E ρ ρ.rd A sics regs sregs il im iu Γ.kv.lm rfl hlm Γ.kv hk
      hA hau Hrb HT hp hl hnd)
    iframe #
  · exact leaseEnts_active_at s E ρ Γ mid hk hau hn hp hl

/-- The installed service is shared with the client. The running capability
belongs to the environment chosen by this generation, and the Raft
agreement ignores exactly its local storage registry. -/
theorem Serve_dist.specAtMember_maint [ExtSemantics netExt] [_root_.Perennial.net.Assumptions]
    [ErrorStringLeaf] [π : NetProtoGS] (kf : w64 → Option GName) (c : ClusterNames) (lm : lease.Mode) (a : GoString) (mid : w64)
    (hch : c.γk.ch0 = apply.alarmChain true false false)
    (D : Loc → apply.AEnv GF → IProp GF)
    (hdef : ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] (s : Loc) (E : apply.AEnv GF),
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ D s E ⊢
        □ v3rpc.defragCallee s (defragCall s E))
    (hget : ∀ s (E : apply.AEnv GF) (ρ : ReqNames), ρ.kv.au = false → E.authMode ≠ .any →
      ρ.kv.ch0 = apply.alarmChain true false false →
      alarmListProposable s E ρ ∧ alarmListApplied E ρ) :
    Serve_dist.specAtMember (GF := GF) (hG := hG) c false lm a mid (kf mid)
      (maintAddrAt (G := hG.goose_globalGS) kf c a mid) (some D) := by
  intro hTB hRB s ρ E₀ lg γn γl wt _ hlp _
  wp_start_folded as ⟨Hz, %Hp, Hm, #HpinΓ, #Ha⟩
  obtain ⟨Hms, Hbuq, Hfit, HL, Hcg⟩ := Hp
  have hk : kvCongr ρ.rd.kv c.γk := Hcg.basic.basic
  have hm : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
    ⟨Hcg.2, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
  have hchain : ρ.rd.kv.ch0 = apply.alarmChain true false false := hk.2.2.1.trans hch
  have hc : apply.chainCompacts ρ.rd.kv.ch0 = true := by rw [hchain]; rfl
  iunfold server.memberUpAt at Hm
  icases Hm with ⟨%E, %cfg, %γw, %Hpm, #Hpool, #Hv, #Hrev, #Hcv, #HreqM, #HrdM, Hauth, Hgo, Hlg,
    Hrr, Hwb, #Hsf, Hbemu, Hpc, #Hlr, -, Hdf, #Hcca⟩
  obtain ⟨-, Hau, ⟨γa, HEa⟩, Hlg', Htos, Hwpi, -, Hmto⟩ := Hpm
  have Hany : E.authMode ≠ .any := by rw [HEa]; intro h; cases h
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hdef := hdef s E $$ [$Psrv $Hdf]
  -- (#102 item 10) the cluster's `Version()`, which Downgrade reads
  ihave #Hver : etcdhttp.verSrvOk s $$ []
  · iunfold clusterVersionOk at Hcv
    icases Hcv with ⟨%clv, #Hclv, #Hcvm, -⟩
    iunfold etcdhttp.verSrvOk
    iexists clv; iframe #
  ihave #Hpin : kvWlIs ρ.rd.kv none $$ []
  · rw [kvWlIs_congr hk.wlg, ← kvWlIsM_false]; iExactEq HpinΓ; rfl
  ihave ⟨#Hlb, #Hlink, #Hkvl⟩ : iprop(srvAuthLb s E ∗ serveLeaseLink c.view mid E ∗ serveKvLink (kf mid) c.view E) $$ [Hauth]
  · simp only [Bool.cond_false, Bool.cond_true]
    cases hpub : server.needPub c.view.kv.lm (kf mid)
    · -- no publication was asked: no lease mode and no floor
      obtain ⟨hg, hn⟩ := needPub_false hpub
      simp only [Bool.cond_false, serveLeaseLink, serveKvLink, hg, hn, ↓reduceIte]
      iframe Hauth
      isplitl <;> itrivial
    simp only [Bool.cond_true, serveLink, Bool.cond_false]
    icases Hauth with ⟨Hlb, -, Hlink, Hk⟩
    iframe Hlb Hlink Hk
  ihave #Hfl := rangeFloorOk_of_live (kf mid) c.view E $$ Hkvl
  subst Hlg'
  obtain ⟨hp, hap⟩ := hget s E {ρ with wait := γw} Hau Hany hchain
  have leases := leaseEntriesAtMember s E {ρ with wait := γw} c.view mid hk Hau hlp HL
  wp_apply (Serve_dist.wp_Serve_maintenance s a {ρ with wait := γw} E cfg mid c.view none γn rfl
    Hau hk HL Hms Hbuq Hfit _ leases
    (kaReadyAt_memberLeaseReady s E {ρ with wait := γw} c.view mid) ⟨c.γ, [], W64 0⟩ hm hc hp hap (kvFloorSeen (kf mid)))
    $$ [Hz Hwb Hlg Hbemu Hgo Hrr Hpc] as %err -
  · iframe Hz Hwb Hlg Hbemu Hgo Hrr Hpc
    iframe #
    isplitr
    · ipureintro; exact ⟨Htos, Hwpi, Hany, Hmto⟩
    iExactEq Ha; rfl
  iapply HΦ; itrivial

end Perennial.EtcdGrove.etcd_dist
end
