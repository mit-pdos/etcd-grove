/- A restarted member serves Snapshot on its existing Maintenance address.
Its wait registry and the slots for the restored backend are local to this generation. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotAddrLinked

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotRestartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintServeMemberLinked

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

open backend.SnapshotPipe

/-- The member that published the snapshot slots also supplies the live
server and the lease and maintenance resources used by the other entries. -/
theorem Serve_dist.specAtMember_snapshot_restart [ExtSemantics netExt] [_root_.Perennial.net.Assumptions]
    [ErrorStringLeaf] [π : NetProtoGS] (kf : w64 → Option GName) (c : ClusterNames) (lm : lease.Mode) (a : GoString) (mid : w64)
    (hch : c.γk.ch0 = apply.alarmChain true false false)
    (h : eligible c.γ)
    (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : hashFactory hashState digest)
    (hdigest : ∀ bs, (digest bs).length = 32)
    (hget : ∀ s (E : apply.AEnv GF) (ρ : ReqNames), ρ.kv.au = false → E.authMode ≠ .any →
      ρ.kv.ch0 = apply.alarmChain true false false →
      alarmListProposable s E ρ ∧ alarmListApplied E ρ) :
    Serve_dist.specAtMember (GF := GF) (hG := hG) c false lm a mid (kf mid)
      iprop(∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a
        (withSnapshot (etcdSvcMaintW c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk)
          (kvFloorSeen (kf mid))) restore.bootImage digest))
      (some (fun s E => iprop(server.srvLiveDf s E ∗ snapshotReady c.γ E))) := by
  intro hTB hRB s ρ E₀ lg γn γl wt _ hlp _
  wp_start_folded as ⟨Hz, %Hp, Hm, #HpinΓ, #Ha⟩
  obtain ⟨Hms, Hbuq, Hfit, HL, Hcg⟩ := Hp
  have hk : kvCongr ρ.rd.kv c.γk := Hcg.basic.basic
  have hm : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
    ⟨Hcg.2, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
  have hchain : ρ.rd.kv.ch0 = apply.alarmChain true false false := hk.2.2.1.trans hch
  have hc : apply.chainCompacts ρ.rd.kv.ch0 = true := by rw [hchain]; rfl
  iunfold server.memberUpAt at Hm
  icases Hm with ⟨%E, %cfg, %γw, %Hpm, #Hpool, #Hv, #Hrev, -, #HreqM, #HrdM, Hauth, Hgo, Hlg,
    Hrr, Hwb, #Hsf, Hbemu, Hpc, #Hlr, -, ⟨#Hlive, #Hsnap⟩, #Hcca⟩
  obtain ⟨-, Hau, ⟨γa, HEa⟩, Hlg', Htos, Hwpi, -, Hmto⟩ := Hpm
  have Hany : E.authMode ≠ .any := by rw [HEa]; intro h; cases h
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
  wp_apply (Serve_dist.wp_Serve_snapshot_restart s a {ρ with wait := γw} E cfg mid c.view none γn rfl
    Hau hk HL Hms Hbuq Hfit _ leases
    (kaReadyAt_memberLeaseReady s E {ρ with wait := γw} c.view mid) ⟨c.γ, [], W64 0⟩ hm hc
    c.γ h digest hashState hNew hdigest hp hap (kvFloorSeen (kf mid)))
    $$ [Hz Hwb Hlg Hbemu Hgo Hrr Hpc] as %err -
  · iframe Hz Hwb Hlg Hbemu Hgo Hrr Hpc
    iframe #
    isplitr
    · ipureintro; exact ⟨⟨Htos.1, Htos.2.1⟩, Hwpi, Hany, Hmto⟩
    iExactEq Ha; rfl
  iapply HΦ; itrivial

/-- Serve at the very address registered for the backup client. -/
theorem Serve_dist.specAtMember_snapshot [ExtSemantics netExt] [_root_.Perennial.net.Assumptions]
    [ErrorStringLeaf] [π : NetProtoGS] (kf : w64 → Option GName) (c : ClusterNames) (lm : lease.Mode) (a : GoString) (mid : w64)
    (hch : c.γk.ch0 = apply.alarmChain true false false)
    (h : eligible c.γ)
    (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : hashFactory hashState digest)
    (hdigest : ∀ bs, (digest bs).length = 32)
    (hget : ∀ s (E : apply.AEnv GF) (ρ : ReqNames), ρ.kv.au = false → E.authMode ≠ .any →
      ρ.kv.ch0 = apply.alarmChain true false false →
      alarmListProposable s E ρ ∧ alarmListApplied E ρ) :
    Serve_dist.specAtMember (GF := GF) (hG := hG) c false lm a mid (kf mid)
      (snapshotAddrAt (G := hG.goose_globalGS) kf c a mid digest)
      (some (fun s E => iprop(server.srvLiveDf s E ∗ snapshotReady c.γ E))) := by
  exact Serve_dist.specAtMember_mono (snapshotAddrAt_local kf c a mid digest)
    (Serve_dist.specAtMember_snapshot_restart kf c lm a mid hch h digest hashState hNew hdigest hget)

end Perennial.EtcdGrove.etcd_dist
end
