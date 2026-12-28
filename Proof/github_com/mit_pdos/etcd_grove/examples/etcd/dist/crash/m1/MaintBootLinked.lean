/- Boot the exact input deployment, including the Maintenance orchestrators. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.ClusterBootLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS


open etcd_dist_client github_com.mit_pdos.etcd_grove.examples.lib.remote

omit [ExtSemantics clockExt] [ClockSemOk] in
theorem Deployment.authOff_of_maint {d : Deployment} (Hd : d.WellFormed)
    (hm : ¬ d.NoMaint) : d.cfg.auth = false := by
  cases ha : d.cfg.auth with
  | false => rfl
  | true =>
    exfalso
    apply hm
    rintro ⟨w, hw, he⟩
    have h : w.kind ∈ d.workloads.map (·.kind) := List.mem_map.mpr ⟨w, hw, rfl⟩
    rcases auth_class Hd ha with h5 | h6 | h12
    · rw [h5] at h; rcases he with he | he | he | he | he <;> (rw [he] at h; exact absurd h (by decide))
    · rw [h6] at h; rcases he with he | he | he | he | he <;> (rw [he] at h; exact absurd h (by decide))
    · rw [h12] at h; rcases he with he | he | he | he | he <;> (rw [he] at h; exact absurd h (by decide))

/-- A checked deployment containing backup uses one service registration
for both Snapshot and the ordinary calls, including after a restart. -/
theorem etcdBootC_maint [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    [_root_.Perennial.crypto.internal.fips140.sha256.Assumptions]
    (hhost : netutil.GetDefaultHost.law) (hEM : distMainArmMaint.law) (hSnap : distMainArmSnap.law)
    (d : Deployment) (Hd : d.WellFormed) (hm : ¬ d.NoMaint)
    (σs σc σn : List state) (hdisk : BackupDiskStart d σc)
    (Hp : BootPremises d σs σc σn)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hr
  obtain ⟨hconn, hread⟩ := backupHashReceiver
  have ha := Deployment.authOff_of_maint Hd hm
  obtain ⟨boot, Hbf, Henv, -⟩ := id Hp
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 60 := by unfold etcdSteps at hr; omega
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hn⟩
  imod kvFloorsFresh_alloc (GF := etcdDistGF) d.ids Hd.idsNodup.1 with ⟨%kf, %hkf, Hkf⟩
  imod (clusterStartDCC_forClients d Hd ha boot Hbf Henv Hfips Hmux hr kf hhost hEM hSnap)
    $$ Hreg [Hkf] Hm with ⟨%c, %Pc, %Hc, #Hcf, Hetcd, Hdar, Hbackup, #Hcs, #Hsl, %Hwp, Hfirst⟩
  · iapply kvFloorsFresh_idx d.members d.ids (by simp [Deployment.ids]) kf
    iexact Hkf
  ihave #Hhc := healthCalls_of_start d Hd ha kf hkf c $$ Hcs
  ihave #Hcs := withHealth_addrs d kf (maintClientAt (GF := etcdDistGF) kf) c (cmsD d) $$ Hcs
  isimp only [ha] at Hcf
  isimp only [ha, Bool.false_eq_true, ↓reduceIte] at Hetcd
  ihave #Hmem := maintClientAt_callers kf c d $$ Hcs
  ihave #Hmem : membersAt (Gg := G) (d.members.map Member.client) c.view $$ [Hmem]
  · iExactEq Hmem; rfl
  ihave #Hlm := maintClientsAt_lease kf c d Hd $$ [$Hcs $Hsl]
  ihave #Hma := maintClientsAt_calls kf c d Hd $$ Hcs
  ihave Hqc := quotaCalls_of_start kf c d Hd $$ [$Hcs $Hdar]
  imod (etcd_start_stable (GF := etcdDistGF) d Hd ha boot Hbf hrb hV EtcdGrove.rpctypesEtcdError_asTarget c Hc)
    $$ Hreg Hcf Hetcd Hmem Hlm Hma Hhc Hqc Hn with ⟨%ρ, HO, HN⟩
  ihave #Hcap : authExpiryCap d.cfg.auth c.γk $$ []
  · iunfold authExpiryCap
    iintro !> %hf
    rw [ha] at hf; cases hf
  ihave Hfirst := Hfirst $$ Hcap
  iapply (etcdBootC_of_backupShares hconn hread d Hd σs σc σn Hp Hfips hdisk kf c Hmux boot Pc Hwp)
    $$ Hbackup Hfirst HO HN

end Perennial.EtcdGrove.etcd_dist
end
