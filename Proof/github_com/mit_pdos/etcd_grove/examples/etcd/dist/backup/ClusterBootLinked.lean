/- Boot backup alongside the ordinary deployment's other clients. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintSnapshotClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.CrashBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.SnapshotCallerLinked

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

open Sha256Stream

theorem backupHashReceiver [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [_root_.Perennial.crypto.internal.fips140.sha256.Assumptions]
    [backup.Assumptions] :
    go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false ∧
    go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false := by
  have hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false := by
    rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp [go.methodSetLookup_cons, go.methodSetLookup_nil])]
  have hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false := by
    rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp [go.methodSetLookup_cons, go.methodSetLookup_nil])]
  exact ⟨hconn, hread⟩

/-- Select the registration once. Both tables give clients the same
Maintenance entries. The Snapshot table additionally supplies backupCalls. -/
theorem clusterStartDCC_forClients [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    [_root_.Perennial.crypto.internal.fips140.sha256.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (hr : receiptBound etcdDistGF ≤ etcdSteps)
    (kf : w64 → Option GName) (hhost : netutil.GetDefaultHost.law)
    (hEM : distMainArmMaint.law) (hSnap : distMainArmSnap.law) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ regCtx -∗ ([∗list] i ↦ _m ∈ d.members, kvFloorFresh (GF := etcdDistGF) (kf (memberIdD d i))) -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ (c : ClusterNames) (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF),
        ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lmOf d ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        disarmPend c.γk ∗
        backupCalls kf c d ∗
        ([∗list] n ∈ cmsD d, withHealth d kf (maintClientAt (GF := etcdDistGF) kf) c n.client n.id) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg d i) env (Pc i)⌝ ∗
        (authExpiryCap d.cfg.auth c.γk -∗ [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L)) := by
  iintro #Hreg Hkf Hm
  by_cases hb : ∃ w ∈ d.workloads, w.kind = W64 24
  · obtain ⟨mid, hid⟩ := Hd.backup_ids hb
    obtain ⟨hconn, hread⟩ := backupHashReceiver
    have hacc := fun L : GooseLocalGS etcdDistGF =>
      BackupChecks.accumulator (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)) hconn hread
    imod (clusterStartDCC_maint_snapshot d d Hd ha mid hid (lm := lmOf d) (Or.inr rfl)
      boot Hbf Henv Hfips Hmux hr kf digest (fun L => Classical.choose (hacc L))
      (fun L => Classical.choose_spec (hacc L)) digest_length
      (fun L => Skel.distCorruptLinks_law_holds L) hhost hSnap)
      $$ Hreg Hkf Hm with ⟨%c, %Pc, %Hc, #Hcf, Hetcd, Hdar, #Hcs, #Hsl, %Hwp, Hfirst⟩
    ihave Hbackup := backupCalls_of_snapshot kf c d $$ Hcs
    ihave #Hview := maintClientAt_of_snapshot d kf c digest $$ Hcs
    imodintro
    iexists c, Pc
    isplitr
    · ipureintro; exact Hc
    iframe Hcf Hetcd Hdar Hbackup Hview Hsl
    isplitr
    · ipureintro; exact Hwp
    iexact Hfirst
  · imod (clusterStartDCC_maint d d Hd ha (lm := lmOf d) (Or.inr rfl)
      boot Hbf Henv Hfips Hmux hr kf (fun L => Skel.distCorruptLinks_law_holds L) hhost hEM)
      $$ Hreg Hkf Hm with ⟨%c, %Pc, %Hc, #Hcf, Hetcd, Hdar, #Hcs, #Hsl, %Hwp, Hfirst⟩
    ihave Hbackup := backupCalls_of_other (G := G) kf c d (fun w hw hk => hb ⟨w, hw, hk⟩)
    ihave #Hview := maintClientAt_of_start d kf c $$ Hcs
    imodintro
    iexists c, Pc
    isplitr
    · ipureintro; exact Hc
    iframe Hcf Hetcd Hdar Hbackup Hview Hsl
    isplitr
    · ipureintro; exact Hwp
    iexact Hfirst

end Perennial.EtcdGrove.etcd_dist
end
