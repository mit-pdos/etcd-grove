/- A single voter serves Snapshot across crashes. A stable client gets the
same registration for its entire run, including any restore after the RPC. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintSnapshotClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.BackupChecks.Results

@[expose] public section

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver etcdstart Sha256Stream
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk

/-- The client boot WP receives the registered endpoint together with the
local start of σc, its empty Go state and its initial thread token. Each
server incarnation gets a fresh streaming hash state for the same digest. -/
theorem etcd_robust_snapshot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    (id : w64) (hid : d.ids = [id]) (m : Member) (hm : d.members[0]? = some m)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (e : Expr) (σs σc : state) (g : GlobalState)
    (Hσs : ServerStart m σs) (Hσc : ClientStart σc)
    (HEnv : (extLocal Fs.fsExt σs.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : (extLocal Fs.fsExt σs.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (Hclient : ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (c : ClusterNames),
      Net.DistBootWpSLT etcdThreads 0 etcdSteps e σc
        (snapshotAddrAt (G := G) (π := π) noFloor c m.client id Sha256Stream.digest)) :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d [σs]) [(e, σc)] g etcdThreads etcdSteps := by
  refine etcdNetExts_robust_stall ?_
  have hms : d.members = [m] := by
    have hl : d.members.length = 1 := by
      simpa [Deployment.ids] using congrArg List.length hid
    cases hs : d.members with
    | nil => simp [hs] at hl
    | cons a tail =>
      simp [hs] at hl hm
      simp [hl, hm]
  have Hfs : ∀ x, x ∈ servers d [σs] ++ [(e, σc)] →
      Fs.FsInit (extLocal Fs.fsExt x.2.world) := by
    intro x hx
    change x ∈ [(serverProg d 0, σs), (e, σc)] at hx
    simp at hx
    rcases hx with rfl | rfl
    · exact Hσs.1
    · exact Hσc
  refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) d.addrs
    (servers d [σs]) [(e, σc)] g etcdThreads etcdSteps 0 (Nat.zero_le _)
    Hd.addrs.1 Hd.addrs.2 Hfs ?_
  intro G _ hb
  letI := G.gooseInvGS
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, -⟩
  have acc := fun L : GooseLocalGS etcdDistGF =>
    BackupChecks.accumulator (hG := ⟨G, atCtx L⟩) hconn hread
  have hcs := clusterStartDCC_maint_snapshot (lm := .none) d d Hd ha id hid
    (Or.inl rfl) boot Hbf Henv Hfips Hmux
    hb noFloor Sha256Stream.digest (fun L => Classical.choose (acc L))
    (fun L => Classical.choose_spec (acc L)) Sha256Stream.digest_length Skel.corruptLinksAtD
  simp only [show d.withClientPlan d = d by rfl, ha, Bool.false_eq_true, ↓reduceIte] at hcs
  imod hcs $$ Hreg [] Hm with ⟨%c, %Pc, -, -, -, #Hcs, -, %Hwp, Hfirst⟩
  · iapply kvFloorsFresh_none d.members (memberIdD d)
  ihave #Hcs := withHealth_addrs d noFloor
    (fun c a mid => snapshotAddrAt (G := G) noFloor c a mid Sha256Stream.digest) c (cmsD d) $$ Hcs
  ihave #Ha := snapshotClientsAt_member noFloor Sha256Stream.digest c d 0 m hm $$ Hcs
  isimp only [List.getD_eq_getElem?_getD, hm, hid, List.getElem?_cons_zero, Option.getD_some] at Ha
  ihave Hcap : authExpiryCap false c.γk $$ []
  · iunfold authExpiryCap
    iintro !> %h
    exact absurd h Bool.false_ne_true
  ihave Hfirst := Hfirst $$ Hcap
  isimp only [hms] at Hfirst
  ihave Hfirst := BigSepL.bigSepL_singleton.1 $$ Hfirst
  imodintro
  iexists Pc, (fun _ => snapshotAddrAt (G := G) noFloor c m.client id Sha256Stream.digest)
  isplitr
  · ipureintro
    intro i x hx
    change [(serverProg d 0, σs)][i]? = some x at hx
    cases i with
    | succ i => simp at hx
    | zero =>
      simp at hx
      subst x
      exact Hwp 0 m _ hm HEnv Hbinlog
  isplitr
  · ipureintro
    intro i x hx
    cases i with
    | succ i => simp at hx
    | zero =>
      simp at hx
      subst x
      exact Hclient c
  isplitl [Hfirst]
  · rw [show servers d [σs] = [(serverProg d 0, σs)] by rfl]
    iapply BigSepL.bigSepL_singleton.2
    iintro %L %hL %hth Hfs Hgs
    iapply Hfirst $$ %L %σs %hL %hth %Hσs Hfs Hgs
  · iapply BigSepL.bigSepL_singleton.2
    iexact Ha

end Perennial.EtcdGrove.etcd_dist
end
