/- A one-voter etcd member and a stable snapshot backup client. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.StartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintSnapshotClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Sha256Stream
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- Initialize the backup package on a fresh disk and run against the member's client address. -/
def backupMachine [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] (m : Member) : Expr × state :=
  ((App (Val backup.initialize') (Val #()) ;;
    (App (App (Val (@! backup.Run)) (Val #m.client)) (Val #go!"/work")) ;; #()), snapshotClientState)

/-- Register the combined table once, and split off the client resources
before booting the first server generation. A writer can take its own
prefix of the initial KV state without sharing the backup disk. -/
theorem robust_of_snapshot_boot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    (m : Member) (hm : d.members = [m])
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (σs : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (xs : List (Expr × state))
    (Hinit : ∀ x ∈ xs, ClientStart x.2)
    (Hclients : ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [_π : NetProtoGS] (c : ClusterNames),
      c.γk.log0 = [[], []] →
      snapshotAddrAt (G := G) noFloor c m.client (d.ids.getD 0 (W64 0)) digest ∗
        etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ⊢ |={⊤}=>
        ∃ Ps : Nat → IProp etcdDistGF,
          ⌜∀ (j : Nat) (x : Expr × state), xs[j]? = some x →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps x.1 x.2 (Ps j)⌝ ∗
          [∗list] j ↦ _x ∈ xs, Ps j) :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) xs g etcdThreads etcdSteps := by
  have hlen : σs.length = 1 := by rw [Hσs.1, hm]; rfl
  obtain ⟨σ, rfl⟩ := List.length_eq_one_iff.mp hlen
  have Hσ : ServerStart m σ := Hσs.2 (m, σ) (by simp [hm])
  refine etcdNetExts_robust_stall ?_
  have hm0 : d.members[0]? = some m := by rw [hm]; rfl
  have hid : d.ids = [memberId (go!"http://" ++ m.peer) d.token] := by
    rw [Deployment.ids, hm]; rfl
  refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) d.addrs
    [(serverProg d 0, σ)] xs g etcdThreads etcdSteps 0 (Nat.zero_le _)
    Hd.addrs.1 Hd.addrs.2 ?_ (fun [G : GooseGlobalGS .hasLC etcdDistGF] _ hb => ?_)
  · intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Hσ.1
    · exact Hinit x hx
  -- Each generation has its own heap and accumulator representation, with the same digest.
  have hacc := fun L : GooseLocalGS etcdDistGF =>
    BackupChecks.accumulator (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)) hconn hread
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, -⟩
  have hcs := clusterStartDCC_maint_snapshot (lm := .none) d d Hd ha _ hid (Or.inl rfl)
    boot Hbf Henv Hfips Hmux hb noFloor digest (fun L => Classical.choose (hacc L))
    (fun L => Classical.choose_spec (hacc L)) digest_length Skel.corruptLinksAtD
  imod hcs $$ Hreg [] Hm with ⟨%c, %Pc, %Hc, -, Hkv, #Hcs, -, %Hwp, Hfirst⟩
  · iapply kvFloorsFresh_none d.members (memberIdD d)
  ihave #Hcs := withHealth_addrs d noFloor
    (fun c a mid => snapshotAddrAt (G := G) noFloor c a mid digest) c (cmsD d) $$ Hcs
  ihave #Haddr := snapshotClientsAt_member noFloor digest c d 0 m hm0 $$ Hcs
  have hget (x : Member) : d.members.getD 0 x = m := by simp [List.getD_eq_getElem?_getD, hm0]
  isimp only [hget] at Haddr
  ihave Hcap : authExpiryCap d.cfg.auth c.γk $$ []
  · iunfold authExpiryCap
    iintro !> %h
    rw [ha] at h
    cases h
  ihave Hfirst := Hfirst $$ Hcap
  isimp only [hm] at Hfirst
  icases BigSepL.bigSepL_singleton.1 $$ Hfirst with Hfirst
  isimp only [ha, Bool.false_eq_true, ↓reduceIte] at Hkv
  imod Hclients c Hc.1 $$ [$Haddr $Hkv] with ⟨%Ps, %Hboot, Hshares⟩
  imodintro
  iexists Pc, Ps
  isplitr
  · ipureintro
    intro i x hx
    cases i <;> simp at hx
    subst x
    exact Hwp 0 m _ hm0 (HEnv σ (by simp)) (Hbinlog σ (by simp))
  isplitr
  · ipureintro; exact Hboot
  isplitl [Hfirst]
  · iapply BigSepL.bigSepL_singleton.2
    iintro %L %hL %hth Hfs Hgs
    iapply Hfirst $$ %L %σ %hL %hth %Hσ Hfs Hgs
  · iexact Hshares

/-- One voter, auth off, explicit streaming checksum bindings. The member
can crash and restart during backup. The client uses its own stable disk.
Completion and freshness relative to the last write are outside this result. -/
theorem etcd_robust_backup [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    (m : Member) (hm : d.members = [m])
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (σs : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) [backupMachine m] g etcdThreads etcdSteps := by
  refine robust_of_snapshot_boot hconn hread d Hd ha m hm boot Hbf Henv σs g Hσs HEnv Hbinlog
    Hfips Hmux _ ?_ ?_
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact snapshotClientState_start.1
  intro G π c _
  iintro ⟨Haddr, -⟩
  imodintro
  iexists (fun _ => snapshotAddrAt (G := G) noFloor c m.client (d.ids.getD 0 (W64 0)) digest)
  isplitr
  · ipureintro
    intro i x hx
    cases i <;> simp at hx
    subst x
    exact backupClientBoot hconn hread c d Hd m (by rw [hm]; rfl) Hfips
  iapply BigSepL.bigSepL_singleton.2
  iExactEq Haddr; rfl

end Perennial.EtcdGrove.etcd_dist
