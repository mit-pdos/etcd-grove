/- Boot the stable backup client and a concurrent PutGet writer.
   Only the writer receives the KV prefix and its update permission. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.ServerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintClientBootLinked

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

namespace Perennial.EtcdGrove.etcd_dist

open Robustness Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net go_etcd_io.raft.v3 etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Sha256Stream etcd_dist_client go_etcd_io.etcd.server.v3.etcdserver

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

theorem backupWriterBoot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed) (m : Member) (hm : d.members = [m])
    (Hfips : crypto.fips140.GodebugFips140Off)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (hlog : c.γk.log0 = [[], []])
    (σc : state) (Hbl : (extLocal Fs.fsExt σc.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] :
    snapshotAddrAt (G := G) noFloor c m.client (d.ids.getD 0 (W64 0)) digest ∗
      callerMembersAt (Gg := G) (d.members.map Member.client) c.view ∗
      etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ⊢ |={⊤}=>
      ∃ Ps : Nat → IProp etcdDistGF,
        ⌜∀ (j : Nat) (x : Expr × state),
          [(backupWriter d, σc), backupMachine m][j]? = some x →
          Net.DistBootWpSLT etcdThreads 0 etcdSteps x.1 x.2 (Ps j)⌝ ∗
        [∗list] j ↦ _x ∈ [(backupWriter d, σc), backupMachine m], Ps j := by
  have hm0 : d.members[0]? = some m := by rw [hm]; rfl
  have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
  have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
  obtain ⟨hkvs, hch, -⟩ := bootSt_facts c.γk hlog (distPs d) _ hbl
  let Ps : Nat → IProp etcdDistGF
    | 0 => mixedClientShare c d .putget
    | _ => snapshotAddrAt (G := G) noFloor c m.client (d.ids.getD 0 (W64 0)) digest
  iintro ⟨#Haddr, #Hms, Hkv⟩
  imod (kvPfx_alloc (GF := etcdDistGF) c.γk _ hkvs (fun cs h => by rw [hch] at h; simpa using h)
    [putgetPfx] (by
      intro i j a b h hi hj
      cases i <;> cases j <;> simp at h hi hj)
    (fun _ _ => True) ⊤) $$ Hkv with ⟨%γh, %γs, %hl, -, H⟩
  rcases γs with _ | ⟨g, _ | ⟨_, _⟩⟩ <;> try (simp at hl; done)
  simp only [List.zip_cons_cons, List.zip_nil_right]
  icases BigSepL.bigSepL_singleton.1 $$ H with ⟨#Hpfx, Hhalf⟩
  imodintro
  iexists Ps
  isplitr
  · ipureintro
    intro j x hj
    match j with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst x
      exact mixedClientBoot c d Hd Hfips .putget (by intros; contradiction) σc Hbl
    | 1 =>
      simp at hj
      subst x
      exact backupClientBoot hconn hread c d Hd m hm0 Hfips
    | j + 2 => simp at hj
  iapply BigSepL.bigSepL_cons.2
  isplitl [Hhalf]
  · simp only [Ps, mixedClientShare, maintWriterShare]
    iframe Hms
    iexists g
    iframe Hhalf
    iapply (kvPfx_of_H (GF := etcdDistGF) c.γk putgetPfx g _ γh _ (fun _ => trivial)) $$ Hpfx
  iapply BigSepL.bigSepL_singleton.2
  iExactEq Haddr; rfl

/-- The service table adds Snapshot as a fallback. The registered entries,
including a Range with a floor, are still available in the same slot map. -/
theorem snapshotAddrAt_caller [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (c : ClusterNames) (a : GoString) (mid : w64) :
    snapshotAddrAt (G := G) noFloor c a mid digest ⊢ callerAddrAt (Gg := G) a c.view mid := by
  unfold callerAddrAt snapshotAddrAt
  iintro ⟨%σ, #Ha⟩
  iexists σ, (snapshotSvc noFloor c mid digest)
  iframe Ha
  isplitl []
  · ipureintro
    intro name e he
    rcases etcdSvcMaintW_serves c.view mid (CorruptionCheck.hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk)
        (kvFloorSeen (noFloor mid)) name e he with h | ⟨hr, fl, h⟩
    · left; unfold snapshotSvc; rw [h]; rfl
    · exact Or.inr ⟨hr, fl, by unfold snapshotSvc; rw [h]; rfl⟩
  ipureintro
  exact fun h => absurd h Bool.false_ne_true

/-- One voter with authentication disabled. The generated
PutGet client uses the same server that takes the snapshot. The two stable
clients start on separate disks. A successful restore preserves the downloaded
history. There is no guarantee of completion or freshness relative to PutGet. -/
theorem etcd_robust_backup_putget [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [client.Assumptions]
    [_root_.Perennial.crypto.internal.fips140.sha256.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    (m : Member) (hm : d.members = [m])
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (σc : state) (Hσc : ClientStart σc)
    (Hbl : (extLocal Fs.fsExt σc.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (σs : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (hhost : netutil.GetDefaultHost.law) :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) [(backupWriter d, σc), backupMachine m] g etcdThreads etcdSteps := by
  have hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false := by
    rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp [go.methodSetLookup_cons, go.methodSetLookup_nil])]
  have hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false := by
    rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp [go.methodSetLookup_cons, go.methodSetLookup_nil])]
  refine robust_of_snapshot_boot hconn hread d Hd ha m hm boot Hbf Henv σs g Hσs HEnv Hbinlog
    Hfips Hmux hhost _ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Hσc
    · exact snapshotClientState_start.1
  intro G π c hlog
  iintro ⟨#Haddr, Hkv⟩
  iapply backupWriterBoot hconn hread c d Hd m hm Hfips boot Hbf hlog σc Hbl $$ [$Haddr $Hkv]
  unfold callerMembersAt
  rw [hm, List.map_cons, List.map_nil]
  iapply BigSepL.bigSepL_singleton.2
  iexists (d.ids.getD 0 (W64 0))
  iapply snapshotAddrAt_caller $$ Haddr

end Perennial.EtcdGrove.etcd_dist
