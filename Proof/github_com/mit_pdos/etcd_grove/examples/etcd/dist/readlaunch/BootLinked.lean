/- Assemble the optional read path using the ordinary members' restart
   obligations and the ordinary checker. The proxy address is allocated
   once, before the local heaps exist. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.RoutingLinked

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

/-- The crash boot update at a valid launch. This consumes one more
    address and preserves the members' boot and restart resources. -/
theorem bootWithReadProxy [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [_root_.Perennial.crypto.internal.fips140.sha256.Assumptions]
    (p : GoString) (count : Nat) (hplain : plainEndpoint p)
    (σp : state) (Hbp : (extLocal Fs.fsExt σp.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (σs σc σn : List state)
    (Hp : BootPremises d σs σc σn) (hdisk : BackupDiskStart d σc)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    -- (mainarm) `embed`'s initializer, now part of the server's, and every member's second arm
    (hhost : netutil.GetDefaultHost.law) (hEM : distMainArmMaint.law) (hSnap : distMainArmSnap.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ p :: d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (readlaunch.stable d p count σc σn σp)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ readlaunch.stable d p count σc σn σp, Ps j := by
  intro G hb
  obtain ⟨hconn, hread⟩ := backupHashReceiver
  obtain ⟨boot, Hbf, Henv, _, _, _, _, Hbl⟩ := id Hp
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 60 := by unfold etcdSteps at hb; omega
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  iintro Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hpaddr, Hs⟩
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hn⟩
  imod kvFloorsFresh_alloc (GF := etcdDistGF) d.ids Hd.idsNodup.1 with ⟨%kf, %hkf, Hkf⟩
  imod (clusterStartDCC_forClients d Hd ha boot Hbf Henv Hfips Hmux hb kf hhost hEM hSnap)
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
  imod (etcd_start_stable_regs (GF := etcdDistGF) d Hd ha boot Hbf hrb hV EtcdGrove.rpctypesEtcdError_asTarget c Hc)
    $$ Hreg Hcf Hetcd Hmem Hlm Hma Hhc Hqc Hn with ⟨%ρ, Hregs, HO, HN⟩
  ihave #Hcap : authExpiryCap d.cfg.auth c.γk $$ []
  · iunfold authExpiryCap
    iintro !> %hf
    rw [ha] at hf; cases hf
  ihave Hfirst := Hfirst $$ Hcap
  imod (grpcproxy.proxyAddr_set ⊤ p c.γk) $$ Hreg Hpaddr with #Hproxy
  imod (etcdBootC_of_backupShares hconn hread d Hd σs σc σn Hp Hfips hdisk kf c Hmux boot Pc Hwp)
    $$ Hbackup Hfirst HO HN
    with ⟨%Pc', %Ps, %Hservers, %Hclients, Hboot, Hstable⟩
  iunfold kvNodeRegs at Hregs
  icases Hregs with ⟨%γr, #Hslots⟩
  ihave #HX : iprop(□ readlaunch.shared (G := G) (ρ := ρ) d p c.view) $$ []
  · imodintro
    iunfold readlaunch.shared
    isplitl []
    · iexact Hmem
    isplitl []
    · iExactEq Hproxy; rfl
    iunfold kvNodeRegs
    iexists γr
    imodintro
    iExactEq Hslots; rfl
  ihave ⟨%Ps', %Hclients', Hstable⟩ := readlaunch.routeBoot d Hd p count σc σn σp c.view rfl
    hplain EtcdGrove.rpctypesEtcdError_asTarget hV Henv.repliesFit Hfips
    (fun σ h => Hbl σ (List.mem_append_right _ h)) Hbp Ps Hclients $$ [$Hstable $HX]
  imodintro
  iexists Pc', Ps'
  isplitr
  · ipureintro; exact Hservers
  isplitr
  · ipureintro; exact Hclients'
  iframe Hboot Hstable

end Perennial.EtcdGrove.etcd_dist
end
