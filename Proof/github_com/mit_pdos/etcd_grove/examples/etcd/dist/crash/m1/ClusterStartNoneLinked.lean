/- The crashing members' start at lease mode `.none`, for every well-formed cluster (any class: auth on or
off, any workloads, a compactor): `clusterStartDCC_R_lx` at `.none`, with the real guarded member-disk
interface (`Stage1.realRGuarded`, its laws as `etcdBootCMode_of_serve` discharges them) and the served
protocol per auth mode (off: the canonical `Serve`; on: `Serve_dist.specAtOn_live`). The crash counterpart of
`etcdMembersBootNC_none`, for a deployment whose cluster is well formed but whose workloads need not be
(issue #92, `k8s_robust`). No axiom, no `sorry`. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshLawGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServerLinked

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

/-- **The crashing members' start at lease mode `.none`, for any well-formed cluster, whatever the members' programs** (`MemberProgOk`) (`clusterStartDCC_R` at
`.none`, without `lmOf d = .none` nor the workload assumption): the cluster's names, its facts and the KV/auth
views as `clusterStartDCC_R`'s, and each member's boot program crash-safe over every generation from some `Pc i`,
which its first start establishes. Over the server's assumptions only (no client program runs
on the machines of a deployment that uses it): the off-mode `Serve` is `Stage1.hServe`'s proof, which needs no more. -/
theorem clusterStartDCC_none_prog [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = []) (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm) `embed`'s initializer, now part of the server's, and every member's second arm
    (hhost : netutil.GetDefaultHost.law) (hEM : Skel.distMainArm.law)
    (prog : Nat → Expr) (hprog : ∀ i, MemberProgOk (G := G) d i (prog i)) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ (c : ClusterNames) (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF),
        ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = .none ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (prog i) env (Pc i)⌝ ∗
        [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) := by
  have hServe : ∀ L : GooseLocalGS etcdDistGF,
      Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) d.cfg.auth .none := by
    intro L
    cases d.cfg.auth
    · exact Serve_dist.offNone_of_canon (hG := ⟨G, atCtx L⟩) (Serve_dist.specCanonOffNone_of_kvNR
      (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (Serve_dist.kvNRim_law_of (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)))
    · exact Serve_dist.specAtOn_live (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) .none
  have hcs := clusterStartDCC_R_lx_prog (wt := false) (lm := .none) d Hd (Or.inl rfl) boot Hbf Henv Hfips Hmux Hrb
    (fun c i => Skel.ImgR.IB (Skel.Stage1.realRGuarded (G := G) d π boot c i))
    (fun c i hcret hprefix hs => by
      let a := Skel.Stage1.inputs Skel.Stage1.seamsX π boot c d i
      apply Skel.laws_imgR (Skel.Stage1.realRGuarded (G := G) d π boot c i) c d boot i
      exact Skel.X04.hypsGuarded_lx c d boot i a Hd hcret Hrb Henv (Or.inl rfl) hprefix hs hCL (stop := d.mayStopAt i)
        (hf := Skel.X04.newServerFresh_law_guarded_lx c d boot i a (fun _ _ _ _ => rfl)
          (fun _ _ _ _ => rfl) Hd hcret Hrb Henv (Or.inl rfl) hprefix hs Hfips hCL))
    (fun _ _ => rfl) hServe hCL hhost
    (fun c i hcret hprefix hs => Robust.MemberArms.ofDirect Hdisc (Classical.choice (hEM d d boot c i .none Hd hcret Hrb Henv (Or.inl rfl) hprefix hs Hfips Hmux))) prog hprog
  iintro #Hreg Hs
  imod hcs $$ [] Hreg Hs with ⟨%c, %Hc, #Hcf, Hetcd, #Hcs, #Hsl, %Hwp, Hfirst⟩
  · iapply discAt_none Hdisc
  imodintro
  iexists c, (fun i => Robust.memberPcView (GF := etcdDistGF)
    (Skel.ImgR.IB (Skel.Stage1.realRGuarded (G := G) d π boot c i)) c d boot i)
  isplitr
  · ipureintro; exact Hc
  iframe Hcf Hetcd Hcs Hsl
  isplitr
  · ipureintro; exact Hwp
  iapply Hfirst
  iunfold authExpiryCap
  iintro !> - %hrev
  exact absurd (Hc.2.1.symm.trans hrev) (by decide)

/-- `clusterStartDCC_none_prog` at the members' own programs. -/
theorem clusterStartDCC_none [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = []) (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm) `embed`'s initializer, now part of the server's, and every member's second arm
    (hhost : netutil.GetDefaultHost.law) (hEM : Skel.distMainArm.law) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ (c : ClusterNames) (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF),
        ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = .none ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg d i) env (Pc i)⌝ ∗
        [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) :=
  clusterStartDCC_none_prog d Hd Hdisc boot Hbf Henv Hfips Hmux Hrb hCL hhost hEM _ (memberProgOk_server d)

end Perennial.EtcdGrove.etcd_dist

end
