module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RobustOffLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open authon
/-- In lease mode `.none`, the runtime lessor is unrestricted. The auth store
still has to be linked to the stable view of this member. -/
theorem memberUpAt_on_none (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (γl : GName) (Γ : DistView) :
    server.memberUpAt (GF := GF) true K s ρ E₀ lg γn mid .none γl true [] (serveLink true Γ mid) ⊢
      ∃ γa : auth.AuthNames, etcdstart.memberUpOnL s ρ E₀ lg γn mid γa .none γl ∗
        stableHist (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa := by
  iintro Hup
  iunfold server.memberUpAt at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hrs, #Hcvo, #Hreq, #Hrd, Hauth, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    -, #Hcca⟩
  simp only [Bool.cond_true, serveLink, serveAuthLink]
  icases Hauth with ⟨#Hlb, #Hstore, -, ⟨%γa, %ha, #Hhist, #Hlive⟩, -⟩
  iexists γa
  iframe Hhist Hlive
  rw [etcdstart.memberUpOnL_eq _ _ _ _ _ _ _ _ _ ρ.kv.au HE.2.1]
  iexists E, cfg, γw
  isplitr
  · ipureintro
    obtain ⟨henv, -, -, hlg, htr, hw, hl, -⟩ := HE
    exact ⟨henv, ha, hlg, htr, hw, hl⟩
  iframe Hpool Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hstore
  isplitr
  · iintro !> Htls
    iapply srvTLSId_false s $$ [$Htls $Hcca]
  iExactEq Hlrd
  rfl

/-- The auth-on RPC obligation at the stable address, specialized to the
lease-free service. The local store and lessor names are generation-specific. -/
abbrev Serve_dist.specOnLinkedNone : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView),
  Γ.auth = true → Γ.kv.lm = .none → leasePeersOk → (∀ a b, Γ.au a = Γ.au b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        server.kvServeCongr true ρ Γ⌝ ∗
      (∃ (γa : auth.AuthNames) (γl : GName), etcdstart.memberUpOnL s ρ E₀ lg γn mid γa Γ.kv.lm γl ∗
        stableHist (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa) ∗
      kvWlIsM Γ.auth Γ.kv none ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ none mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

theorem Serve_dist.atNone_of_linked (h : Serve_dist.specOnLinkedNone (GF := GF) (hG := hG)) :
    Serve_dist.specAtNone (GF := GF) (hG := hG) true := by
  intro _ _ π s a ρ E₀ lg γn mid Γ γl K ha hm hlp hinj
  wp_start_folded as ⟨Hz, %Hp, Hup, #Hpin, Ha⟩
  iapply (h s a ρ E₀ lg γn mid Γ ha hm hlp (hinj ha)) $$ [Hz Hup Ha]
  · iframe Hpkg Hz Ha Hpin
    isplitr
    · ipureintro; exact Hp
    rw [hm]
    icases memberUpAt_on_none K s ρ E₀ lg γn mid γl Γ $$ Hup with ⟨%γa, Hm⟩
    iexists γa, γl
    iexact Hm
  iintro !> %err -
  iapply HΦ
  ipureintro; trivial

end

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdNetExts_hasReflect etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock
  etcdFsSemOk

/-- The service obligation for an auth-on boot without leases. -/
abbrev Serve_dist.CrashOnLinkedNone : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
        Serve_dist.specOnLinkedNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)

/-- For a well-formed deployment with auth on, only the authLease workload
has a lease mode other than `.none`. -/
theorem lmOf_auth_nonrevocable {d : Deployment} (hd : d.WellFormed) (ha : d.cfg.auth = true)
    (hnr : lmOf d ≠ .revocable) : lmOf d = .none := by
  rcases auth_class hd ha with h | h
  · apply lmOf_none
    intro w hw
    have hw' : w.kind ∈ d.workloads.map (·.kind) := List.mem_map_of_mem hw
    rw [h, List.mem_singleton] at hw'
    rw [hw']
    decide
  · exact (hnr (lmOf_authLease h)).elim

section
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment)
    (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Henv : EtcdEnv d)
include boot Hbf Henv

/-- Robustness for every non-revocable deployment, given a service proof only
when the deployment is well formed and uses auth. -/
theorem etcd_safe_nonrevocable_of_linked
    (Hexp : (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (Hcls : d.WellFormed → lmOf d ≠ .revocable)
    (hServe : Serve_dist.CrashOnLinkedNone)
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps := by
  refine etcd_safe_nonrevocable_of_serve d boot Hbf Henv (fun _ => Hexp) Hcls ?_
    σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  intro hd ha
  rw [lmOf_auth_nonrevocable hd ha (Hcls hd)]
  intro _ _ _ _ _ _ _ _ _ G π L
  exact Serve_dist.atNone_of_linked (hG := ⟨G, atCtx L⟩) (hServe L)

end

/-- Auth-enabled deployments run either the lease-free auth workload or
authLease. The latter uses revocable leases. The boot proof handles all
three lease modes on the auth-disabled path. -/
theorem etcd_safe_of_auth_services
    (hNone : Serve_dist.CrashOn .none)
    (hLease : Serve_dist.CrashOn .revocable) : etcd_robust.spec := by
  intro _ _ _ _ _ d boot Hbf Henv Hexp σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  refine etcd_safe_modes_of_serve d boot Hbf Henv (fun _ => Hexp) ?_
    σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  intro hd ha
  by_cases hm : lmOf d = .revocable
  · rw [hm]; exact hLease
  rw [lmOf_auth_nonrevocable hd ha hm]
  exact hNone

end Perennial.EtcdGrove.etcd_dist
