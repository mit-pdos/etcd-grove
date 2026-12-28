/- The all-stable result follows from the crash result on the same machines.
Keep the old boot helpers for deployments using the original service table
and the members-only boot used by Kubernetes.
The network model is closed-world: only the deployment's programs listen at its peer addresses (the net extension's
one protocol per address). Since narrow R1 (2026-12-21) the no-crash member's `Serve` (`Serve_dist.wp_proof`, over
`EtcdServer.leaseTimeToLive.specPeer`) rests on that instead of `EtcdEnv.leasePeers`; the premise stays in
the statements for the crash line's lease reads (`leaseTimeToLive.spec`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NoCrashTransfer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.Results

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.StartAuth
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AdequacyClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.AdequacyMember
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLawsLinked

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section clockGen
variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS etcdNetExtsC_hasClock
  etcdNetExtsC_hasReflect  -- (#99 gate (C)) the corruption checker's linked laws (`corruptLinks_law_holds`)

/-- **`EtcdBootNC` at the well-formed deployments of a class `P`**: the same start update and boot WPs,
with `P d` one more hypothesis. -/
def EtcdBootNCAt (P : Deployment → Prop) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (_Hd : d.WellFormed) (_HP : P d) (σs σc σn : List state)
    (_Hp : BootPremises d σs σc σn)
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    ∀ [GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ Ps : Nat → IProp etcdDistGF,
          ⌜∀ (i : Nat) (m : Expr × state), (machines d σs σc σn)[i]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps i)⌝ ∗
          [∗list] i ↦ _m ∈ machines d σs σc σn, Ps i

/-- **Named hypothesis (F7 S3): the `auth` workload's deployments boot** — `EtcdBootNC` at the deployments whose
one workload is `auth` (kind 5; with auth on, by `auth_class`). -/
abbrev EtcdAuthBootNC : Prop :=
  EtcdBootNCAt (fun d => d.workloads.map (·.kind) = [W64 5])

/-- **Named hypothesis (F7 S4): the `authLease` workload's deployments boot** — `EtcdBootNC` at the deployments
whose one workload is `authLease` (kind 6). -/
abbrev EtcdAuthLeaseBootNC : Prop :=
  EtcdBootNCAt (fun d => d.workloads.map (·.kind) = [W64 6])

/-- **Named hypothesis (#101 item 6): the `authAdmin` workload's deployments boot** — `EtcdBootNC` at the
deployments whose one workload is `authAdmin` (kind 12). -/
abbrev EtcdAuthAdminBootNC : Prop :=
  EtcdBootNCAt (fun d => d.workloads.map (·.kind) = [W64 12])

/-- **`EtcdBootNC` by the token provider**: auth off from `Hoff`; auth on, the deployment's one workload is
`auth`, `authLease` or `authAdmin` (`auth_class`), from `Ha`, `Hal` or `Haa`. -/
theorem etcdBootNC_of_split (Hoff : EtcdBootNCAt (fun d => d.cfg.auth = false))
    (Ha : EtcdAuthBootNC) (Hal : EtcdAuthLeaseBootNC) (Haa : EtcdAuthAdminBootNC) : EtcdBootNC := by
  intro gctx lctx sem srvA clA d Hd σs σc σn Hp Hfips Hmux G hb
  cases h : d.cfg.auth
  · exact Hoff d Hd h σs σc σn Hp Hfips Hmux hb
  · rcases auth_class Hd h with h5 | h6 | h12
    · exact Ha d Hd h5 σs σc σn Hp Hfips Hmux hb
    · exact Hal d Hd h6 σs σc σn Hp Hfips Hmux hb
    · exact Haa d Hd h12 σs σc σn Hp Hfips Hmux hb

/-- **The original service table boots**, by class (§27.2-27.4): the net extension's registry (`netProto_alloc`),
then the full start (`etcd_start_legacy` with auth off, `etcd_startAuth` for `[auth]`, F7 S14, `etcd_startAuthLease` for
`[authLease]`, F7 fork, `etcd_startAuthAdmin` for `[authAdmin]`, #101 item 6: the remote names `ρ` and every machine's share `startShares`), then each machine's boot WP
from its share: a member's by `server.member_boot_dist` at the lease mode `lmOf d` (using `lmOf_ne_mono` and
the shared expiry updates), an orchestrator's by `orchBootOther` and a client machine's by
`nodeBoot` (the dispatch's shares at the Go index, `orchShareF_at`/`nodeShareF_at`; the indices below `2 ^ 63` by
`workloads_length_le`/`nodeList_length_lt`). No hypothesis. -/
theorem etcdBootNCOffAuth_holds (hhost : netutil.GetDefaultHost.law) (hEMnc : server.distEtcdMainNC.law) :
    EtcdBootNCAt (fun d => (d.cfg.auth = false ∧ d.NoMaint) ∨ d.workloads.map (·.kind) = [W64 5] ∨
      d.workloads.map (·.kind) = [W64 6] ∨ d.workloads.map (·.kind) = [W64 12]) := by
  intro gctx lctx sem srvA clA d Hd HP σs σc σn Hp Hfips Hmux G hb
  obtain ⟨boot, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ := Hp
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 60 := by unfold etcdSteps at hb; omega
  have hsl : (servers d σs).length = d.members.length := by simp [servers, Hσs.1]
  have hcl : (clients d σc).length = d.workloads.length := by simp [clients, Hσc.1]
  have hnl : (nodeMachines d σn).length = d.nodeList.length := by simp [nodeMachines, Hσn.1]
  have hW := workloads_length_le Hd
  have hN := nodeList_length_lt Hd
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  imod (Or.elim HP
      (fun ha => etcd_start_legacy (GF := etcdDistGF) d ha.2 Hd ha.1 boot Hbf hrb hV EtcdGrove.rpctypesEtcdError_asTarget)
      (fun h56 => Or.elim h56 (fun h5 => etcd_startAuth (GF := etcdDistGF) d Hd h5 boot Hbf hrb)
        (fun h612 => Or.elim h612 (fun h6 => etcd_startAuthLease (GF := etcdDistGF) d Hd h6 boot Hbf hrb)
          (fun h12 => etcd_startAuthAdmin (GF := etcdDistGF) d Hd h12 boot Hbf hrb)))) $$ Hreg Hs
    with ⟨%ρ, HM, HO, HN⟩
  imodintro
  iexists startShares (GF := etcdDistGF) (ρ := ρ) d boot
  isplitr
  · ipureintro
    intro i m hm
    have hbl := Hbinlog m.2 (machines_env (List.mem_of_getElem? hm))
    unfold machines at hm
    rcases Nat.lt_or_ge i d.members.length with hi | hi
    · rw [List.getElem?_append_left (by simp [List.length_append]; omega),
        List.getElem?_append_left (by omega)] at hm
      unfold servers at hm
      rw [List.getElem?_mapIdx] at hm
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
      rw [startShares_member hi]
      obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
      have Hst := Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
        ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)
      exact server.member_boot_dist d Hd boot Hbf Henv Hfips Hmux (lmOf d) (lmOf_ne_mono d)
        i d.members[i] (List.getElem?_eq_getElem hi) σs[i] Hst
        (HEnv σs[i] (List.getElem_mem hiσ)) hbl
        -- (#99 gate (C)) the #99 premises, proved
        (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨inferInstance, atCtx L⟩)) hhost (fun L => hEMnc L)
    · rcases Nat.lt_or_ge i (d.members.length + d.workloads.length) with hi2 | hi2
      · obtain ⟨j, rfl⟩ : ∃ j, i = d.members.length + j := ⟨i - d.members.length, by omega⟩
        rw [List.getElem?_append_left (by simp [List.length_append]; omega),
          List.getElem?_append_right (by omega), hsl, Nat.add_sub_cancel_left] at hm
        unfold clients at hm
        rw [List.getElem?_mapIdx] at hm
        obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
        rw [startShares_orch (by omega), ← orchShareF_at d j (by omega)]
        apply orchBootOther d Hfips j σ hbl ρ
        intro _ w _ hw hk
        have hw' := List.mem_of_getElem? hw
        have h24 : W64 24 ∈ d.workloads.map (·.kind) := List.mem_map.mpr ⟨w, hw', hk⟩
        rcases HP with h | h | h | h
        · exact h.2.noBackup w hw' hk
        all_goals rw [h] at h24; exact absurd h24 (by decide)
      · obtain ⟨n, rfl⟩ : ∃ n, i = d.members.length + d.workloads.length + n :=
          ⟨i - (d.members.length + d.workloads.length), by omega⟩
        rw [List.getElem?_append_right (by simp [List.length_append]; omega), List.length_append, hsl, hcl,
          Nat.add_sub_cancel_left] at hm
        unfold nodeMachines at hm
        rw [List.getElem?_mapIdx] at hm
        obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
        have hn : n < d.nodeList.length := by
          have := (List.getElem?_eq_some_iff.1 hσ).1
          omega
        rw [startShares_node, ← nodeShareF_at d n (by omega)]
        exact nodeBoot d Hfips n σ hbl ρ
  · unfold machines
    iapply BigSepL.bigSepL_append.2
    isplitl [HM HO]
    · iapply BigSepL.bigSepL_append.2
      isplitl [HM]
      · iapply (cls_bigSepL_idx (startShares (GF := etcdDistGF) (ρ := ρ) d boot) d.members (servers d σs)
          hsl.symm) $$ HM
      · rw [hsl]
        iapply (cls_bigSepL_idx (fun j => startShares (GF := etcdDistGF) (ρ := ρ) d boot (j + d.members.length))
          d.workloads (clients d σc) hcl.symm)
        iapply (BigSepL.bigSepL_mono
          (Φ := fun j _ => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + j))
          (fun {j x} _ => by rw [Nat.add_comm])) $$ HO
    · rw [List.length_append, hsl, hcl]
      iapply (cls_bigSepL_idx
        (fun n => startShares (GF := etcdDistGF) (ρ := ρ) d boot (n + (d.members.length + d.workloads.length)))
        d.nodeList (nodeMachines d σn) hnl.symm)
      iapply (BigSepL.bigSepL_mono
        (Φ := fun n _ => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + d.workloads.length + n))
        (fun {n x} _ => by rw [Nat.add_comm])) $$ HN

/-- **Auth-off deployments without Maintenance boot** (every class but A and AL): `etcdBootNCOffAuth_holds`'s left
case. -/
theorem etcdBootNCOff_legacy (hhost : netutil.GetDefaultHost.law) (hEMnc : server.distEtcdMainNC.law) : EtcdBootNCAt (fun d => d.cfg.auth = false ∧ d.NoMaint) := by
  intro gctx lctx sem srvA clA d Hd ha σs σc σn Hp Hfips Hmux G hb
  exact etcdBootNCOffAuth_holds hhost hEMnc d Hd (Or.inl ha) σs σc σn Hp Hfips Hmux hb

/-- **`EtcdAuthBootNC` holds** (F7 S14): the `auth` class's deployments boot, `etcdBootNCOffAuth_holds`'s right
case (the start `etcd_startAuth`; the orchestrator's arm `MainReadyAuth`, the principal machines' `NodeMainAuth`). -/
theorem etcdAuthBootNC_holds (hhost : netutil.GetDefaultHost.law) (hEMnc : server.distEtcdMainNC.law) : EtcdAuthBootNC := by
  intro gctx lctx sem srvA clA d Hd h5 σs σc σn Hp Hfips Hmux G hb
  exact etcdBootNCOffAuth_holds hhost hEMnc d Hd (Or.inr (Or.inl h5)) σs σc σn Hp Hfips Hmux hb

/-- **`EtcdAuthLeaseBootNC` holds** (F7, option "(fork)"): the `authLease` class's deployments boot,
`etcdBootNCOffAuth_holds`'s third case (the start `etcd_startAuthLease`; the orchestrator's arm `RunAuthLease`,
`client/RunAuthLeaseLinked.lean`). -/
theorem etcdAuthLeaseBootNC_holds (hhost : netutil.GetDefaultHost.law) (hEMnc : server.distEtcdMainNC.law) : EtcdAuthLeaseBootNC := by
  intro gctx lctx sem srvA clA d Hd h6 σs σc σn Hp Hfips Hmux G hb
  exact etcdBootNCOffAuth_holds hhost hEMnc d Hd (Or.inr (Or.inr (Or.inl h6))) σs σc σn Hp Hfips Hmux hb

/-- **`EtcdAuthAdminBootNC` holds** (#101 item 6): the `authAdmin` class's deployments boot,
`etcdBootNCOffAuth_holds`'s fourth case (the start `etcd_startAuthAdmin`; the orchestrator's arm `RunAuthAdmin`,
`client/RunAuthAdminLinked.lean`). -/
theorem etcdAuthAdminBootNC_holds (hhost : netutil.GetDefaultHost.law) (hEMnc : server.distEtcdMainNC.law) : EtcdAuthAdminBootNC := by
  intro gctx lctx sem srvA clA d Hd h12 σs σc σn Hp Hfips Hmux G hb
  exact etcdBootNCOffAuth_holds hhost hEMnc d Hd (Or.inr (Or.inr (Or.inr h12))) σs σc σn Hp Hfips Hmux hb

/-- **The members alone boot, at the lease mode `.none`** (#89 step 3, for `k8s_robust_nocrash`'s malformed
deployments whose cluster is well-formed: there only the members run, so no lease is ever granted): for a
well-formed deployment of any class, from its addresses unset (the client machines' dropped), the net extension's
registry (`netProto_alloc`) and the cluster's start `clusterStartDC` at `.none` and `cretOf d`, every member's boot
WP by `server.member_boot_dist` at `.none`, whose lease premises are vacuous there. -/
theorem etcdMembersBootNC_none (hhost : netutil.GetDefaultHost.law) (hEMnc : server.distEtcdMainNC.law) [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (σs : List state) (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] (hb : receiptBound etcdDistGF ≤ etcdSteps) :
    ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
      ∃ Ps : Nat → IProp etcdDistGF,
        ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
          Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps i)⌝ ∗
        [∗list] i ↦ _m ∈ servers d σs, Ps i := by
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 60 := by unfold etcdSteps at hb; omega
  have hsl : (servers d σs).length = d.members.length := by simp [servers, Hσs.1]
  iintro Hs
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, -⟩
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  imod (clusterStartDC (GF := etcdDistGF) d Hd boot Hbf hrb lease.Mode.none (nomatch ·) (cretOf d)
      (cretOf_bootCfg Hd) (cretOf_auth Hd)) $$ Hreg Hm
    with ⟨%c, -, -, -, -, -, -, Hms⟩
  imodintro
  iexists (fun i => iprop(∃ c : ClusterNames,
    memberShareD (GF := etcdDistGF) c lease.Mode.none d (distPs d) (distCtxs d) boot i))
  isplitr
  · ipureintro
    intro i m hm
    unfold servers at hm
    rw [List.getElem?_mapIdx] at hm
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
    have hi : i < d.members.length := Hσs.1 ▸ hiσ
    have Hst := Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)
    exact server.member_boot_none d Hd boot Hbf Henv Hfips Hmux
      i d.members[i] (List.getElem?_eq_getElem hi) σs[i] Hst (HEnv σs[i] (List.getElem_mem hiσ))
      (Hbinlog σs[i] (List.getElem_mem hiσ)) (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨inferInstance, atCtx L⟩)) hhost (fun L => hEMnc L)
  · iapply (cls_bigSepL_idx (fun i => iprop(∃ c : ClusterNames,
      memberShareD (GF := etcdDistGF) c lease.Mode.none d (distPs d) (distCtxs d) boot i))
      d.members (servers d σs) hsl.symm)
    iapply (BigSepL.bigSepL_mono (Φ := fun i _ =>
      memberShareD (GF := etcdDistGF) c lease.Mode.none d (distPs d) (distCtxs d) boot i)
      (fun {k x} _ => by iintro H; iexists c; iexact H)) $$ Hms

end clockGen

section today
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS etcdNetExts_hasClock

/-- **`etcd_safe_nocrash` from the auth-off boot and the three auth classes' boots** (`etcdBootNC_of_split`, the
skeleton's bridge and malformed case). -/
theorem etcd_safe_nocrash_of_split (Hoff : EtcdBootNCAt (fun d => d.cfg.auth = false))
    (Ha : EtcdAuthBootNC) (Hal : EtcdAuthLeaseBootNC) (Haa : EtcdAuthAdminBootNC) (hhost : netutil.GetDefaultHost.law) :
    etcd_robust_nocrash.direct :=
  etcd_safe_nocrash_of_bootWF (etcdBootNC_of_split Hoff Ha Hal Haa) hhost

/-- The same deployment and environment as etcd_safe with every machine stable. -/
theorem etcd_safe_nocrash : etcd_robust_nocrash.spec :=
  -- mainarm (2026-12-28): over both of a member's arms; `netutil.GetDefaultHost.law_holds` from the approved axiom `netutil.GetDefaultHost.implOk`
  etcd_safe_nocrash_of_crash (etcd_safe_of_hostLaw netutil.GetDefaultHost.law_holds)

#print axioms etcd_safe_nocrash

end today

end etcd_dist
end EtcdGrove
end Perennial

end
