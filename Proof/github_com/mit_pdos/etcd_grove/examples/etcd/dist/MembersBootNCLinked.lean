/- **The members alone boot, at the lease mode `.none`, over both of a member's arms** (mainarm, 2026-12-28; plan piece J;
Lean-first). `etcdMembersBootNC_none` (`TopLevelRobustness.lean`, which this branch may not edit) with the two hypotheses
`server.member_boot_none` now takes: `netutil.GetDefaultHost.law` (`embed`'s initializer, which the server's runs) and
`server.distEtcdMainNC.law` (etcd's own `main` as the second arm, with no crash). The same proof. For `k8s_robust_nocrash`'s
malformed deployments (`k8s/dist/BootBadLinked.lean`); `etcdMembersBootNC_none` is this theorem once the laws are proved. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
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
  etcdNetExtsC_hasReflect

theorem etcdMembersBootNC_none_of (hhost : netutil.GetDefaultHost.law) (hEMnc : server.distEtcdMainNC.law)
    [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = []) (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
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
    exact server.member_boot_none d Hd Hdisc boot Hbf Henv Hfips Hmux
      i d.members[i] (List.getElem?_eq_getElem hi) σs[i] Hst (HEnv σs[i] (List.getElem_mem hiσ))
      (Hbinlog σs[i] (List.getElem_mem hiσ)) (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨inferInstance, atCtx L⟩))
      hhost (fun L => hEMnc L)
  · iapply (cls_bigSepL_idx (fun i => iprop(∃ c : ClusterNames,
      memberShareD (GF := etcdDistGF) c lease.Mode.none d (distPs d) (distCtxs d) boot i))
      d.members (servers d σs) hsl.symm)
    iapply (BigSepL.bigSepL_mono (Φ := fun i _ =>
      memberShareD (GF := etcdDistGF) c lease.Mode.none d (distPs d) (distCtxs d) boot i)
      (fun {k x} _ => by iintro H; iexists c; iexact H)) $$ Hms

end clockGen

end etcd_dist
end EtcdGrove
end Perennial
