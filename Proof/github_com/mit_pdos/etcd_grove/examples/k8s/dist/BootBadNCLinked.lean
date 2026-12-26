/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the malformed deployments' boots, with no crash (moved out of `BootBadLinked.lean`, 2026-12-25)

`k8sBootNCBad_holds` and `k8s_safe_nocrash_of_bootWF`, unchanged. They apply etcd-dist's no-crash boots, which the crash theorem (`CrashBootLinked.lean`) does not
need. A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootBadLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.k8s

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- **`K8sBootNCBad`** (see the file header): the k8s machines by `orchBootBad`/`nodeBootBad`; the members by
the members-only boot at `.none` at `d.cluster` when it is well-formed (`etcdMembersBootNC_none`), by
`etcdBootNCBad_holds` otherwise. -/
theorem k8sBootNCBad_holds : K8sBootNCBad := by
  intro gctx lctx sem srvA k8sA d Hd σs σo σn Hp Hfips Hmux G hb
  obtain ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv, Hbinlog⟩ := Hp
  have Hk : ∀ m : Expr × state, (extLocal Fs.fsExt m.2.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
      ((∃ j σ, m = (orchProg d j, σ)) ∨ (∃ n σ, m = (nodeProg d n, σ))) →
      Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps m.1 m.2
        (iprop(True) : IProp etcd_dist.etcdDistGF) := by
    rintro m hbl (⟨j, σ, rfl⟩ | ⟨n, σ, rfl⟩)
    · exact orchBootBad d Hd Hfips j σ hbl
    · exact nodeBootBad d Hd Hfips n σ hbl
  by_cases Hc : d.cluster.WellFormed
  · have hba : badAddrs d = d.cluster.addrs := by simp [badAddrs, Hc]
    rw [hba]
    have HE := etcd_dist.etcdMembersBootNC_none d.cluster Hc boot Hbf Henv σs Hσs HEnv
      (fun σ hσ => Hbinlog σ (List.mem_append_left _ (List.mem_append_left _ hσ))) Hfips Hmux hb
    have e2 : machines d σs σo σn = etcd_dist.servers d.cluster σs ++
        (σo.mapIdx (fun j σ => (orchProg d j, σ)) ++ σn.mapIdx (fun n σ => (nodeProg d n, σ))) := by
      simp only [machines, etcd_dist.servers, serverProg, List.append_assoc]
    have Hsh := shares_prefix (PROP := IProp etcd_dist.etcdDistGF) (A := Expr × state)
    iintro Hun
    imod HE $$ Hun with ⟨%Ps, %HPs, HPsL⟩
    imodintro
    iexists (fun i => if i < σs.length then Ps i else iprop(True))
    isplitr
    · ipureintro
      intro i m hm
      have hbl := Hbinlog m.2 (machines_env (List.mem_of_getElem? hm))
      rcases machines_split (σc := []) (σn' := []) hm with ⟨hi, hm'⟩ | ⟨hi, hk⟩
      · simp only [hi, ite_true]
        have hl : i < (etcd_dist.servers d.cluster σs).length := by simpa [etcd_dist.servers] using hi
        simp only [etcd_dist.machines, List.append_assoc] at hm'
        rw [List.getElem?_append_left hl] at hm'
        exact HPs i m hm'
      · simp only [hi, ite_false]
        exact Hk m hbl hk
    · rw [e2]
      iapply (Hsh Ps _ [] _ σs.length (by simp [etcd_dist.servers]))
      rw [List.append_nil]
      iexact HPsL
  · have hba : badAddrs d = [] := by simp [badAddrs, Hc]
    rw [hba]
    iintro -
    imodintro
    iexists (fun _ => iprop(True))
    isplitr
    · ipureintro
      intro i m hm
      have hbl := Hbinlog m.2 (machines_env (List.mem_of_getElem? hm))
      rcases machines_split (σc := []) (σn' := []) hm with ⟨_, hm'⟩ | ⟨_, hk⟩
      · exact etcd_dist.etcdBootNCBad_holds d.cluster Hc σs [] [] Hfips
          (fun σ hσ => Hbinlog σ (List.mem_append_left _ (List.mem_append_left _ (by simpa using hσ)))) hb i m hm'
      · exact Hk m hbl hk
    · iapply bigSepL_true

/-- **`k8s_safe_nocrash` from the well-formed deployment's boot WPs alone**: the skeleton
`k8s_safe_nocrash_of_boot` with its malformed-deployment hypothesis discharged by `k8sBootNCBad_holds`.
Left: `K8sBootNC`. -/
theorem k8s_safe_nocrash_of_bootWF (HS : K8sBootNC) : k8s_robust_nocrash.spec :=
  k8s_safe_nocrash_of_boot HS k8sBootNCBad_holds

end k8s_dist
end EtcdGrove
end Perennial

end
