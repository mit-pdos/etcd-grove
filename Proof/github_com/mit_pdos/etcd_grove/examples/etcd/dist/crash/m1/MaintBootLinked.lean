/- Boot the exact input deployment, including the Maintenance orchestrators. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintCallerBridgeLinked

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

omit [ExtSemantics clockExt] [ClockSemOk] in
theorem Deployment.authOff_of_maint {d : Deployment} (Hd : d.WellFormed)
    (hm : ¬ d.NoMaint) : d.cfg.auth = false := by
  cases ha : d.cfg.auth with
  | false => rfl
  | true =>
    exfalso
    apply hm
    rintro ⟨w, hw, he⟩
    rcases he with he | he | he
    · have h : W64 11 ∈ d.workloads.map (·.kind) := List.mem_map.mpr ⟨w, hw, he⟩
      rcases auth_class Hd ha with h5 | h6 | h12
      · rw [h5] at h; exact absurd h (by decide)
      · rw [h6] at h; exact absurd h (by decide)
      · rw [h12] at h; exact absurd h (by decide)
    · have h : W64 14 ∈ d.workloads.map (·.kind) := List.mem_map.mpr ⟨w, hw, he⟩
      rcases auth_class Hd ha with h5 | h6 | h12
      · rw [h5] at h; exact absurd h (by decide)
      · rw [h6] at h; exact absurd h (by decide)
      · rw [h12] at h; exact absurd h (by decide)
    · have h : W64 18 ∈ d.workloads.map (·.kind) := List.mem_map.mpr ⟨w, hw, he⟩
      rcases auth_class Hd ha with h5 | h6 | h12
      · rw [h5] at h; exact absurd h (by decide)
      · rw [h6] at h; exact absurd h (by decide)
      · rw [h12] at h; exact absurd h (by decide)

theorem etcdBootC_maint :
    EtcdBootCAt (fun d => ¬ d.NoMaint) := by
  intro _ _ _ _ _ _ _ _ _ d Hd hm σs σc σn Hp Hfips Hmux G hb
  have ha := Deployment.authOff_of_maint Hd hm
  obtain ⟨boot, Hbf, Henv, -⟩ := id Hp
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 60 := by unfold etcdSteps at hb; omega
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hn⟩
  imod (clusterStartDCC_maint d d Hd ha (lm := lmOf d) (Or.inr rfl) boot Hbf Henv Hfips Hmux hb (fun L => Skel.distCorruptLinks_law_holds L))
    $$ Hreg Hm with ⟨%c, %Pc, %Hc, #Hcf, Hetcd, #Hcs, #Hsl, %Hwp, Hfirst⟩
  isimp only [ha] at Hcf
  isimp only [ha, Bool.false_eq_true, ↓reduceIte] at Hetcd
  ihave #Hmem := maintClientsAt_callers c d $$ Hcs
  ihave #Hmem : membersAt (Gg := G) (d.members.map Member.client) c.view $$ [Hmem]
  · iExactEq Hmem; rfl
  ihave #Hlm := maintClientsAt_lease c d Hd $$ [$Hcs $Hsl]
  ihave #Hma := maintClientsAt_calls c d Hd $$ Hcs
  imod (etcd_start_stable (GF := etcdDistGF) d Hd ha boot Hbf hrb hV EtcdGrove.rpctypesEtcdError_asTarget c Hc)
    $$ Hreg Hcf Hetcd Hmem Hlm Hma Hn with ⟨%ρ, HO, HN⟩
  ihave #Hcap : authExpiryCap d.cfg.auth c.γk $$ []
  · iunfold authExpiryCap
    iintro !> %hf
    rw [ha] at hf; cases hf
  ihave Hfirst := Hfirst $$ Hcap
  iapply (etcdBootC_of_shares d Hd σs σc σn Hp Hfips Hmux boot Pc Hwp) $$ Hfirst HO HN

end Perennial.EtcdGrove.etcd_dist
end
