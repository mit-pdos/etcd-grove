/- A direct workload calls RunMaint, RunPutGet and RunDurable on member
addresses. It never dispatches the deployment's workload list or calls
AuthEnable. The proof therefore uses an empty workload index for the disk
laws. The server still checks the original deployment, including its Auth
flag, and computes the same memberCfg from it. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA

@[expose] public section
namespace Perennial.EtcdGrove.etcd_dist

/-- Logical index for the workloads that run directly. All physical
configuration fields, the members, and their token stay fixed. -/
def Deployment.directPlan (d : Deployment) : Deployment :=
  { d with
    cfg := { d.cfg with auth := false }
    workloads := []
    nodes := [] }

/-- In particular, the deployment received by every member is unchanged. -/
theorem Deployment.directPlan_input (d : Deployment) :
    d.directPlan.withClientPlan d = d := rfl

theorem Deployment.directPlan_wf {d : Deployment} (h : d.WellFormed) :
    d.directPlan.WellFormed := by
  obtain ⟨t, ⟨hm, ht, hcfg, _, _⟩, hw⟩ := h
  refine ⟨{t with cfg := {t.cfg with auth := false}, workloads := [], nodes := [] }, ?_, ?_⟩
  · exact ⟨hm, ht, ⟨hcfg.1, hcfg.2.1, hcfg.2.2.1, rfl, hcfg.2.2.2.2⟩, .nil, rfl⟩
  obtain ⟨hne, hnames, hok, ha, hnodup, _, _, hids, hnz, hreserved, _, htoken, hs, _, _, _, _,
    _, hlen, hnlen, halen, htlen⟩ := hw
  have sub : ∀ a ∈ t.members.flatMap (fun m => [m.peer, m.client]), a ∈ t.addrs :=
    fun a ha => List.mem_append_left _ ha
  simp only [typed.Deployment.WellFormed, typed.Deployment.addrs, List.flatten_nil, List.append_nil]
  refine ⟨hne, hnames, hok, fun a h => ha a (sub a h), hnodup.sublist (List.sublist_append_left _ _),
    rfl, ?_, hids, hnz, hreserved, ?_, htoken, hs, ?_, ?_, ?_, ?_, ?_, hlen, hnlen,
    fun a h => halen a (sub a h), htlen⟩
  all_goals simp [typed.Compatible]

theorem EtcdEnv.directPlan {d : Deployment} (h : EtcdEnv d) : EtcdEnv d.directPlan :=
  ⟨h.underQuota, h.repliesFit, h.disk, h.leasePeers, h.peerRequests⟩

end Perennial.EtcdGrove.etcd_dist
