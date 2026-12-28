/- A direct workload calls RunMaint, RunPutGet and RunDurable on member
addresses. It never dispatches the deployment's workload list or calls
AuthEnable. The proof therefore uses an empty workload index for the disk
laws (the quota workload alone where the deployment has a database quota of
its own, which a well-formed one has only with it; #102 item 16). The server still checks the original deployment, including its Auth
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
    workloads := if d.cfg.quota = W64 0 then [] else [⟨W64 23, W64 0, W64 0⟩]
    nodes := if d.cfg.quota = W64 0 then [] else [[]] }

/-- In particular, the deployment received by every member is unchanged. -/
theorem Deployment.directPlan_input (d : Deployment) :
    d.directPlan.withClientPlan d = d := rfl

theorem Deployment.directPlan_wf {d : Deployment} (h : d.WellFormed) :
    d.directPlan.WellFormed := by
  obtain ⟨⟨t, ⟨hm, ht, hcfg, _, _⟩, hw⟩, hdisc⟩ := h
  have hq : d.cfg.quota = W64 0 ↔ t.cfg.quota = 0 := by
    have he := hcfg.2.2.2.2.2.2
    constructor
    · intro h; rw [h] at he; simpa using he.symm
    · intro h; rw [h] at he; word
  refine ⟨?_, fun hne => ⟨(hdisc hne).1, (hdisc hne).2.1, fun a ha hm => (hdisc hne).2.2 a ha
    ((List.mem_append.1 hm).elim (List.mem_append_left _) (fun h => absurd h (by
      simp only [Deployment.directPlan]; split <;> simp)))⟩⟩
  refine ⟨{t with
    cfg := {t.cfg with auth := false}
    workloads := if t.cfg.quota = 0 then [] else [.quota]
    nodes := if t.cfg.quota = 0 then [] else [[]] }, ?_, ?_⟩
  · refine ⟨hm, ht, ⟨hcfg.1, hcfg.2.1, hcfg.2.2.1, rfl, hcfg.2.2.2.2⟩, ?_, ?_⟩
    · by_cases h0 : t.cfg.quota = 0
      · simp only [Deployment.directPlan, hq.2 h0, h0, ↓reduceIte]; exact .nil
      · simp only [Deployment.directPlan]
        rw [if_neg h0, if_neg (fun h => h0 (hq.1 h))]
        refine .cons ?_ .nil
        simp only [typed.Workload.Encodes]
    · simp only [Deployment.directPlan, hq]
  obtain ⟨hne, hnames, hok, ha, hnodup, _, _, hids, hnz, hreserved, _, htoken, hs, _, _, _, _,
    _, hlen, hnlen, halen, htlen, _, _⟩ := hw
  have sub : ∀ a ∈ t.members.flatMap Member.addrs, a ∈ t.addrs :=
    fun a ha => List.mem_append_left _ ha
  have hs' : ({t.cfg with auth := false} : typed.ServerCfg).Supported := hs
  by_cases h0 : t.cfg.quota = 0
  all_goals
    (try simp only [h0] at hs')
    simp only [h0, ↓reduceIte, typed.Deployment.WellFormed, typed.Deployment.addrs, List.flatten_nil,
      List.flatten_cons, List.append_nil]
    refine ⟨hne, hnames, hok, fun a h => ha a (sub a h), hnodup.sublist (List.sublist_append_left _ _),
      rfl, ?_, hids, hnz, hreserved, ?_, htoken, hs', ?_, ?_, ?_, ?_, ?_, hlen, hnlen,
      fun a h => halen a (sub a h), htlen, ?_, ?_⟩
  all_goals simp [typed.Compatible, typed.Workload.nodeCount, typed.Workload.alone, typed.Workload.grantsLeases,
    typed.Workload.BoundsOk, typed.Workload.needsAuth, typed.Workload.needsHealth, h0]

theorem EtcdEnv.directPlan {d : Deployment} (h : EtcdEnv d) : EtcdEnv d.directPlan :=
  ⟨h.repliesFit, h.disk, h.leasePeers, h.peerRequests⟩

end Perennial.EtcdGrove.etcd_dist
