/- Crash safety for a cluster with direct Maintenance clients and
optional concurrent key writers. Clients start by calling their generated entry
points on the same endpoints. Members run the ordinary crash program. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintDirectLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintClientListLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked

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
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS


/-- The server boot, Maintenance registration, calls, and restart path all use
the same member addresses and cluster names. Both values of d.cfg.auth
are covered. These direct programs never run an authentication workload,
so they do not enable authentication. -/
theorem etcd_robust_clientList [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = [])
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (xs : List (MixedClient × state)) (hu : (mixedPrefixes xs).Nodup)
    (hn : ∀ n σ, (MixedClient.durable n, σ) ∈ xs → 0 ≤ sint.Z n)
    (σs : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : ∀ σ ∈ (xs.map Prod.snd), ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ (xs.map Prod.snd), (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    -- (mainarm) `embed`'s initializer, now part of the server's, and every member's second arm
    (hhost : netutil.GetDefaultHost.law) (hEM : distMainArmMaint.law)
    :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (mixedClientList d xs) g
      etcdThreads etcdSteps := by
  refine etcdNetExts_robust_stall ?_
  have Hfs : ∀ m, m ∈ servers d σs ++ mixedClientList d xs →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact machines_fsInit (σc := []) (σn := []) Hσs.2 (by simp) (by simp) Hσs.1
        (by simpa [machines, clients, nodeMachines] using hm)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact Hσc x.2 (List.mem_map_of_mem hx)
  refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) d.addrs
    (servers d σs) (mixedClientList d xs) g etcdThreads etcdSteps 0 (Nat.zero_le _)
    Hd.addrs.1 Hd.addrs.2 Hfs (fun _ hb => ?_)
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, -⟩
  have hcs := clusterStartDCC_maint (lm := .none) d d.directPlan
    (Deployment.directPlan_wf Hd) rfl (Or.inl rfl) boot Hbf Henv.directPlan Hfips Hmux hb noFloor (fun L => Skel.distCorruptLinks_law_holds L) hhost
    (distMemberArmsMaint.ofDirect (d := d.directPlan) Hdisc hEM)
  rw [Deployment.directPlan_input] at hcs
  simp only [show d.directPlan.members = d.members from rfl, show cmsD d.directPlan = cmsD d from rfl,
    show d.directPlan.cfg.auth = false from rfl, Bool.false_eq_true, ↓reduceIte] at hcs
  imod hcs $$ [] Hreg [] Hm with ⟨%c, %Pc, %Hc, -, Hetcd, -, #Hcs, -, %Hwp, Hfirst⟩
  · iapply discAt_none (d := d.directPlan) Hdisc
  · iapply kvFloorsFresh_none d.members (memberIdD d.directPlan)
  ihave #Hcs := withHealth_addrs d.directPlan noFloor (maintAddrAt (GF := etcdDistGF) noFloor) c (cmsD d) $$ Hcs
  ihave Hcap : authExpiryCap false c.γk $$ []
  · iunfold authExpiryCap
    iintro !> %h
    exact absurd h Bool.false_ne_true
  ihave Hfirst := Hfirst $$ Hcap
  imod (mixedClientListBoot c d Hd Hfips boot Hbf Hc.1 xs hu hn
    (fun x h => Hbinlog x.2 (List.mem_append_right _ (List.mem_map_of_mem h)))) $$ [$Hcs $Hetcd] with ⟨%Ps, %Hclients, Hshares⟩
  have hsl : (servers d σs).length = d.members.length := by simp [servers, Hσs.1]
  have hst : ∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
      ∃ (hi : i < d.members.length), m = (serverProg d i, σs[i]'(by rw [Hσs.1]; exact hi)) ∧
        ServerStart d.members[i] σs[i] := by
    intro i m hm
    unfold servers at hm
    rw [List.getElem?_mapIdx] at hm
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
    have hi : i < d.members.length := by rw [← Hσs.1]; exact hiσ
    exact ⟨hi, rfl, Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)⟩
  imodintro
  iexists Pc, Ps
  isplitr
  · ipureintro
    intro i m hm
    obtain ⟨hi, rfl, -⟩ := hst i m hm
    exact Hwp i d.members[i] _ (List.getElem?_eq_getElem hi) (HEnv _ (List.getElem_mem _))
      (Hbinlog _ (List.mem_append_left _ (List.getElem_mem _)))
  isplitr
  · ipureintro; exact Hclients
  isplitl [Hfirst]
  · ihave Hfirst := (BigSepL.bigSepL_mono
      (Ψ := fun i _ => iprop(∀ (L : GooseLocalGS etcdDistGF) (σ : state),
        ⌜L.goose_go_local_context = lctx⌝ -∗
        ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
        ⌜∃ (hi : i < d.members.length), ServerStart d.members[i] σ⌝ -∗
        Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
        ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L))
      (fun {i m} hm => by
        iintro H %L %σ %hL %hth %hS Hfs Hgs
        obtain ⟨hi, hS⟩ := hS
        have hm' := List.getElem?_eq_some_iff.1 hm
        obtain ⟨-, rfl⟩ := hm'
        iapply H $$ %L %σ %hL %hth %hS Hfs Hgs)) $$ Hfirst
    ihave Hfirst := cls_bigSepL_idx _ d.members (servers d σs) hsl.symm $$ Hfirst
    iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hfirst
    iintro H %L %hL %hth Hfs Hgs
    obtain ⟨hi, rfl, hS⟩ := hst i m hm
    iapply H $$ %L %_ %hL %hth %(⟨hi, hS⟩ : ∃ (hi : i < d.members.length), ServerStart d.members[i] _) Hfs Hgs
  · iexact Hshares

/-- A Maintenance runner alongside both writer programs. -/
theorem etcd_robust_mixed [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = [])
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (loops rounds n : w64) (hn : 0 ≤ sint.Z n)
    (σs : List state) (σm σp σd : state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : ∀ σ ∈ [σm, σp, σd], ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ [σm, σp, σd], (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    -- (mainarm) `embed`'s initializer, now part of the server's, and every member's second arm
    (hhost : netutil.GetDefaultHost.law) (hEM : distMainArmMaint.law)
    :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (mixedClients d loops rounds n σm σp σd) g
      etcdThreads etcdSteps := by
  refine etcd_robust_clientList d Hd Hdisc boot Hbf Henv
    [(.maint loops rounds, σm), (.putget, σp), (.durable n, σd)] ?_ ?_ σs g Hσs Hσc HEnv Hbinlog Hfips Hmux hhost hEM
  · change [etcd_dist_client.putgetPfx, etcd_dist_client.durablePfx].Nodup; decide
  intro n' σ h
  simp at h
  exact h.1.symm ▸ hn

end Perennial.EtcdGrove.etcd_dist
end
