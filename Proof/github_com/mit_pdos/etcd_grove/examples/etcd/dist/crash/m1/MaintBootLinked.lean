/- Boot the exact input deployment, including the Maintenance orchestrators. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintCallerBridgeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain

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
    have h : w.kind ∈ d.workloads.map (·.kind) := List.mem_map.mpr ⟨w, hw, rfl⟩
    rcases auth_class Hd ha with h5 | h6 | h12
    · rw [h5] at h; rcases he with he | he | he <;> (rw [he] at h; exact absurd h (by decide))
    · rw [h6] at h; rcases he with he | he | he <;> (rw [he] at h; exact absurd h (by decide))
    · rw [h12] at h; rcases he with he | he | he <;> (rw [he] at h; exact absurd h (by decide))

/-- **The start's address facts give the health workload its members** (`healthCalls`): with kind 17 every member
serves its health endpoints (`health_served`), at the floor its `Range` is served at. -/
theorem healthCalls_of_start [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [go_etcd_io.raft.v3.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false) (kf : w64 → Option GName)
    (hkf : ∀ id ∈ d.ids, ∃ γ, kf id = some γ) (c : ClusterNames) :
    ([∗list] n ∈ cmsD d, withHealth d kf (maintAddrAt (GF := etcdDistGF) kf) c n.client n.id) ⊢
      healthCalls (Gg := G) d c.γk := by
  rw [cmsD_eq, BigSepL.bigSepL_map]
  iintro #H
  iunfold healthCalls
  iintro !> %hw
  obtain ⟨w, hw, hk⟩ := hw
  have hs := health_served Hd hw hk
  iapply (bigSepL2_map_both (fun ep hep => healthPeer (Gg := G) c.γk ep hep) Member.client Member.health d.members)
  iapply (BigSepL.bigSepL_impl (Ψ := fun (_ : Nat) (m : Member) => healthPeer (Gg := G) c.γk m.client m.health)) $$ H
  imodintro
  iintro %k %m %hk ⟨#Ha, #Hh⟩
  have hm := List.mem_of_getElem? hk
  obtain ⟨γ, hγ⟩ := hkf (memberId (go!"http://" ++ m.peer) d.token) (List.mem_map.2 ⟨m, hm, rfl⟩)
  iunfold healthPeer
  isplitr
  · ipureintro
    apply Hd.addrs.2
    simp only [Deployment.addrs]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, by simp⟩)
  iexists some γ
  isplitl []
  · iunfold maintAddrAt at Ha
    iunfold etcdAddrAtMaintW at Ha
    icases Ha with ⟨%σ, #Ha⟩
    iunfold healthRangeAt
    iexists σ, _
    isplitl []
    · iexact Ha
    ipureintro
    rw [etcdSvcMaintW_range _ _ _ _ _ rfl, hγ]
    rfl
  · isimp only [healthOf_member d Hd.idsNodup.1 m hm, hγ, healthAddrAt, ha] at Hh
    ihave ⟨%γt, #Ht, #Hp⟩ := Hh $$ %(hs m hm)
    iunfold healthHttpAt
    isplitl []
    · ipureintro
      exact addrOk_plainHostPort (health_addrOk Hd hm (hs m hm))
    iexists γt
    iframe Ht Hp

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
  imod kvFloorsFresh_alloc (GF := etcdDistGF) d.ids Hd.idsNodup.1 with ⟨%kf, %hkf, Hkf⟩
  imod (clusterStartDCC_maint d d Hd ha (lm := lmOf d) (Or.inr rfl) boot Hbf Henv Hfips Hmux hb kf (fun L => Skel.distCorruptLinks_law_holds L))
    $$ Hreg [Hkf] Hm with ⟨%c, %Pc, %Hc, #Hcf, Hetcd, #Hcs, #Hsl, %Hwp, Hfirst⟩
  · iapply kvFloorsFresh_idx d.members d.ids (by simp [Deployment.ids]) kf
    iexact Hkf
  ihave #Hhc := healthCalls_of_start d Hd ha kf hkf c $$ Hcs
  ihave #Hcs := withHealth_addrs d kf (maintAddrAt (GF := etcdDistGF) kf) c (cmsD d) $$ Hcs
  isimp only [ha] at Hcf
  isimp only [ha, Bool.false_eq_true, ↓reduceIte] at Hetcd
  ihave #Hmem := maintClientsAt_callers kf c d $$ Hcs
  ihave #Hmem : membersAt (Gg := G) (d.members.map Member.client) c.view $$ [Hmem]
  · iExactEq Hmem; rfl
  ihave #Hlm := maintClientsAt_lease kf c d Hd $$ [$Hcs $Hsl]
  ihave #Hma := maintClientsAt_calls kf c d Hd $$ Hcs
  imod (etcd_start_stable (GF := etcdDistGF) d Hd ha boot Hbf hrb hV EtcdGrove.rpctypesEtcdError_asTarget c Hc)
    $$ Hreg Hcf Hetcd Hmem Hlm Hma Hhc Hn with ⟨%ρ, HO, HN⟩
  ihave #Hcap : authExpiryCap d.cfg.auth c.γk $$ []
  · iunfold authExpiryCap
    iintro !> %hf
    rw [ha] at hf; cases hf
  ihave Hfirst := Hfirst $$ Hcap
  iapply (etcdBootC_of_shares d Hd σs σc σn Hp Hfips Hmux boot Pc Hwp) $$ Hfirst HO HN

end Perennial.EtcdGrove.etcd_dist
end
