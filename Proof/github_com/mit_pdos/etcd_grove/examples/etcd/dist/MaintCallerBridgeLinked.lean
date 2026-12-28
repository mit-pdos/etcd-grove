/- A Maintenance member's one registered service supplies every ordinary
method with the original refusal flag. Project the endpoint facts and
lease slots needed by clients on different machines. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HealthAddr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMixedLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1500000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net client CorruptionCheck etcd_dist_client
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext]

section global
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

variable [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- A boot with the empty committed prefix and zero initial index only
uses the cluster name and KV view for Maintenance answers. -/
def viewHashAnswer (Γ : DistView) (r c : w64) (x : w32) : IProp GF :=
  match Γ.cl with
  | none => iprop(False)
  | some cl =>
    let lb (L : List EntryModel) := iprop(isCommittedLogLb cl (L.map EntryModel.toLE) ∗
      ⌜srvIdxOkW (W64 0) L⌝)
    iprop(∃ A B : List EntryModel, lb A ∗ lb B ∗
      ⌜mvcc.LogB (kvModel Γ.kv A) ∧ -1 ≤ sint.Z c ∧ sint.Z c ≤ sint.Z r ∧
        sint.Z r < (kvModel Γ.kv A).length ∧ sint.Z c ≤ crevOf Γ.kv B ∧
        x = mvcc.hashOfLog (kvModel Γ.kv A) (sint.Z c) (sint.Z r)⌝)

theorem viewHashAnswer_eq (c : ClusterNames) :
    viewHashAnswer (GF := GF) c.view = hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk := rfl

theorem maintAddrAt_view (kf : w64 → Option GName) (c : ClusterNames) (a : GoString) (mid : w64) :
    maintAddrAt (GF := GF) kf c a mid =
      etcdAddrAtMaintW a c.view none mid (viewHashAnswer c.view) (kvFloorSeen (kf mid)) := by
  rw [viewHashAnswer_eq]

theorem callerMembersAt_sub (Γ : DistView) {eps eps' : List GoString} (h : ∀ a ∈ eps', a ∈ eps) :
    callerMembersAt (Gg := G) eps Γ ⊢ callerMembersAt eps' Γ := by
  unfold callerMembersAt
  refine intuitionistically_of_intuitionistic.2.trans (BigSepL.bigSepL_intro fun k x hx => ?_)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (h x (List.mem_of_getElem? hx))
  exact intuitionistically_elim.trans (BigSepL.bigSepL_lookup hj)

theorem maintClientsAt_rotate (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) (i : Nat) :
    ([∗list] n ∈ cmsD d, maintAddrAt (GF := GF) kf c n.client n.id) ⊢
      callerMembersAt (rotateL (d.members.map Member.client) i) c.view := by
  iintro H
  iapply (callerMembersAt_sub c.view (fun _ h => mem_rotateL h))
  iapply maintClientsAt_callers kf c d $$ H

/-- Client access to a member and its floor via the methods of the
registered service. Members continue to own their exact table. -/
abbrev maintClientAt (kf : w64 → Option GName) (c : ClusterNames) (a : GoString) (mid : w64) : IProp GF :=
  maintCallerAt a c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) (kvFloorSeen (kf mid))

theorem maintClientAt_of_start (d : Deployment) (kf : w64 → Option GName) (c : ClusterNames) :
    ([∗list] n ∈ cmsD d, withHealth d kf (maintAddrAt (GF := GF) kf) c n.client n.id) ⊢
      [∗list] n ∈ cmsD d, withHealth d kf (maintClientAt (GF := GF) kf) c n.client n.id := by
  refine BigSepL.bigSepL_mono fun _ => ?_
  unfold withHealth
  iintro ⟨Ha, Hh⟩
  iframe Hh
  iapply maintCallerAt_of_exact $$ Ha

theorem maintClientAt_eps (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) :
    ([∗list] n ∈ cmsD d, maintClientAt (GF := GF) kf c n.client n.id) ⊢
      [∗list] a ∈ d.members.map Member.client, ∃ (mid : w64) (fl : Nat → IProp GF),
        maintCallerAt a c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) fl := by
  rw [cmsD_eq, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro Ha
  iexists _, _
  iexact Ha

theorem maintClientAt_callers (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) :
    ([∗list] n ∈ cmsD d, maintClientAt (GF := GF) kf c n.client n.id) ⊢
      callerMembersAt (d.members.map Member.client) c.view := by
  unfold callerMembersAt
  iintro Ha
  ihave H := maintClientAt_eps kf c d $$ Ha
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨%mid, %fl, Ha⟩
  iexists mid
  iapply callerAddrAt_of_maintCaller $$ Ha

/-- Each lease reader knows the actual member selected by the endpoint
and the lessor slot for that same member, even in a rotated list. -/
theorem maintClientsAt_lease [HasExt idIssueExt] [go_etcd_io.raft.v3.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions] (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed) :
    ([∗list] n ∈ cmsD d, maintClientAt (GF := GF) kf c n.client n.id) ∗
      ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ⊢
    [∗list] a ∈ d.members.map Member.client, leaseMember c.view a := by
  rw [cmsD_eq, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
  iintro ⟨#Hreg, #Hsl⟩
  ihave #Hsl := slots_members (GF := GF) d c $$ Hsl
  ihave #H : [∗list] m ∈ d.members,
      (maintClientAt (GF := GF) kf c m.client (memberId (go!"http://" ++ m.peer) d.token) ∗
        lease.lessorSlot (GF := GF) (c.ls (memberId (go!"http://" ++ m.peer) d.token))) $$ []
  · iapply BigSepL.bigSepL_sep_eqv.2
    isplitl []
    · iExactEq Hreg; rfl
    · iexact Hsl
  iapply (BigSepL.bigSepL_impl (Ψ := fun (_ : Nat) (m : Member) => leaseMember c.view m.client)) $$ H
  imodintro
  iintro %k %m %hk ⟨#Ha, #Hs⟩
  iunfold leaseMember
  isplitr
  · ipureintro
    apply Hd.addrs.2
    simp only [Deployment.addrs]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, List.mem_of_getElem? hk, by simp⟩)
  iexists memberId (go!"http://" ++ m.peer) d.token
  isplitl []
  · iapply callerAddrAt_of_maintCaller _ c.view _ (viewHashAnswer c.view) (kvFloorSeen (kf (memberId (go!"http://" ++ m.peer) d.token)))
    iExactEq Ha; rfl
  · iExactEq Hs; rfl

/-- The orchestrator receives the addresses in deployment order and
one common relation at every server, including after a restart. -/
theorem maintClientsAt_calls [HasExt idIssueExt] [go_etcd_io.raft.v3.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
    (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed) :
    ([∗list] n ∈ cmsD d, maintClientAt (GF := GF) kf c n.client n.id) ⊢
      maintCalls (Gg := G) d := by
  iintro #Hreg
  iunfold maintCalls
  iintro !> -
  iunfold maintShare
  iexists c.view, (hashAnswerOk (GF := GF) ⟨c.γ, [], W64 0⟩ c.γk)
  isplitr
  · ipureintro
    refine ⟨rfl, by simpa using Hd.members.1, ?_⟩
    intro a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    apply Hd.addrs.2
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, by simp⟩)
  isplitl []
  · iintro %L
    iapply (maintHashAgree_holds (hG := ⟨G, { L with goose_go_local_context := (inferInstance : GoLocalContext) }⟩) _ _)
  · iapply maintClientAt_eps kf c d $$ Hreg

/-- **The start's address facts and the right to disarm give the quota workload its part** (`quotaCalls`). -/
theorem quotaCalls_of_start [HasExt idIssueExt] [go_etcd_io.raft.v3.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
    (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed) :
    ([∗list] n ∈ cmsD d, maintClientAt (GF := GF) kf c n.client n.id) ∗ disarmPend c.γk ⊢
      quotaCalls (Gg := G) d c.view := by
  iintro ⟨#Hreg, Hdar⟩
  iunfold quotaCalls
  iintro -
  isplitl [Hdar]
  · iExactEq Hdar; rfl
  iunfold quotaRegs
  isplitr
  · ipureintro
    refine ⟨by simpa using Hd.members.1, ?_⟩
    intro a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    apply Hd.addrs.2
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, by simp⟩)
  ihave #H := maintClientAt_eps kf c d $$ Hreg
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨%mid, %fl, Ha⟩
  iexists mid, _, fl
  iexact Ha

/-- **The start's address facts give the health workload its members** (`healthCalls`): with kind 17 every member
serves its health endpoints (`health_served`), at the floor its `Range` is served at. -/
theorem healthCalls_of_start [HasExt idIssueExt] [go_etcd_io.raft.v3.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false) (kf : w64 → Option GName)
    (hkf : ∀ id ∈ d.ids, ∃ γ, kf id = some γ) (c : ClusterNames) :
    ([∗list] n ∈ cmsD d, withHealth d kf (maintClientAt (GF := GF) kf) c n.client n.id) ⊢
      healthCalls (Gg := G) d c.γk := by
  rw [cmsD_eq, BigSepL.bigSepL_map]
  iintro #H
  iunfold healthCalls
  iintro !> %hw
  obtain ⟨w, hw, hk⟩ := hw
  have hs := health_served Hd hw hk
  isplit
  rotate_left
  · iapply (bigSepL2_map_both (fun hep st => healthLocalAt (Gg := G) hep st) Member.health Member.mayStop d.members)
    iapply (BigSepL.bigSepL_impl (Ψ := fun (_ : Nat) (m : Member) => healthLocalAt (Gg := G) m.health m.mayStop)) $$ H
    imodintro
    iintro %k %m %hk #Hw
    iunfold withHealth at Hw
    icases Hw with ⟨-, #Hh⟩
    have hm := List.mem_of_getElem? hk
    obtain ⟨γ, hγ⟩ := hkf (memberId (go!"http://" ++ m.peer) d.token) (List.mem_map.2 ⟨m, hm, rfl⟩)
    isimp only [healthOf_member d Hd.idsNodup.1 m hm, healthFl_member d Hd.idsNodup.1 m hm, hγ, healthAddrAt, ha, Bool.false_or] at Hh
    ihave ⟨%γt, -, #Hp⟩ := Hh $$ %(hs m hm)
    iunfold healthLocalAt
    isplitl []
    · ipureintro
      exact addrOk_plainHostPort (health_addrOk Hd hm (hs m hm))
    iexists γt, some γ
    iexact Hp
  iapply (bigSepL2_map_both (fun ep hep => healthPeer (Gg := G) c.γk ep hep) Member.client Member.health d.members)
  iapply (BigSepL.bigSepL_impl (Ψ := fun (_ : Nat) (m : Member) => healthPeer (Gg := G) c.γk m.client m.health)) $$ H
  imodintro
  iintro %k %m %hk #Hw
  iunfold withHealth at Hw
  icases Hw with ⟨#Ha, #Hh⟩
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
  · iunfold maintClientAt at Ha
    iunfold maintCallerAt at Ha
    icases Ha with ⟨%σ, %Svc, #Ha, %hinc, -⟩
    iunfold healthRangeAt
    iexists σ, _
    isplitl []
    · iexact Ha
    ipureintro
    have he := hinc _ _ (etcdSvcMaintW_range _ _ _ _ _ rfl)
    rw [hγ] at he
    exact he
  · isimp only [healthOf_member d Hd.idsNodup.1 m hm, healthFl_member d Hd.idsNodup.1 m hm, hγ, healthAddrAt, ha, Bool.false_or] at Hh
    ihave ⟨%γt, #Ht, #Hp⟩ := Hh $$ %(hs m hm)
    iunfold healthHttpAt
    isplitl []
    · ipureintro
      exact addrOk_plainHostPort (health_addrOk Hd hm (hs m hm))
    iexists _, γt
    iframe Ht Hp

theorem callerLeaseMember_addr (Γ : DistView) (eps : List GoString) :
    ([∗list] a ∈ eps, leaseMember (Gg := G) Γ a) ⊢ callerMembersAt eps Γ := by
  unfold callerMembersAt leaseMember
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨-, %mid, Ha, -⟩
  iexists mid; iexact Ha

end global

section calls
variable [HasExt idIssueExt] [hG : HeapGS .hasLC GF] [go.Semantics]
  [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS]

/-- One endpoint and one slot witness all the method registrations
used by the workloads. The lease reader keeps the very same member id. -/
theorem maintAddrAt_calls (kf : w64 → Option GName) (c : ClusterNames) (a : GoString) (mid : w64) :
    maintAddrAt (G := hG.goose_globalGS) kf c a mid ⊢
      maintService c.γk (viewHashAnswer c.view) a ∗ kvViewAt a c.γk ∗
      callerAddrAt (Gg := hG.goose_globalGS) a c.view mid ∗
      ∃ σ : NetSlotGS, grpcStreamSvcAt (Gg := hG.goose_globalGS) (π := π) (σ := σ)
        a go!"/etcdserverpb.Watch/Watch" watchReqWire watchRespWire watchUpV
          (etcdWatchSpecV c.γk mid) := by
  rw [maintAddrAt_view]
  iintro #Ha
  ihave #Hcaller := callerAddrAt_of_maint a c.view mid (viewHashAnswer c.view) _ $$ Ha
  isplitl []
  · ihave #Hms := maintService_of_addr a c.view none mid (viewHashAnswer c.view) _ rfl $$ Ha
    iExactEq Hms; rfl
  isplitl []
  · ihave #Hkv := kvViewAt_of_callerAddr a c.view mid rfl $$ Hcaller
    iExactEq Hkv; rfl
  iframe Hcaller
  ihave Hs := watchReg_of_callerAddr a c.view mid rfl $$ Hcaller
  iExactEq Hs; rfl

/-- Exactly the KV field and the non-refusing RPCs a remote node's
transaction calls use, for any rotation of the real endpoints. -/
theorem maintNode_kvCalls (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) (i : Nat)
    (cl : Loc) (V : WEnv GF) :
    isNewClient cl (rotateL (d.members.map Member.client) i) V ∗ clientNoProxy cl ∗
      ([∗list] n ∈ cmsD d, maintAddrAt (G := hG.goose_globalGS) kf c n.client n.id) ⊢
    ∃ api : Loc, kvCallsAt cl api c.view := by
  iintro ⟨Hcl, Hnp, Hreg⟩
  ihave Hm := maintClientsAt_rotate kf c d i $$ Hreg
  ihave Hv := kvViewAt_of_callers c.view rfl _ $$ Hm
  iapply kvCallsAt_of_new cl _ V c.view $$ [$Hcl $Hnp $Hv]

theorem leaseRegs_of_callers {Req Rep : ProtoMsg GF} (eps : List GoString)
    (Γ : DistView) (M : w64 → Prop) (name : GoString) (S : w64 → GrpcSpec Req Rep)
    (S' : GrpcSpec Req Rep)
    (h : ∀ mid, M mid → etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid name =
      some (.unary ⟨Req.wire, Rep.wire, GrpcSpec.md (S mid), false⟩))
    (hw : ∀ mid, M mid → ∀ m Φ, S' m Φ ⊢ S mid m Φ)
    (hn : name ≠ go!"/etcdserverpb.KV/Range" := by decide) :
    ([∗list] a ∈ eps, ∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcRpcsMd eps name (GrpcSpec.md S') := by
  induction eps with
  | nil => iintro -; unfold isGrpcRpcsMd; itrivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      iintro H
      ihave Ha := (BigSepL.bigSepL_singleton (PROP := IProp GF)
        (Φ := fun _ (a : GoString) =>
          iprop(∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid))).1 $$ H
      unfold isGrpcRpcsMd
      iapply (leaseReg_of_callerAddr a Γ M name S S' h hw hn) $$ Ha
    | cons b bs =>
      iintro H
      icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, Hr⟩
      unfold isGrpcRpcsMd
      isplitl [Ha]
      · iapply (leaseReg_of_callerAddr a Γ M name S S' h hw hn) $$ Ha
      · iapply ih $$ Hr

end calls
end Perennial.EtcdGrove.etcd_dist
end
