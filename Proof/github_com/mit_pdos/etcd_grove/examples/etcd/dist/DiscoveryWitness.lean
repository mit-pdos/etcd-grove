/-
**A deployment with a discovery service for the premises' witness** (discovery, 2026-12-28): the witness deployment, its members
given a discovery service of one member (`disc` at `10.79.0.1`), with the service's `BootFacts` (its member id is SHA-1's, evaluated by
the kernel, as `putget`'s witness's; the proofs are that file's and `BootFactsSat.lean`'s at the other member). A defs module. Lean-first
(no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PremiseWitness

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace discWitness

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver Robustness Fs

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdNetExts_hasClock

def name : GoString := go!"disc"
def token : GoString := go!"disc2"
def peerA : GoString := go!"10.79.0.1:2380"
def clientA : GoString := go!"10.79.0.1:2379"

/-- **The deployment**: the witness member and its workload, with a discovery service of one member. -/
def witnessDiscDeployment : Deployment :=
  { witnessDeployment with
      discovery := [⟨name, peerA, clientA, false, go!"", W64 0⟩]
      discoveryToken := token }

/-- The service's member's id: the first eight bytes, big-endian, of `sha1("http://10.79.0.1:2380disc2")`. -/
def discId : w64 := W64 3367033954212422417

/-- The member `NewMember` makes (`bootGo.memberOf`): its id, its peer URL, a voter, its name, no client
URLs. -/
def discMember : apply.MemberM := ⟨discId, [go!"http://" ++ peerA], false, name, [], false⟩

/-- Its context, `json.Marshal` of it. -/
def discCtx : List w8 := bootGo.memberJSON discMember

/-- **The bootstrap log**: one conf-change entry of term `1`, `proto.Marshal`'s bytes of
`ConfChange{Type: AddNode, NodeId: discId, Context: discCtx}`. -/
def discBoot : List LogEntry := [⟨W64 1, W32 1, ccBootWire discId discCtx⟩]

/-! ## The member id and context -/

/-- **The member id is SHA-1's**: the kernel evaluates `bootGo.sha1` (Perennial's `crypto.sha1.sha1`,
`bootGo.sha1_eq`), its message schedule's `for` loops restated as folds (`crypto.sha1.schedule_eq`; the
kernel does not reduce the loops' `forIn`, nor `List.mergeSort`'s well-founded recursion). -/
theorem discId_eq : bootGo.memberID [go!"http://" ++ peerA] token = discId := by
  unfold bootGo.memberID
  rw [List.mergeSort_singleton, List.flatten_singleton, bootGo.sha1_eq]
  unfold crypto.sha1.sha1 crypto.sha1.compress
  rw [show crypto.sha1.schedule = _ from funext crypto.sha1.schedule_eq]
  decide +kernel

theorem discMember_plain : membership.memberPlain discMember := by
  refine ⟨by decide +kernel, by decide +kernel, by simp [discMember]⟩

theorem discCtx_length : discCtx.length ≤ 200 := by
  have hq : ∀ s : List w8, (∀ c ∈ s, JsonScan.plainEnc c) →
      (models_lab.jsoncodec.jsonQuote s).length = s.length + 2 := by
    intro s hs; rw [models_lab.jsoncodec.jsonQuote_plain s hs]; simp
  have hd : (models_lab.jsoncodec.decU64 discId).length ≤ 20 := by
    unfold models_lab.jsoncodec.decU64
    exact etcd_putget_dist.decNat_length_le 19 _ (by unfold discId; decide +kernel)
  have hu := hq (go!"http://" ++ peerA) (discMember_plain.2.1 _ (List.mem_singleton_self _))
  have hn := hq name discMember_plain.1
  have hne : (name : GoString) ≠ [] := by decide +kernel
  simp only [discCtx, bootGo.memberJSON, discMember, membership.jsonStrSlice, membership.jsonStrs,
    Bool.false_eq_true, ↓reduceIte, hne, List.length_append, List.length_cons, List.length_nil, hu, hn]
  have h1 : (go!"http://" ++ peerA).length ≤ 30 := by decide +kernel
  have h6 : peerA.length ≤ 20 := by decide +kernel
  have h2 : (name : GoString).length ≤ 10 := by decide +kernel
  have h3 : (go!"\"id\":" : GoString).length ≤ 10 := by decide +kernel
  have h4 : (go!",\"peerURLs\":" : GoString).length ≤ 20 := by decide +kernel
  have h5 : (go!",\"name\":" : GoString).length ≤ 10 := by decide +kernel
  omega

/-! ## The bootstrap log's bytes decode -/

theorem discDecode : ccDecodeV1 (ccBootWire discId discCtx) = some ⟨W32 0, discId, discCtx, W64 0⟩ :=
  ccDecodeV1_bootWire discId discCtx (by have := discCtx_length; omega)

/-! ## `bootstrap`'s results -/

theorem discBootLog : BootLog [discId] [discCtx] discBoot := by
  refine ⟨rfl, by simp [discBoot], ?_⟩
  intro k e hk
  rcases k with _ | k
  · simp only [discBoot, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact ⟨discId, discCtx, rfl, rfl, rfl, rfl, discDecode⟩
  · simp [discBoot] at hk

theorem discBootCore : BootCore [discId] [discCtx] discBoot := by
  refine ⟨discBootLog, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · intro e he
    simp only [discBoot, LogEntry.toEntries, List.mapIdx_cons, List.mapIdx_nil, List.mem_singleton] at he
    subst he
    refine ⟨ccIdOf_of_decode discDecode, ?_⟩
    intro m hm
    rw [show (LogEntry.toEntryM _ _ : EntryM).Data' = ccBootWire discId discCtx from rfl, discDecode] at hm
    cases hm
    refine ⟨rfl, (GMap.elem_of_list_to_set _ _).2 (List.mem_singleton_self _), ?_, ?_⟩
    · exact bootGo.ccContextOf_memberJSON discMember discMember_plain
    · rw [show (⟨W32 0, discId, discCtx, W64 0⟩ : ConfChangeM).context = bootGo.memberJSON discMember from rfl,
        bootGo.ccMemberOf_memberJSON discMember discMember_plain rfl]
      rfl
  · have hm : bootMembers (LogEntry.toEntries discBoot 0) = [discMember] := by
      simp only [bootMembers, discBoot, LogEntry.toEntries, List.mapIdx_cons, List.mapIdx_nil,
        List.filterMap_cons, List.filterMap_nil]
      rw [show (LogEntry.toEntryM _ _ : EntryM).Data' = ccBootWire discId discCtx from rfl, discDecode]
      simp only [Option.map_some]
      show [membership.ccMemberOf (bootGo.memberJSON discMember)] = [discMember]
      rw [bootGo.ccMemberOf_memberJSON discMember discMember_plain rfl]
    rw [bootURLsOk, hm]
    refine ⟨?_, by simp⟩
    intro mm hmm u hu
    simp only [List.mem_singleton] at hmm
    subst hmm
    simp only [discMember, List.mem_singleton] at hu
    subst hu
    decide +kernel
  · intro id hid
    simp only [List.mem_singleton] at hid
    subst hid
    unfold discId; decide +kernel
  · intro e he
    simp only [discBoot, List.mem_singleton] at he
    subst he
    show (ccBootWire discId discCtx).length + 64 ≤ bootCtxMax
    have hv1 := varintEnc_length_w64 (uint.nat discId) (by simp [uint.nat]; exact discId.isLt)
    have hv2 := varintEnc_length_w64 discCtx.length (by have := discCtx_length; omega)
    have hl := discCtx_length
    rw [ccBootWire_bytes]
    by_cases hc : discCtx = []
    · simp only [hc, ↓reduceIte, List.length_append, List.length_cons, List.length_nil, bootCtxMax]
      omega
    · simp only [hc, ↓reduceIte, List.length_append, List.length_cons, List.length_nil, bootCtxMax]
      omega
  · intro k e id ctx he hi hc
    rcases k with _ | k
    · simp [discBoot] at he hi hc
      subst he hi hc
      rfl
    · simp [discBoot] at he

/-! ## The service's deployment -/

/-- The service's own deployment (`service_eq`). -/
def service : Deployment where
  members := [⟨name, peerA, clientA, false, go!"", W64 0⟩]
  token := token
  cfg := { compactorMode := [], retention := W64 0, snapCount := W64 10000, catchUp := W64 5000, auth := false,
           corruptCheckTime := W64 0, compactHashCheckTime := W64 0, initialCorruptCheck := false, quota := W64 0 }
  workloads := []
  nodes := []

theorem service_eq : witnessDiscDeployment.discoveryService = service := rfl

theorem discD_ids : service.ids = [discId] := by
  simp only [Deployment.ids, service, List.map_cons, List.map_nil]
  rw [← BootGoD.memberID_one, discId_eq]

/-- **The deployment passes Go's check.** -/
theorem discD_wf : service.WellFormed := by
  refine ⟨?_, fun h => absurd rfl h⟩
  refine ⟨⟨service.members, service.token, ⟨.off, 10000, 5000, false, 0⟩, [], []⟩, ⟨rfl, rfl, ?_, List.Forall₂.nil, rfl⟩, ?_⟩
  · unfold typed.ServerCfg.Encodes service; decide
  · have e : typed.Deployment.ids ⟨service.members, service.token, ⟨.off, 10000, 5000, false, 0⟩, [], []⟩ = [discId] := discD_ids
    have ha : typed.Deployment.addrs ⟨service.members, service.token, ⟨.off, 10000, 5000, false, 0⟩, [], []⟩ =
        [peerA, clientA] := rfl
    unfold typed.Deployment.WellFormed leaseIdsApart typed.maxMembers typed.maxLen typed.maxNameLen
    rw [e, ha]
    refine ⟨by simp [service], by simp [service], ?_, ?_, ?_, rfl, by simp, by simp, ?_, ?_, by simp, ?_, ?_, ?_,
      by simp, by simp, by simp, by simp, by simp [service], ?_, ?_, ?_, by simp⟩
    · intro m hm
      simp only [service, List.mem_singleton] at hm
      subst hm
      decide +kernel
    · intro a h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> decide +kernel
    · decide +kernel
    · simp only [List.mem_singleton, forall_eq]
      unfold discId; decide +kernel
    · simp only [List.mem_singleton, forall_eq]
      unfold discId; decide +kernel
    · show service.token ≠ []
      decide +kernel
    · show typed.ServerCfg.Supported ⟨.off, 10000, 5000, false, 0⟩
      decide
    · show typed.Compatible []
      decide
    · intro m hm
      simp only [service, List.mem_singleton] at hm
      subst hm
      decide +kernel
    · intro a h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> decide +kernel
    · show service.token.length ≤ 255
      decide +kernel

theorem discD_ps : distPs service = [discId] :=
  List.perm_singleton.1 ((BootGoD.distPs_perm discD_wf).trans (by rw [discD_ids]))

theorem discD_members : bootGo.members (distURLs service) service.token = [discMember] := by
  have hps := discD_ps
  unfold distPs bootGo.ps at hps
  obtain ⟨x, hx, -⟩ := List.map_eq_singleton_iff.1 hps
  have hmem : x ∈ bootGo.members (distURLs service) service.token := by rw [hx]; exact List.mem_singleton_self _
  rw [hx]
  obtain ⟨mm, hmm, rfl⟩ := (BootGoD.mem_members discD_wf (BootGoD.distURLs_initOf service) x).1 hmem
  simp only [service, List.mem_singleton] at hmm
  subst hmm
  simp only [BootGoD.memberD, discMember, service, List.cons.injEq, and_true]
  rw [← BootGoD.memberID_one, discId_eq]

theorem discD_ctxs : distCtxs service = [discCtx] := by
  unfold distCtxs bootGo.ctxs
  rw [discD_members]
  rfl


theorem discBootFacts : BootFacts witnessDiscDeployment.discoveryService discBoot := by
  rw [service_eq]
  show BootCore (distPs service) (distCtxs service) discBoot
  rw [discD_ps, discD_ctxs]
  exact discBootCore

/-- `witnessDeployment`, typed. -/
def witnessTyped : typed.Deployment :=
  ⟨witnessDeployment.members, witnessDeployment.token, ⟨.off, 10000, 5000, false, 0⟩, [.kv 2 20], witnessDeployment.nodes⟩

set_option synthInstance.maxSize 4096 in
/-- **The witness deployment without its service passes the deployment's check.** -/
theorem witnessDeployment_cwf : witnessDeployment.ClusterWellFormed := by
  refine ⟨witnessTyped, ⟨rfl, rfl, ?_, .cons ⟨rfl, by decide, by decide⟩ .nil, rfl⟩, ?_⟩
  · unfold typed.ServerCfg.Encodes witnessDeployment witnessTyped; decide
  · have e : witnessTyped.ids = [etcd_putget_dist.pgId] := satD_ids
    have ha : witnessTyped.addrs = [witnessMember.peer, witnessMember.client, go!"10.78.0.1:2379", go!"10.78.0.2:2379"] := rfl
    unfold typed.Deployment.WellFormed leaseIdsApart typed.maxMembers typed.maxLen typed.maxNameLen
    rw [e, ha]
    have hw : ∀ {p : typed.Workload → Prop}, p (.kv 2 20) → ∀ w ∈ witnessTyped.workloads, p w := by
      intro p h w hm; rw [List.mem_singleton.mp hm]; exact h
    have hm : ∀ {p : Member → Prop}, p witnessMember → ∀ m ∈ witnessTyped.members, p m := by
      intro p h m hm; rw [List.mem_singleton.mp hm]; exact h
    refine ⟨List.cons_ne_nil _ _, by decide +kernel, hm (by decide +kernel), ?_, by decide +kernel, rfl, ?_, by simp, ?_, ?_,
      ?_, by decide +kernel, ?_, ?_, hw (by decide), hw (fun h => by cases h), (fun h => by cases h), ?_, Nat.le_of_ble_eq_true rfl,
      hm (by decide +kernel), ?_, by decide +kernel, hw (fun h => by cases h), ?_⟩
    · intro a h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
    · intro p hp
      rw [List.mem_singleton.mp hp]; rfl
    · simp only [List.mem_singleton, forall_eq]
      unfold etcd_putget_dist.pgId; decide +kernel
    · simp only [List.mem_singleton, forall_eq]
      unfold etcd_putget_dist.pgId; decide +kernel
    · rintro ⟨w, hm, h⟩
      rw [List.mem_singleton.mp hm] at h; cases h
    · show typed.ServerCfg.Supported ⟨.off, 10000, 5000, false, 0⟩
      decide
    · show typed.Compatible [.kv 2 20]
      decide
    · intro h
      cases List.mem_singleton.mp h
    · intro a h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
    · exact ⟨fun h => (by cases List.mem_singleton.mp h), fun h => absurd rfl h⟩

/-- **The deployment passes the deployment's check.** -/
theorem witnessDiscDeployment_wf : witnessDiscDeployment.WellFormed :=
  ⟨witnessDeployment_cwf, fun h => ⟨discD_wf.1, by decide +kernel, by decide +kernel⟩⟩

end discWitness
end etcd_dist
end EtcdGrove
end Perennial

end
