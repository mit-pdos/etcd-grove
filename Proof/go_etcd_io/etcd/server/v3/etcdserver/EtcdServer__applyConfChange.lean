/-
Proof of `Spec/.../EtcdServer__applyConfChange.lean` (D43 M5e, 2026-10-26; until then an axiom).
Its `v3 = false` case, the replayed `AddNode`, is R2d'a's (swap batch 1, 2026-11-06; until then
`ApplyConfChangeR.lean`'s `wp_proofRep`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyConfChange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ValidateConfigurationChange
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__AddMember
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__PromoteMember
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__RemoveMember
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustDeleteMemberFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustReadMembersFromBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.BackendHooks__SetConfState
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentApplyingIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__RemovePeer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__AddPeer
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__GetType
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__GetNodeId
public import Spec.encoding.json.Unmarshal
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_uber_org.zap.Bool
public import Spec.go_uber_org.zap.Error
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportFull
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestMemId
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver.cindex

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A conf change's `Context` field, borrowed (as `ValidateConfigurationChange`'s proof's). -/
theorem ownConfChange_context_acc' (p : Loc) (dq : DFrac) (m : ConfChangeM) :
    ownConfChange (GF := GF) p dq m ⊢ ∃ cs : GoSlice,
      p.[raftpb.ConfChange, go!"Context"] ↦{dq} cs ∗ cs ↦*□ m.context ∗
      (p.[raftpb.ConfChange, go!"Context"] ↦{dq} cs -∗ ownConfChange p dq m) := by
  unfold ownConfChange
  iintro H
  iNamed H
  iexists cs
  iframe HC Hcs
  iintro HC
  iexists pt, pn, pi, cs, uf
  simp only [named]
  isplitr
  · ipureintro; exact Hnn
  iframe
  iframe #

/-- An insert of a voter keeps the static side condition (the local member still in the cluster,
`localIn`, and in the map once inserted; #84 (ii), 2026-12-05: the members all voters). -/
theorem rcStatic_insert (U : w64 → Option (List GoString)) (k : w64) (l : Loc) (mm : apply.MemberM)
    (hmm : mm.isLearner = false) :
    ∀ lid ms mem rm, membership.rcStatic (GF := GF) U lid ms mem rm ⊢
      membership.rcStatic U lid (GMap.insert k l ms) (GMap.insert k mm mem) rm := by
  intro lid ms mem rm
  unfold membership.rcStatic
  iintro %h
  ipureintro
  refine ⟨?_, h.2.1, membership.allVoters_insert mem k mm h.2.2 hmm⟩
  unfold membership.localIn
  by_cases hk : k = lid
  · subst hk; left; rw [GMap.lookup_insert]; simp
  · rw [GMap.lookup_insert_ne _ _ hk]; exact h.1

/-- An insert keeps the dynamic side condition (it says nothing of the map). -/
theorem rcDyn_insert (γ : GName) (k : w64) (l : Loc) (mm : apply.MemberM) :
    ∀ lid ms mem rm, membership.rcDyn (GF := GF) γ lid ms mem rm ⊢
      membership.rcDyn γ lid (GMap.insert k l ms) (GMap.insert k mm mem) rm :=
  fun _ _ _ _ => .rfl

/-- The member a non-promotion of the committed log's policy adds is a voter (#84 (ii),
2026-12-05: `ccApplyOk`'s first arm; its second is a promotion). -/
theorem ccMemberAt_voter {cfg : GSet w64} {m : ConfChangeM} (hok : ccApplyOk cfg m)
    (hctx : membership.ccContextOf m.context = some (m.nodeId, false)) :
    (membership.ccMemberAt m).isLearner = false := by
  rcases hok.2.2 with h | h
  · exact h.2
  · rw [hctx] at h; simp at h

/-- A conf change's `NodeId` field, replaced (`cc.NodeId = new(raft.None)`). -/
theorem ownConfChange_nodeId_acc (p : Loc) (m : ConfChangeM) :
    ownConfChange (GF := GF) p (DFrac.own 1) m ⊢ ∃ pn : Loc,
      p.[raftpb.ConfChange, go!"NodeId"] ↦ pn ∗
      (∀ (pn' : Loc) (v : w64), p.[raftpb.ConfChange, go!"NodeId"] ↦ pn' -∗ cellRO pn' v -∗
        ownConfChange p (DFrac.own 1) { m with nodeId := v }) := by
  unfold ownConfChange
  iintro H
  iNamed H
  iexists pn
  iframe HN
  iintro %pn' %v HN #cN'
  iexists pt, pn', pi, cs, uf
  simp only [named]
  isplitr
  · ipureintro; exact Hnn
  iframe
  iframe #

/-- (2026-12-12, ledger 4d3ef33b1ec) **The lock's URL map from the cluster's backend field** (`clusterBeOnU`'s
version clause): the cluster at `U` in the static instance, the clause kept. -/
theorem clusterVa_staticGU (c : Loc) (U : w64 → Option (List GoString)) :
    (∃ (γcv : GName) (b : Bool), membership.isRaftClusterV (GF := GF) c γcv U ∗ membership.rcVerSh γcv b) ⊢
      (∃ (γcv : GName) (b : Bool), membership.isRaftClusterV c γcv U ∗ membership.rcVerSh γcv b) ∗
        membership.isRaftClusterGU c (membership.rcStatic U) U := by
  iintro ⟨%γcv, %b, #H, Hg⟩
  isplitl [Hg]
  · iexists γcv, b; iframe H Hg
  · rw [← (membership.isRaftClusterU_static c U).to_eq]
    unfold membership.isRaftClusterU
    iexists γcv; iexact H

/-- (2026-12-12, ledger 4d3ef33b1ec) **A boot member's peer URLs, from the directory** (`ccDirOk`): a voter `k`
whose boot URLs are `ss` has the directory's URLs `ss`, which `AddPeer` takes. -/
theorem ccDirOk_addPeer {γs : ServerRaftNames} {k0 : Nat} {A : List EntryModel} {γn : NetNames GF} {ps : List w64}
    (h : ccDirOk γs k0 A γn.dir ps)
    (k : w64) (hk : k ∈ γs.raft.cfg) (ss : List GoString)
    (hb : ((memBoot γs.raft.boot) !! k).map apply.MemberM.peerURLs = some ss) :
    γn.dir k = ss ∧ ss ≠ [] ∧ (∀ s ∈ ss, types.plainPeerURL s) ∧
      (∀ hh, go!"http://" ++ hh ∈ ss → (netRh γn).owner hh = k) ∧ (netRh γn).member k := by
  have hne := h.cfg k hk
  have hd : γn.dir k = ss := by
    have e := h.urls k hne
    rw [hb] at e
    exact (Option.some.inj e).symm
  refine ⟨hd, hd ▸ hne, fun s hs => h.net.2.2 k s (hd ▸ hs), fun hh hm => ?_, (netRh_member γn k).2 hne⟩
  rw [netRh_owner]
  exact netOwner_of_mem γn.dir h.net.2.1 k hh (hd ▸ hm)

/-- (2026-12-12, ledger 4d3ef33b1ec) **`AddPeer` of an `AddNode`'s node**: a known peer returns at once
(`AddPeer_known`), a new one is added (`AddPeer.spec`); the peers after are `ccPeersAfter`'s. -/
theorem addPeer_cc (hAddPeer : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (γn : NetNames GF) (t : Loc) (c : TrN GF) (prs : trIds) (lid : w64) (m : ConfChangeM)
    (bk : GMap GoString backend.BktData) (us : GoSlice) (dq : DFrac) (ss : List GoString)
    (hcl : c.lid = lid) (hlid : m.nodeId ≠ lid) (hty : m.type = W32 0)
    (hv : membership.ccValidOn bk m = true) (hnp : membership.ccIsPromote m.context = false)
    (hss : ss ≠ [] ∧ (∀ s ∈ ss, types.plainPeerURL s) ∧
      (∀ hh, go!"http://" ++ hh ∈ ss → (netRh γn).owner hh = m.nodeId) ∧ (netRh γn).member m.nodeId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
        trLive γn t c prs ∗ us ↦*{dq} ss }}
      (App (App (Val (t @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport.ty @!! go!"AddPeer")) (Val #m.nodeId))
        (Val #us))
    {{ RET #(); trLive γn t c (ccPeersAfter true lid m bk prs) ∗ us ↦*{dq} ss }} := by
  wp_start_folded as ⟨Hl, Hus⟩
  have hne1 : ¬ (m.type = W32 1 ∧ (true = false ∨ membership.ccValidOn bk m = true)) := by
    rw [hty]; rintro ⟨h, -⟩; exact absurd h (by simp)
  by_cases hp : m.nodeId ∈ prs
  · have e : ccPeersAfter true lid m bk prs = prs := by
      unfold ccPeersAfter
      rw [if_neg hne1, if_neg (fun h => h.2.2.2.2 hp)]
    rw [e]
    wp_apply (rafthttp.Transport.AddPeer_known γn t c prs m.nodeId us hp) $$ [Hl] as Hl
    · iframe #; iframe
    iapply HΦ
    iframe
  · have e : ccPeersAfter true lid m bk prs = prs ++ [m.nodeId] := by
      unfold ccPeersAfter
      rw [if_neg hne1, if_pos ⟨hty, Or.inr hv, hnp, hlid, hp⟩]
    rw [e]
    wp_apply (hAddPeer γn t c prs m.nodeId us dq ss hss.1 hss.2.1 hss.2.2.1 (by rw [hcl]; exact Ne.symm hlid)
      hss.2.2.2) $$ [Hl Hus] as ⟨Hl, Hus⟩
    · iframe #; iframe
    iapply HΦ
    iframe

/-- The members' buckets and `cluster` are disjoint (2026-11-02, the backend-auth-split stage). -/
private theorem memberBkts_not_cluster :
    ∀ n, membership.memberBkts n → n = go!"cluster" → False := by
  rintro n (rfl | rfl) h <;> simp at h

/-- The idle part of the cluster's buckets is that of the members' and of `cluster` (the
backend-auth-split stage). -/
private theorem clusterBkts_split (γB : backend.BNames) (r : GMap GoString backend.BktData) :
    backend.rbOwnIn (GF := GF) γB membership.clusterBkts r ⊣⊢
      iprop(backend.rbOwnIn γB membership.memberBkts r ∗ backend.rbOwnIn γB (· = go!"cluster") r) :=
  (backend.rbOwnIn_set (GF := GF) γB membership.clusterBkts
      (fun n => membership.memberBkts n ∨ n = go!"cluster") r (fun _ => Iff.rfl)).trans
    (backend.rbOwnIn_split (GF := GF) γB membership.memberBkts (· = go!"cluster") r
      memberBkts_not_cluster)

/-- A put into `members` leaves the buckets outside the cluster's (the backend-auth-split stage). -/
private theorem bkPut_members_off (bk : GMap GoString backend.BktData) (k v : GoString) :
    ∀ n, ¬ membership.clusterBkts n → bk.lookup n = (apply.bkPut bk go!"members" k v).lookup n := by
  intro n hn
  have hne : go!"members" ≠ n := fun e =>
    hn (e ▸ (Or.inl (Or.inl rfl) : membership.clusterBkts go!"members"))
  unfold apply.bkPut
  rw [GMap.lookup_insert_ne _ _ hne]

set_option hygiene false in
/-- `s.r.ApplyConfChange(cc)` of the change `cm` (`cc` read-only at it): the node's conf-change
contract with the view (`hccp` its `srvCCPre`), lent the apply side's half of the running token;
the answer `csp` (`Hcsp`) and the view after (`Hdvq`). -/
local macro "raft_cc " cm:term:max " with " hccp:term:max " boot " hcb:term:max " then " k:tactic : tactic => `(tactic| (
  iunfold dvCCPre at Hdvp
  icases Hdvp with ⟨#Hrnd, Hnc, #Hdl, Hrun⟩
  ihave #Hrnd := Hrnd
  iunfold srvRaftNodeCC at Hrnd
  icases Hrnd with ⟨%nd, #Hnd, #Hdcc⟩
  iunfold raftApplyCC at Hdcc
  icases Hdcc with ⟨%ni, %Hni, #HACC⟩
  wp_load
  rw [Hni]
  wp_pures
  wp_apply HACC $$ %(interface.mkOk (go.GoType.PointerType raftpb.ConfChange.ty) #cc) %$cm %ds %vw
      %k %e %mb %((1 : Qp).half) %$hccp %$hcb [Hnc Hrun]
    as %csp ⟨Hcsp, Hnc, Hrun⟩
  · iframe Hnc Hdl Hrun; simp only [ownConfChangeI]; iexists cc; iframe Hcc; ipureintro; rfl
  -- (S5) the membership raft answers is `mb` (I-N, member-start lead 14: until then the voters', by `raftApplyCC`'s
  -- row after)
  ihave Hdvq : dvCCPost (GF := GF) γs (some γn) k mb $$ [Hnc Hrun]
  · simp only [dvCCPost]; iframe Hnc Hrun
  clear $hccp
  $k))

/-- The steps `wp_auto` takes, one by one (in some contexts `wp_auto` reports no progress). -/
local macro "wsteps" : tactic => `(tactic| repeat (first | wp_pure | wp_load | wp_store | wp_alloc_auto))

set_option hygiene false in
/-- A failed validation, after raft's no-op: the consistent index stored, the error returned. -/
local macro "fail_tail" : tactic => `(tactic| (
  ihave #Pci : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wsteps
  icases Hlens $$ Hpre with ⟨Hap, Hpre'⟩
  wp_apply (hCAI ci i t) $$ [Hap] as Hap
  · iframe #; iframe
  ihave Hpre := Hpre' $$ Hap
  wsteps
  have hvf : membership.ccValidOn rs.bk m = false := Bool.eq_false_iff.mpr hv
  ihave Hwp := Hsci $$ Hpre %hvf
  rw [method_unfold (t := go.GoType.PointerType consistentIndex.ty) (m := go!"SetConsistentIndex")]
  wp_apply_core wp_wand $$ Hwp
  iintro %_v ⟨%Hv, Hadv⟩
  subst Hv
  wp_auto
  have hcr : ccRest true m rs = rs := by
    unfold ccRest; rw [ite_eq_right (fun h => hv h.2)]
  have hpa : ccPeersAfter true lid m rs.bk prs = prs := by
    unfold ccPeersAfter
    rw [if_neg (fun h => hv (h.2.resolve_left (by simp))), if_neg (fun h => hv (h.2.1.resolve_left (by simp)))]
  rw [hcr, hpa]
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iframe Hlr Hua Hdvq Hmr Hrt Hpl Htk
  isplitl [Hcs]
  · iexists { m with nodeId := W64 0 }, cs
    iframe Hcc Hcs
    isplitr
    · ipureintro; rfl
    iright
    ipureintro; exact ⟨by simpa using hv, rfl⟩
  try simp only [↓reduceIte]
  isplitl [Hmb Hcv Hnc Hcm Hvt Hal Hau Hle Hbef Hva]
  · iunfold srvRestOwnAtH; iunfold srvObjsOn; iunfold clusterBeOnU
    isplitl [Hmb Hcv Hnc Hcm Hvt]
    · iunfold srvRestOwnAt
      isplitl [Hmb Hcv]
      · iapply (clusterBkts_split d.γB rs.bk).2
        isplitl [Hmb]
        · iexact Hmb
        iexact Hcv
      isplitl [Hnc]
      · iexact Hnc
      isplitl [Hcm Hvt]
      · iframe Hcm Hvt
      ipureintro; exact Hmi
    iframe Hal Hau Hle
    iframe Hva
    iunfold clusterBeField
    iexists mbl, lgm
    iframe Hbef Hmbe Hmlg
    ipureintro; exact Hlgmnn
  iright
  iexact Hadv))

set_option hygiene false in
/-- A passed validation, after raft's change: `ep.confState`, the backend hooks' conf state, the
change's type. -/
local macro "succ_tail" : tactic => `(tactic| (
  wsteps
  icases Hcsp with ⟨%csm, Hcsp, %Hcsm⟩
  imod csPts_persist _ _ _ _ $$ Hcsp with #Hcsp
  ihave #Hcsok : ownCSM (GF := GF) csp DFrac.discard csm $$ []
  · iapply csPts_weaken; iexact Hcsp
  wp_apply (hSetCS bh ix lgh csp) $$ []
  · iframe #
    iunfold storage.csOkN; iright; iexists csm; iframe Hcsok
    ipureintro; exact csIdCount_simple_le csm _ (by rw [← Hmb]; exact Hcsm) HWs
  wp_apply (hGetType.1 cc _ m) $$ [] as -
  · iframe #
  rw [hty0, show decide ((W32 0 : w32) = W32 3) = false by simp]
  wsteps
  icases ownConfChange_context_acc' cc _ m $$ Hcc with ⟨%csl, HC, #Hcsl, Hcc'⟩
  wsteps
  irename «$r0» => Hcv
  wp_apply (hUnmarshal csl m.context DFrac.discard _ _ m.nodeId false hctx) $$ [Hcv]
    as %err ⟨%Herr, -, %v', %pus, Hcv, Hpus, Hcus, %Hv'⟩
  · iframe #; iframe
    -- a fresh `ConfigChangeContext`: zero
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  subst Herr
  obtain ⟨Hvid, Hvprom, Hpus, Hvlrn, Hvnm, Hvpn⟩ := Hv'
  ihave #Hcc := Hcc' $$ HC
  wsteps
  iStructNamed Hcv
  ihave %Hmnn := typedPointsto_not_null _ _ _ $$ Member
  iStructNamed Member
  ihave %Hra := typedPointsto_not_null _ _ _ $$ RaftAttributes
  ihave %Hat := typedPointsto_not_null _ _ _ $$ Attributes
  iStructNamed RaftAttributes
  iStructNamed Attributes
  wp_apply (hGetNodeId.1 cc _ m) $$ [] as -
  · iframe #
  rw [Hvid]
  simp only [_root_.decide_true, Bool.not_true]
  wsteps
  rw [Hvprom]
  wsteps
  rw [Hvlrn, Hvnm]
  subst Hpus
  imod membership.memberAt_of_owned («$r0_ptr».[go_etcd_io.etcd.server.v3.etcdserver.api.membership.ConfigChangeContext, go!"Member"]) 1 (membership.ccMemberAt m) _ _ Hmnn Hvpn Hra Hat $$ [ID PeerURLs IsLearner Name ClientURLs Hpus Hcus] with Hm
  · simp only [membership.ccMemberAt]
    iframe
  ihave #HbeSave : membership.beSaveOk
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
      («$r0_ptr».[go_etcd_io.etcd.server.v3.etcdserver.api.membership.ConfigChangeContext, go!"Member"]) (membership.ccMemberAt m)
      iprop(Pre ∗ srvRestPart secured E.authMode d.γB rs.bk ∗ (backend.rbCloseS d.γB (E.Pk d) iprop(Q ∗ srvRestPart secured E.authMode d.γB rs.bk) iprop(Post ∗ srvRestPart secured E.authMode d.γB rs.bk) PrW membership.clusterBkts rs.bk
          (apply.bkPut rs.bk go!"members" (apply.memberKey m.nodeId) (apply.memberEnc (membership.ccMemberAt m)))) ∗ apply.bkWT d ∗ apply.bkRT d ∗
        backend.rbPart d.γB membership.clusterBkts rs.bk)
      iprop(Post ∗ srvRestPart secured E.authMode d.γB rs.bk ∗ apply.bkRT d ∗ backend.rbOwnIn d.γB membership.clusterBkts (apply.bkPut rs.bk go!"members"
        (apply.memberKey m.nodeId) (apply.memberEnc (membership.ccMemberAt m)))) $$ []
  · iunfold membership.beSaveOk
    iintro !> %Φ' !> ⟨⟨Hp, Hnc, Hu, Hw, Ht, Hb⟩, Hmm⟩ HΦ'
    wp_apply (hSave.2 mbl lgm d (E.Pk d) E.f iprop(Pre ∗ srvRestPart secured E.authMode d.γB rs.bk) iprop(Q ∗ srvRestPart secured E.authMode d.γB rs.bk) iprop(Post ∗ srvRestPart secured E.authMode d.γB rs.bk) membership.clusterBkts rs.bk («$r0_ptr».[go_etcd_io.etcd.server.v3.etcdserver.api.membership.ConfigChangeContext, go!"Member"]) (membership.ccMemberAt m) W PrW (Or.inl (Or.inl rfl)) Hmem Hmbt)
      $$ [Hp Hnc Hu Hw Ht Hb Hmm] as ⟨⟨Hpo, Hnc⟩, Ht, Hb, Hmm⟩
    · iframe #; iframe
      isplitr
      · ipureintro; exact Hlgmnn
      isplitr
      · ipureintro; exact Hfnn
      -- (I-R; D67 layer 4b, lead 9) the hook's run at the member save's lent read, as the caller gives it; the joint
      -- close's frame (codex-1's `Hnc`) passes through the lent triple
      rw [mvcc.api.hookRun_some _ _ _ _ _ Hfnn]
      iintro !> %rtx %rv %Φ !> ⟨HP, ⟨Hp, Hnc⟩, Hbl⟩ HΦ
      ihave #Hh := Hhook $$ %rtx %rv
      iapply Hh $$ [HP Hp Hbl] [Hnc HΦ]
      · iframe HP Hp Hbl
      inext
      iintro ⟨HQ, Hbl⟩
      iapply HΦ
      iframe HQ Hnc Hbl
    iapply HΦ'
    iframe
  simp only [ccMembRes]
  icases Hmr with ⟨#Hrc, %γn, %c, %ps, ⟨%Hcl, %HclS⟩, ⟨Hlive, Hback⟩, %Hmd, %Hdk⟩
  icases clusterVa_staticGU cl U $$ Hva with ⟨Hva, #HrcGU⟩
  have hU := HUrlc rfl hty0 hv
  ihave Hrb := (clusterBkts_split d.γB rs.bk).2 $$ [Hmb Hcv]
  · isplitl [Hmb]
    · iexact Hmb
    iexact Hcv
  ihave Hrb := backend.rbOwnIn_part (GF := GF) _ _ _ $$ Hrb
  wp_apply (hAdd cl (membership.rcStatic U) rs.mem _ (DFrac.own 1) (membership.ccMemberAt m) true lgc cid
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
    iprop(Pre ∗ srvRestPart secured E.authMode d.γB rs.bk ∗ (backend.rbCloseS d.γB (E.Pk d) iprop(Q ∗ srvRestPart secured E.authMode d.γB rs.bk) iprop(Post ∗ srvRestPart secured E.authMode d.γB rs.bk) PrW membership.clusterBkts rs.bk
          (apply.bkPut rs.bk go!"members" (apply.memberKey m.nodeId) (apply.memberEnc (membership.ccMemberAt m)))) ∗ apply.bkWT d ∗ apply.bkRT d ∗
      backend.rbPart d.γB membership.clusterBkts rs.bk)
    iprop(Post ∗ srvRestPart secured E.authMode d.γB rs.bk ∗ apply.bkRT d ∗ backend.rbOwnIn d.γB membership.clusterBkts (apply.bkPut rs.bk go!"members"
      (apply.memberKey m.nodeId) (apply.memberEnc (membership.ccMemberAt m))))
    U (rcStatic_insert _ _ _ _ (ccMemberAt_voter Hok hctx)) (Hsz hty0) (fun _ => hU.2))
    $$ [Hcm Hm Hbef Hpre Hnc Hupd Hwt Hrt Hrb]
    as ⟨Hbef, Hpost⟩
  · iframe #; iframe
    try simp only [↓reduceIte]
    iframe #
    iframe
  try simp only [↓reduceIte]
  icases Hpost with ⟨⟨Hpo, Hnc, Hrt, Hrb⟩, Hcm⟩
  icases membership.clusterMemIn_acc cl _ _ _ $$ Hcm with ⟨Hmh, Hcmb⟩
  ihave Hmh : membership.memberAt («$r0_ptr».[go_etcd_io.etcd.server.v3.etcdserver.api.membership.ConfigChangeContext, go!"Member"]) (1 : Qp).half (membership.ccMemberAt m) $$ [Hmh]
  · iExactEq Hmh
    rw [GMap.lookup_insert]; rfl
  iunfold membership.memberAt at Hmh
  icases Hmh with ⟨%Hmhnn, %pu, %cu, ID, PeerURLs, IsLearner, Name, ClientURLs, Hpus, Hcus, %Hmpn⟩
  wsteps
  wp_apply (hMID s lid) $$ []
  · iframe #
  have hidm : (membership.ccMemberAt m).id = m.nodeId := rfl
  by_cases hlid : m.nodeId = lid
  · wsteps
    rw [decide_eq_true hlid]
    simp only [Bool.not_true]
    wsteps
    ihave Hmh : membership.memberAt («$r0_ptr».[go_etcd_io.etcd.server.v3.etcdserver.api.membership.ConfigChangeContext, go!"Member"]) (1 : Qp).half (membership.ccMemberAt m) $$ [ID PeerURLs IsLearner Name ClientURLs Hpus Hcus]
    · iunfold membership.memberAt
      isplitr
      · ipureintro; exact Hmhnn
      iexists _, _
      simp only [membership.ccMemberAt]
      iframe
      try (ipureintro; exact Hmpn)
    ihave Hcm := Hcmb $$ [Hmh]
    · iExactEq Hmh
      rw [GMap.lookup_insert]; rfl
    ihave Hcm := membership.clusterMemIn_mem cl _ _ _ $$ Hcm
    try rw [hidm] at *
    have hcr : ccRest true m rs = ⟨apply.bkPut rs.bk go!"members" (apply.memberKey m.nodeId)
        (apply.memberEnc (membership.ccMemberAt m)), rs.mem.insert m.nodeId (membership.ccMemberAt m)⟩ := by
      rw [ccRest_add m rs (Or.inl hty0) (membership.ccIsPromote_of _ _ _ hctx) hv]
      rfl
    have hpa : ccPeersAfter true lid m rs.bk prs = prs := by
      unfold ccPeersAfter
      rw [if_neg (fun h => by rw [hty0] at h; exact absurd h.1 (by simp)),
        if_neg (fun h => h.2.2.2.1 hlid)]
    rw [hcr, hpa]
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iframe Hlr Hua Hdvq Hrt Hpl Htk
    isplitl [Hcsf]
    · iexists m, csp
      iframe Hcc
      isplitr
      · ipureintro; rfl
      isplitl [Hcsf]
      · iunfold epConfState
        iframe Hcsf
        iunfold epCsOk; iright; iexists csm; iframe Hcsok
        ipureintro; exact csIdCount_simple_le csm _ (by rw [← Hmb]; exact Hcsm) HWs
      ileft
      iunfold epCsIs
      iexists csm
      iframe Hcsok
      ipureintro; exact Hcsm
    isplitl [Hrb Hnc Hcm Hvt Hal Hau Hle Hbef Hva]
    · iunfold srvRestOwnAtH; iunfold srvObjsOn; iunfold clusterBeOnU
      isplitl [Hrb Hnc Hcm Hvt]
      · iunfold srvRestOwnAt
        simp only [apply.RestM.putIn_bk]
        isplitl [Hrb]
        · iexact Hrb
        isplitl [Hnc]
        · iapply (srvRestPart_congr (GF := GF) secured E.authMode d.γB rs.bk _
            (fun n hn => bkPut_members_off rs.bk _ _ n (restSet_ncl _ n hn))).1 $$ Hnc
        isplitl [Hcm Hvt]
        · iframe Hcm
          iapply (membership.clusterVerTie_mono (GF := GF) cl (apply.clusterVerIn_putMembers rs.bk _ _)) $$ Hvt
        ipureintro
        exact ⟨memIdOk_insert _ _ _ Hmi.1 rfl,
          by simpa only [apply.RestM.putIn_bk] using restPresent_putIn rs _ _ _ Hmi.2⟩
      isplitl [Hal]
      · -- (#89 piece E) a membership change leaves the alarm bucket
        iapply (srvAlarmTie_congr (GF := GF) al d.be (r := rs) (by
          simp only [apply.RestM.putIn_bk]
          exact (bkPut_members_off rs.bk _ _ _ alarm_ncl).symm)) $$ Hal
      iframe Hau Hle
      iframe Hva
      iunfold clusterBeField
      iexists mbl, lgm
      iframe Hbef Hmbe Hmlg
      ipureintro; exact Hlgmnn
    try simp only [↓reduceIte]
    isplitl [Hpo]
    · ileft; iexact Hpo
    try simp only [ccMembRes]
    iframe Hrc
    -- (2026-12-12, ledger 4d3ef33b1ec) the member ids after the insert: `ps`, and the node if it was absent (the boot
    -- batch's replay at a restart inside it)
    obtain ⟨ps', hmd', hdk'⟩ := ccDirOk_insert Hdk Hmd m.nodeId Hok.2.1 (membership.ccMemberAt m) rfl hU.1
    iexists γn, c, ps'
    iframe Hlive Hback
    ipureintro
    exact ⟨⟨Hcl, HclS⟩, hmd', hdk'⟩
  · wsteps
    rw [decide_eq_false hlid]
    simp only [Bool.not_false]
    ihave #Ptr : isPkgInit (PROP := IProp GF)
        pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
    · iPkgInit
    wsteps
    have hss := ccDirOk_addPeer Hdk m.nodeId Hok.2.1 _ hU.1
    wp_apply (addPeer_cc hAddPeer γn tl c prs lid m rs.bk pu _ _ Hcl hlid hty0 hv
      (membership.ccIsPromote_of _ _ _ hctx) hss.2) $$ [Hlive Hpus]
      as ⟨Hlive, Hpus⟩
    · iframe #; iframe
    wsteps
    ihave Hmh : membership.memberAt («$r0_ptr».[go_etcd_io.etcd.server.v3.etcdserver.api.membership.ConfigChangeContext, go!"Member"]) (1 : Qp).half (membership.ccMemberAt m) $$ [ID PeerURLs IsLearner Name ClientURLs Hpus Hcus]
    · iunfold membership.memberAt
      isplitr
      · ipureintro; exact Hmhnn
      iexists _, _
      simp only [membership.ccMemberAt]
      iframe
      try (ipureintro; exact Hmpn)
    ihave Hcm := Hcmb $$ [Hmh]
    · iExactEq Hmh
      rw [GMap.lookup_insert]; rfl
    ihave Hcm := membership.clusterMemIn_mem cl _ _ _ $$ Hcm
    try rw [hidm] at *
    have hcr : ccRest true m rs = ⟨apply.bkPut rs.bk go!"members" (apply.memberKey m.nodeId)
        (apply.memberEnc (membership.ccMemberAt m)), rs.mem.insert m.nodeId (membership.ccMemberAt m)⟩ := by
      rw [ccRest_add m rs (Or.inl hty0) (membership.ccIsPromote_of _ _ _ hctx) hv]
      rfl
    rw [hcr]
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iframe Hlr Hua Hdvq Hrt Hpl Htk
    isplitl [Hcsf]
    · iexists m, csp
      iframe Hcc
      isplitr
      · ipureintro; rfl
      isplitl [Hcsf]
      · iunfold epConfState
        iframe Hcsf
        iunfold epCsOk; iright; iexists csm; iframe Hcsok
        ipureintro; exact csIdCount_simple_le csm _ (by rw [← Hmb]; exact Hcsm) HWs
      ileft
      iunfold epCsIs
      iexists csm
      iframe Hcsok
      ipureintro; exact Hcsm
    isplitl [Hrb Hnc Hcm Hvt Hal Hau Hle Hbef Hva]
    · iunfold srvRestOwnAtH; iunfold srvObjsOn; iunfold clusterBeOnU
      isplitl [Hrb Hnc Hcm Hvt]
      · iunfold srvRestOwnAt
        simp only [apply.RestM.putIn_bk]
        isplitl [Hrb]
        · iexact Hrb
        isplitl [Hnc]
        · iapply (srvRestPart_congr (GF := GF) secured E.authMode d.γB rs.bk _
            (fun n hn => bkPut_members_off rs.bk _ _ n (restSet_ncl _ n hn))).1 $$ Hnc
        isplitl [Hcm Hvt]
        · iframe Hcm
          iapply (membership.clusterVerTie_mono (GF := GF) cl (apply.clusterVerIn_putMembers rs.bk _ _)) $$ Hvt
        ipureintro
        exact ⟨memIdOk_insert _ _ _ Hmi.1 rfl,
          by simpa only [apply.RestM.putIn_bk] using restPresent_putIn rs _ _ _ Hmi.2⟩
      isplitl [Hal]
      · -- (#89 piece E) a membership change leaves the alarm bucket
        iapply (srvAlarmTie_congr (GF := GF) al d.be (r := rs) (by
          simp only [apply.RestM.putIn_bk]
          exact (bkPut_members_off rs.bk _ _ _ alarm_ncl).symm)) $$ Hal
      iframe Hau Hle
      iframe Hva
      iunfold clusterBeField
      iexists mbl, lgm
      iframe Hbef Hmbe Hmlg
      ipureintro; exact Hlgmnn
    try simp only [↓reduceIte]
    isplitl [Hpo]
    · ileft; iexact Hpo
    try simp only [ccMembRes]
    iframe Hrc
    -- (2026-12-12, ledger 4d3ef33b1ec) the member ids after the insert: `ps`, and the node if it was absent (the boot
    -- batch's replay at a restart inside it)
    obtain ⟨ps', hmd', hdk'⟩ := ccDirOk_insert Hdk Hmd m.nodeId Hok.2.1 (membership.ccMemberAt m) rfl hU.1
    iexists γn, c, ps'
    iframe Hlive Hback
    ipureintro
    exact ⟨⟨Hcl, HclS⟩, hmd', hdk'⟩))

set_option maxHeartbeats 4000000 in
theorem EtcdServer.applyConfChange.wp_proof
    (hLogger : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hValid : membership.RaftCluster.ValidateConfigurationChange.spec (GF := GF) (hG := hG))
    (hAdd : membership.RaftCluster.AddMember.spec (GF := GF) (hG := hG))
    (hPromote : membership.RaftCluster.PromoteMember.spec (GF := GF) (hG := hG))
    (hRemove : membership.RaftCluster.RemoveMember.spec (GF := GF) (hG := hG))
    (hSave : schema.membershipBackend.MustSaveMemberToBackend.spec (GF := GF) (hG := hG))
    (hDelete : schema.membershipBackend.MustDeleteMemberFromBackend.spec (GF := GF) (hG := hG))
    (hRead : schema.membershipBackend.MustReadMembersFromBackend.spec (GF := GF) (hG := hG))
    (hSetCS : storage.BackendHooks.SetConfState.spec (GF := GF) (hG := hG))
    (hCAI : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hRemovePeer : rafthttp.Transport.RemovePeer.spec (GF := GF) (hG := hG))
    (hAddPeer : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hGetType : raftpb.ConfChange.GetType.spec (GF := GF) (hG := hG))
    (hGetNodeId : raftpb.ConfChange.GetNodeId.spec (GF := GF) (hG := hG))
    (hUnmarshal : encoding.json.Unmarshal.spec (GF := GF) (hG := hG))
    (hError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hBool : zap.Bool.spec (GF := GF) (hG := hG))
    (hZErr : zap.Error.spec (GF := GF) (hG := hG)) :
    EtcdServer.applyConfChange.spec (GF := GF) (hG := hG) := by
  intro secured PrW s cc ep m cs v3 ci ua E Ch γs Pre Q Post Adv i t γB cl rs d al st lp dv ds vw k mb e
    lg bh ix lgh tl lid prs lgc cid k0 A U Hok Hnp HRO Hpeer Hloc Hsz HUrlc Hcfg Hv3p
  cases v3
  · -- (R2d'a, swap batch 1) a replayed `AddNode`: `applyConfChange(cc, ep, false)`
    simp only [Bool.false_eq_true, ↓reduceIte]
    clear Hv3p Hloc
    -- (route B) the context's `IsPromote` flag `b`: a promotion when `true`
    obtain ⟨hty0, hin, b, hctx⟩ : m.type = W32 0 ∧ m.nodeId ∈ γs.raft.cfg ∧
        ∃ b, membership.ccContextOf m.context = some (m.nodeId, b) :=
      ⟨Hok.1, Hok.2.1, Hok.2.2.elim (fun h => ⟨false, h.1⟩) (fun h => ⟨true, h⟩)⟩
    wp_start as ⟨#Hlg, #Hlgnn, Hlr, #Hcl, #Hclg, #Hclgnn, #Hcid, Hcc, Hcs, #Hbh, #Hbhi, #Htr, #Hmid,
      Hmr, HRS⟩
    try wp_method_call
    try wp_call
    wp_auto
    wp_apply hLogger $$ [Hlr] as ⟨-, Hlr⟩
    · iframe Hlg; iframe #; iframe
    rw [HRO]
    iunfold srvRestOwnAtH at HRS
    iunfold srvRestOwnAt at HRS
    iunfold srvObjsOn at HRS
    iunfold clusterBeOnU at HRS
    iunfold clusterBeField at HRS
    icases HRS with ⟨⟨Hcb, Hnc, ⟨Hcm, Hvt⟩, %Hmi⟩, Hal, Hau, Hle, ⟨%mbl, %lgm, %Hlgmnn, Hbef, #Hmbe, #Hmlg⟩,
      Hva⟩
    ihave #Pmem : isPkgInit (PROP := IProp GF)
        pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
    · iPkgInit
    ihave #Prpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
    · iPkgInit
    ihave #Pjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
    · iPkgInit
    ihave #Pstor : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
    · iPkgInit
    -- `ValidateConfigurationChange(cc, false)`: `nil`, no read
    wp_apply (hValid cl cc (DFrac.own 1) (DFrac.own 1) m false
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
      iprop(True) (membership.membersOfBk rs.bk).1 (membership.membersOfBk rs.bk).2 (.inl hty0)
      (fun _ => ⟨_, _, hctx⟩))
      $$ [Hbef Hcc] as %err ⟨Hbef, Hcc, Herr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; iframe #; iframe
    try simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herr with %Herr
    subst Herr
    wp_pures
    wp_auto
    imod ownConfChange_persist _ _ _ $$ Hcc with #Hcc
    iunfold epConfState at Hcs
    icases Hcs with ⟨Hcsf, #Hcsok⟩
    wsteps
    -- `s.beHooks.SetConfState(ep.confState)`, the conf state kept
    wp_apply (hSetCS bh ix lgh cs) $$ []
    · iframe #
      iunfold epCsOk at Hcsok
      iunfold storage.csOkN
      icases Hcsok with (%h | ⟨%c, #Hc, %Hcn⟩)
      · ileft; ipureintro; exact h
      · iright; iexists c
        isplitl
        · iapply csPts_weaken; iexact Hc
        ipureintro; exact Hcn
    wp_apply (hGetType.1 cc _ m) $$ [] as -
    · iframe #
    rw [hty0, show decide ((W32 0 : w32) = W32 3) = false by simp]
    wsteps
    icases ownConfChange_context_acc' cc _ m $$ Hcc with ⟨%csl, HC, #Hcsl, Hcc'⟩
    wsteps
    irename «$r0» => Hcv
    wp_apply (hUnmarshal csl m.context DFrac.discard _ _ m.nodeId b hctx) $$ [Hcv]
      as %err ⟨%Herr, -, %v', %pus, Hcv, Hpus, Hcus, %Hv'⟩
    · iframe #; iframe
      -- a fresh `ConfigChangeContext`: zero
      ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst Herr
    obtain ⟨Hvid, Hvprom, Hpus, Hvlrn, Hvnm, Hvpn⟩ := Hv'
    ihave #Hcc := Hcc' $$ HC
    wsteps
    iStructNamed Hcv
    ihave %Hmnn := typedPointsto_not_null _ _ _ $$ Member
    iStructNamed Member
    ihave %Hra := typedPointsto_not_null _ _ _ $$ RaftAttributes
    ihave %Hat := typedPointsto_not_null _ _ _ $$ Attributes
    iStructNamed RaftAttributes
    iStructNamed Attributes
    wp_apply (hGetNodeId.1 cc _ m) $$ [] as -
    · iframe #
    rw [Hvid]
    simp only [_root_.decide_true, Bool.not_true]
    wsteps
    rw [Hvprom]
    cases b
    case true =>
      -- (route B) a replayed promotion: `PromoteMember(id, false)`, a log line under the
      -- cluster's lock; no `AddPeer`
      simp only [ccMembRes]
      icases Hmr with ⟨#Hrc, %γn, %c, %ps, %Hcl', Hlive, %Hmd, %Hdk⟩
      ihave ⟨%Uc, #HrcG⟩ := membership.isRaftCluster_staticG cl $$ Hrc
      wsteps
      wp_apply (hPromote cl (membership.rcStatic Uc) _ lgc cid) $$ []
      · iframe #
      wsteps
      iapply HΦ
      isplitr
      · ipureintro; rfl
      iframe Hlr
      isplitr
      · iexists m; iframe Hcc; ipureintro; rfl
      isplitl [Hcsf]
      · iunfold epConfState; iframe Hcsf Hcsok
      isplitl [Hlive]
      · iframe Hrc; iexists γn, c, ps; iframe Hlive; ipureintro; exact ⟨Hcl', Hmd, Hdk⟩
      iunfold srvRestOwnAtH; iunfold srvRestOwnAt; iunfold srvObjsOn; iunfold clusterBeOnU
      iframe Hcb Hnc Hcm Hvt Hal Hau Hle
      isplitr
      · ipureintro; exact Hmi
      iframe Hva
      iunfold clusterBeField
      iexists mbl, lgm
      iframe Hbef Hmbe Hmlg
      ipureintro; exact Hlgmnn
    wsteps
    rw [Hvlrn, Hvnm]
    subst Hpus
    imod membership.memberAt_of_owned («$r0_ptr».[go_etcd_io.etcd.server.v3.etcdserver.api.membership.ConfigChangeContext, go!"Member"]) 1 (membership.ccMemberAt m) _ _ Hmnn Hvpn Hra Hat $$ [ID PeerURLs IsLearner Name ClientURLs Hpus Hcus] with Hm
    · simp only [membership.ccMemberAt]
      iframe
    simp only [ccMembRes]
    icases Hmr with ⟨#Hrc, %γn, %c, %ps, %Hcl', ⟨Hlive, Hback⟩, %Hmd, %Hdk⟩
    ihave ⟨%Uc, #HrcG⟩ := (membership.isRaftCluster_static cl).1 $$ Hrc
    -- `AddMember(&ctx.Member, false)`: only a log line, under the cluster's lock
    wp_apply (hAdd cl (membership.rcStatic Uc) rs.mem _ (DFrac.own 1) (membership.ccMemberAt m) false lgc
      cid ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
      iprop(True) iprop(True) Uc (rcStatic_insert _ _ _ _ (ccMemberAt_voter Hok hctx)) (Hsz hty0)
      (fun h => absurd h Bool.false_ne_true)) $$ [Hcm Hm Hbef]
      as ⟨Hbef, Hpost⟩
    · iframe #; iframe
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    try simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hpost with ⟨Hcm, Hmh⟩
    iunfold membership.memberAt at Hmh
    icases Hmh with ⟨%Hmhnn, %pu, %cu, ID, PeerURLs, IsLearner, Name, ClientURLs, Hpus, Hcus, %Hmpn⟩
    wsteps
    wp_apply (hMID s lid) $$ []
    · iframe #
    -- the conclusion, after `AddPeer` or not
    by_cases hlid : m.nodeId = lid
    · wsteps
      rw [decide_eq_true hlid]
      simp only [Bool.not_true]
      wsteps
      iapply HΦ
      isplitr
      · ipureintro; rfl
      iframe Hlr
      isplitr
      · iexists m; iframe Hcc; ipureintro; rfl
      isplitl [Hcsf]
      · iunfold epConfState; iframe Hcsf Hcsok
      isplitl [Hlive Hback]
      · iframe Hrc; iexists γn, c, ps; iframe Hlive Hback; ipureintro; exact ⟨Hcl', Hmd, Hdk⟩
      iunfold srvRestOwnAtH; iunfold srvRestOwnAt; iunfold srvObjsOn; iunfold clusterBeOnU
      iframe Hcb Hnc Hcm Hvt Hal Hau Hle
      isplitr
      · ipureintro; exact Hmi
      iframe Hva
      iunfold clusterBeField
      iexists mbl, lgm
      iframe Hbef Hmbe Hmlg
      ipureintro; exact Hlgmnn
    · wsteps
      rw [decide_eq_false hlid]
      simp only [Bool.not_false]
      ihave #Ptr : isPkgInit (PROP := IProp GF)
          pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
      · iPkgInit
      wsteps
      wp_apply (rafthttp.Transport.AddPeer_known γn tl c prs m.nodeId _
        (Hpeer rfl hty0 hlid))
        $$ [Hlive] as Hlive
      · iframe #; iframe
      wsteps
      iapply HΦ
      isplitr
      · ipureintro; rfl
      iframe Hlr
      isplitr
      · iexists m; iframe Hcc; ipureintro; rfl
      isplitl [Hcsf]
      · iunfold epConfState; iframe Hcsf Hcsok
      isplitl [Hlive Hback]
      · iframe Hrc; iexists γn, c, ps; iframe Hlive Hback; ipureintro; exact ⟨Hcl', Hmd, Hdk⟩
      iunfold srvRestOwnAtH; iunfold srvRestOwnAt; iunfold srvObjsOn; iunfold clusterBeOnU
      iframe Hcb Hnc Hcm Hvt Hal Hau Hle
      isplitr
      · ipureintro; exact Hmi
      iframe Hva
      iunfold clusterBeField
      iexists mbl, lgm
      iframe Hbef Hmbe Hmlg
      ipureintro; exact Hlgmnn

  -- `ApplyBoth`: (2026-10-30, the repair) a view; an `AddNode` (static membership, D3)
  obtain ⟨Hkb, HγB, Hdv, Hdyn, Hmem, Hrem, Hmbt⟩ := Hv3p rfl
  simp only [↓reduceIte]
  obtain ⟨γn, rfl⟩ : ∃ n, dv = some n := Option.ne_none_iff_exists'.mp Hdv
  obtain ⟨Hccp, Hcb, Wm, Hmb, HWs⟩ := Hdyn γn rfl
  obtain ⟨hty0, hin, b, hctx⟩ : m.type = W32 0 ∧ m.nodeId ∈ γs.raft.cfg ∧
      ∃ b, membership.ccContextOf m.context = some (m.nodeId, b) :=
    ⟨Hok.1, Hok.2.1, Hok.2.2.elim (fun h => ⟨false, h.1⟩) (fun h => ⟨true, h⟩)⟩
  clear Hdyn Hdv Hloc
  wp_start as ⟨#Hlg, #Hlgnn, Hlr, #Hci, Hua, #Happ, #Hrn, #Hcl, HRS, #Hclg, #Hclgnn, #Hcid, Hdvp, Hcc, Hcs, #Hbh, #Hbhi,
    #Htr, #Hmid, Hmr, Hrt, %HmD, Hpl, Htk, #HbeRO, Hwt, ⟨%W, #HisBk⟩, #Hplh, %Hfnn, Hhook, Hupd,
    Hlens, Hsci, Hpre⟩
  wp_method_call
  wp_call
  wp_auto
  wp_apply hLogger $$ [Hlr] as ⟨-, Hlr⟩
  · iframe Hlg; iframe #; iframe
  -- the rest buckets, the members and the cluster's backend field
  subst HγB
  rw [HRO]
  iunfold srvRestOwnAtH at HRS
  iunfold srvRestOwnAt at HRS
  iunfold srvObjsOn at HRS
  iunfold clusterBeOnU at HRS
  iunfold clusterBeField at HRS
  icases HRS with ⟨⟨Hcl, Hnc, ⟨Hcm, Hvt⟩, %Hmi⟩, Hal, Hau, Hle, ⟨%mbl, %lgm, %Hlgmnn, Hbef, #Hmbe, #Hmlg⟩,
    Hva⟩
  -- (2026-11-02, the backend-auth-split stage) the members' buckets idle, for the read
  icases (clusterBkts_split d.γB rs.bk).1 $$ Hcl with ⟨Hmb, Hcv⟩
  iunfold srvBeRO at HbeRO
  icases HbeRO with ⟨%gx, %Pk, %Pr, #HisB, -, -, #HnoCl, %Hmhas, -⟩
  ihave #Pmem : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Psch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  -- the backend's read, by its contract
  ihave #HbeRead : membership.beReadOk
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
      iprop(backend.rbOwnIn d.γB membership.memberBkts rs.bk ∗ backend.bkRPool d.γB d.P d.be ∗
        threadTok)
      (membership.membersOfBk rs.bk).1 (membership.membersOfBk rs.bk).2 $$ []
  · iunfold membership.beReadOk
    iintro !> %Φ' !> ⟨Hmb, Hpl, Htk⟩ HΦ'
    wp_apply (hRead mbl lgm d (mvcc.api.mvccW gx) Pk Pr rs.bk HmD Hmhas.1 Hmhas.2) $$ [Hmb Hpl Htk]
      as %mp %rp ⟨Hpl, Htk, Hmb, Hmr, Hrm⟩
    · iframe #; iframe; ipureintro; exact Hlgmnn
    ihave Hmr := membership.membersReadT_read mp rs.bk $$ Hmr
    iapply HΦ'
    iframe
  have Hty : m.type = W32 0 ∨ m.type = W32 1 := .inl hty0
  have Hctx : m.type = W32 0 → ∃ i b, membership.ccContextOf m.context = some (i, b) :=
    fun _ => ⟨_, _, hctx⟩
  ihave #Prpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Pjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Pstor : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  -- the backend at the batch lock `E.Pk d` and its frozen hook `E.f` (R8: the caller's, in place of
  -- `mvcc.hookOk` from the uber applier), the hook's triple
  -- (I-R; D67 layer 4b, lead 9) the run at the member save's lent read, persistent (`f ≠ nil`)
  irevert Hhook
  rw [mvcc.api.hookRun_some _ _ _ _ _ Hfnn]
  iintro #Hhook
  wp_apply (hValid cl cc (DFrac.own 1) (DFrac.own 1) m true
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
    iprop(backend.rbOwnIn d.γB membership.memberBkts rs.bk ∗ backend.bkRPool d.γB d.P d.be ∗
      threadTok)
    (membership.membersOfBk rs.bk).1 (membership.membersOfBk rs.bk).2 Hty Hctx)
    $$ [Hbef Hcc Hmb Hpl Htk] as %err ⟨Hbef, Hcc, Hres⟩
  · simp only [↓reduceIte]; iframe #; iframe
  try simp only [↓reduceIte]
  icases Hres with ⟨⟨Hmb, Hpl, Htk⟩, %Herr⟩
  have Herr' : err = GoInterface.nil ↔ membership.ccValidOn rs.bk m = true := by
    rw [Herr]; unfold membership.ccValidOn; simp only [decide_eq_true_eq]; try exact Iff.rfl
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  by_cases hv : membership.ccValidOn rs.bk m = true
  · have he : err = GoInterface.nil := Herr'.2 hv
    subst he
    -- (route B) a validated change is no promotion (the premise `Hnp`)
    have hctx : membership.ccContextOf m.context = some (m.nodeId, false) := by
      cases b
      · exact hctx
      · exact absurd hv (by rw [Hnp rfl (membership.ccIsPromote_of _ _ _ hctx)]; simp)
    clear Herr Herr'
    wp_pures
    wp_auto
    imod ownConfChange_persist _ _ _ $$ Hcc with #Hcc
    iunfold epConfState at Hcs
    icases Hcs with ⟨Hcsf, #Hcsok0⟩
    have hccS : srvCCPre γs.raft.rule ds vw (.v1 m) k e mb := by
      have := Hccp
      unfold membership.ccRaftEff at this; rw [if_pos hv] at this; exact this
    have hcbS : srvCCBoot γs.raft.rule γs.raft.vs ds vw k e m := by
      have := Hcb
      unfold membership.ccRaftEff at this; rw [if_pos hv] at this; exact this
    ihave Hupd := Hupd $$ %hv
    raft_cc m with hccS boot hcbS then succ_tail
  · cases err with
    | nil => exact absurd (Herr'.1 rfl) hv
    | ok ei =>
      clear Herr Herr'
      wp_auto
      wp_apply hBool as %f1 -
      wp_apply hZErr as %f2 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply hError $$ []
      · iexact Hlgnn
      icases ownConfChange_nodeId_acc cc m $$ Hcc with ⟨%pn, HN, Hcc⟩
      wp_auto
      ipersist «$r0»
      ihave Hcc := Hcc $$ %«$r0_ptr» %(W64 0) HN []
      · iunfold cellRO; iright; iexact «$r0»
      imod ownConfChange_persist _ _ _ $$ Hcc with #Hcc
      have hcc0 : srvCCPre γs.raft.rule ds vw (.v1 { m with nodeId := W64 0 }) k e mb := by
        have := Hccp
        unfold membership.ccRaftEff at this; rw [if_neg hv] at this; exact this
      have hcb0 : srvCCBoot γs.raft.rule γs.raft.vs ds vw k e { m with nodeId := W64 0 } := by
        have := Hcb
        unfold membership.ccRaftEff at this; rw [if_neg hv] at this; exact this
      raft_cc ({ m with nodeId := W64 0 }) with hcc0 boot hcb0 then fail_tail

end proof

end EtcdGrove
end Perennial
