/- Check the whole reply by cardinality and one scan per expected member.
   The extra slot is absent exactly when the writer holds ID zero. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.checkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.initialIDLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

def memberSetMatches (d : Deployment) (ms : List MemberC)
    (id : w64) (peer : GoString) (learner : Bool) : Prop :=
  ms.length = d.members.length + (if id = W64 0 then 0 else 1) ∧
  (id ≠ W64 0 → memberMatches ms id peer learner) ∧
  ∀ m ∈ d.members, memberMatches ms (memberId (go!"http://" ++ m.peer) d.token)
    (go!"http://" ++ m.peer) false

/-- Fields checked by the writer. Name and client URLs may still be unpublished. -/
def memberView (m : MemberC) := (m.id, m.peerURLs, m.isLearner)

theorem memberMatches.of_mem {ms : List MemberC} {id : w64} {peer : GoString} {learner : Bool}
    (hnd : (ms.map MemberC.id).Nodup)
    (h : (id, [peer], learner) ∈ ms.map memberView) : memberMatches ms id peer learner := by
  obtain ⟨k, hk, he⟩ := List.mem_map.mp h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
  obtain ⟨hid, hu, hl⟩ : k.id = id ∧ k.peerURLs = [peer] ∧ k.isLearner = learner := by
    simpa [memberView] using he
  refine ⟨j, (List.getElem?_eq_some_iff.mp hj).1, fun i m hm => ?_⟩
  have eq : i = j → m = k := by
    rintro rfl
    exact Option.some.inj (hm.symm.trans hj)
  refine ⟨⟨fun e => ?_, fun e => (congrArg MemberC.id (eq e)).trans hid⟩, ?_⟩
  · have hi := (List.getElem?_eq_some_iff.mp hm).1
    apply List.Nodup.eq_of_getElem?_eq hnd (by simpa using hi)
    rw [List.getElem?_map, List.getElem?_map, hm, hj]
    simp [e, hid]
  · intro e
    rw [eq e]
    exact ⟨hl, hu⟩

def initialMemberView (d : Deployment) (m : Member) :=
  (memberId (go!"http://" ++ m.peer) d.token, [go!"http://" ++ m.peer], false)

/-- The server can enumerate the cluster in any order. Only the initial IDs and
    a fresh, nonzero extra ID need to be distinct. -/
theorem memberSetMatches.of_perm {d : Deployment} {ms : List MemberC}
    {id : w64} {peer : GoString} {learner : Bool}
    (hnd : d.ids.Nodup) (hfresh : id ≠ W64 0 → id ∉ d.ids)
    (h : (ms.map memberView).Perm
      ((if id = W64 0 then [] else [(id, [peer], learner)]) ++
        d.members.map (initialMemberView d))) :
    memberSetMatches d ms id peer learner := by
  have hids := h.map Prod.fst
  have hn : (ms.map MemberC.id).Nodup := by
    rw [List.map_map, List.map_append, List.map_map] at hids
    apply hids.nodup_iff.mpr
    change (List.map Prod.fst (if id = W64 0 then [] else [(id, [peer], learner)]) ++ d.ids).Nodup
    split
    · exact hnd
    · exact List.nodup_cons.mpr ⟨hfresh ‹_›, hnd⟩
  refine ⟨?_, fun hz => memberMatches.of_mem hn (h.mem_iff.mpr ?_), fun m hm =>
    memberMatches.of_mem hn (h.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩)))⟩
  · have hl := h.length_eq
    split
    · rename_i hz; rw [ite_eq_left hz] at hl; simpa using hl
    · rename_i hz; rw [ite_eq_right hz] at hl; simpa [Nat.add_comm] using hl
  · rw [ite_eq_right hz]; exact List.mem_cons_self

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [memberchange.Assumptions]
variable [_root_.Perennial.sort.Assumptions] [_root_.Perennial.crypto.sha1.Assumptions]
variable [encoding.binary.Assumptions]

attribute [-instance] pure_wp_slice_for_range

set_option maxHeartbeats 2000000 in
theorem checkSet.wp_proof (v : deployment.Deployment) (d : Deployment)
    (sl : GoSlice) (ps : List Loc) (ms : List MemberC)
    (id : w64) (peer : GoString) (learner : Bool)
    (hfips : crypto.fips140.GodebugFips140Off)
    (hp : ∀ m ∈ d.members, Net.addrOk m.peer = true ∧ m.peer.length ≤ typed.maxLen)
    (h : memberSetMatches d ms id peer learner) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       deploymentRepr v d ∗ sl ↦*□ ps ∗ [∗list] p;m ∈ ps;ms, memberRoC p m }}
      (App (App (App (App (App (Val (@! memberchange.checkSet)) (Val #v))
        (Val #sl)) (Val #id)) (Val #peer)) (Val #learner))
    {{ RET #(); True }} := by
  obtain ⟨hn, hextra, hbase⟩ := h
  iintro %Φ ⟨#Hpkg, #Hd, #Hs, #Hms⟩ HΦ
  iunfold deploymentRepr at Hd
  icases Hd with ⟨#Hm, %htok, -⟩
  ihave %hlen := BigSepL2.bigSepL2_length $$ Hms
  ihave %hs := ownSlice_len $$ Hs
  ihave %hm := ownSlice_len $$ Hm
  rw [List.length_map] at hm
  wp_func_call
  wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun r => iprop(⌜r = executeVal⌝ ∗ want_ptr ↦ sl.len ∗ ms_ptr ↦ sl))
    $$ [id peer learner want ms]
  · by_cases hz : id = W64 0
    · rw [ite_eq_left hz] at hn
      have heq : v.Members'.len = sl.len := by word
      rw [decide_eq_true hz, heq]
      wp_auto
      iframe
      ipureintro; rfl
    · rw [ite_eq_right hz] at hn
      have heq : v.Members'.len + W64 1 = sl.len := by word
      rw [decide_eq_false hz]
      wp_auto
      wp_apply (check.wp_proof sl ps ms id peer learner (hextra hz)) $$ []
      · iframe #
      (try wp_auto)
      rw [heq]
      iframe
      ipureintro; rfl
  iintro %r ⟨%hr, want, ms⟩
  subst r
  wp_auto
  wp_apply (grpc.mem.wp_slice_range_ro (V := deployment.Member) _ v.Members'
    (d.members.map Member.val) DFrac.discard _
    (fun _ => iprop(∃ a : deployment.Member, m_ptr ↦ a ∗ d_ptr ↦ v ∗ ms_ptr ↦ sl))) $$ Hm [m d ms]
  · iexists _; iframe
  · imodintro
    iintro %i %x %hx ⟨%a, m, d, ms⟩ Hps
    rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hmem := List.mem_of_getElem? hk
    obtain ⟨ha, hb⟩ := hp k hmem
    wp_auto
    wp_apply (initialID.wp_proof v k hfips ha hb) $$ []
    (try wp_auto)
    rw [htok]
    wp_apply (check.wp_proof sl ps ms _ _ _ (hbase k hmem)) $$ []
    · iframe #
    (try wp_auto)
    isplitl []
    · itrivial
    isplitl [m d ms]
    · iexists _; iframe
    iexact Hps
  · iintro - -
    wp_auto
    wp_end

end Perennial.EtcdGrove.etcd_dist
end
