/- The membership writer follows the cluster's map through successful changes.
   Only Raft attributes matter here. A server may publish its name and client
   URLs between a mutation and a linearizable list. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.checkSetLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ClusterMemberVals
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.BuildLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.BootGoD
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__UpdateRaftAttributes

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter

open Iris Iris.Std

abbrev View := w64 × List GoString × Bool

def view (m : apply.MemberM) : View := memberView (v3rpc.protoMember m)

/-- Each expected ID appears once and the map has no additional keys. -/
structure Tracks (mem : GMap w64 apply.MemberM) (expected : List View) : Prop where
  distinct : (expected.map Prod.fst).Nodup
  keys : ∀ k, (mem !! k).isSome ↔ k ∈ expected.map Prod.fst
  values : ∀ v ∈ expected, (mem !! v.1).map view = some v

variable {mem : GMap w64 apply.MemberM} {xs : List View} {x : View}

/-- Start with the map actually constructed by NewClusterFromURLsMap. -/
theorem Tracks.boot [GooseExts] {d : Deployment} (hd : d.WellFormed)
    {u : BootURLs} (hu : BootGoD.InitOf d u) :
    Tracks (bootGo.memMap u d.token) (d.members.map (initialMemberView d)) := by
  have hnd := BootGoD.members_ids_nodup hd hu
  have hk : ((bootGo.members u d.token).map apply.MemberM.id).Perm d.ids := by
    have hp : (bootGo.members u d.token).Perm (u.initMap.domList.map (bootGo.memberOf u d.token)) :=
      List.mergeSort_perm _ _
    exact (hp.map apply.MemberM.id).trans (by rw [List.map_map]; exact BootGoD.entryIds_perm hd hu)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    exact hd.idsNodup.1
  · intro k
    rw [List.map_map]
    exact (membership.memOfList_isSome _ hnd k).trans hk.mem_iff
  · intro v hv
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
    have hm' := (BootGoD.mem_members hd hu (BootGoD.memberD d m)).mpr ⟨m, hm, rfl⟩
    have he := (membership.memOfList_lookup_some _ hnd _ _).mpr ⟨hm', rfl⟩
    exact congrArg (Option.map view) he


/-- Freshness must follow from the add operation itself. The client does
    the prefix collision test only after checking the reply. -/
theorem Tracks.add (h : Tracks mem xs) (m : apply.MemberM) (hf : mem !! m.id = none) :
    Tracks (<[m.id := m]> mem) (view m :: xs) := by
  have fresh : m.id ∉ xs.map Prod.fst := by
    rw [← h.keys, hf]; simp
  refine ⟨List.nodup_cons.mpr ⟨fresh, h.distinct⟩, ?_, ?_⟩
  · intro k
    change _ ↔ k ∈ m.id :: xs.map Prod.fst
    by_cases e : m.id = k
    · subst k; simp
    · rw [GMap.lookup_insert_ne _ _ e, h.keys, List.mem_cons, or_iff_right (Ne.symm e)]
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · change ((<[m.id := m]> mem) !! m.id).map view = some (view m)
      rw [GMap.lookup_insert]; rfl
    · have e : m.id ≠ v.1 := fun e => fresh (List.mem_map.mpr ⟨v, hv, e.symm⟩)
      rw [GMap.lookup_insert_ne _ _ e, h.values v hv]

theorem Tracks.remove (h : Tracks mem (x :: xs)) :
    Tracks (mem.delete x.1) xs := by
  obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h.distinct
  refine ⟨nd, ?_, ?_⟩
  · intro k
    by_cases e : x.1 = k
    · subst k; simp [fresh]
    · rw [GMap.lookup_delete_ne _ e, h.keys, List.map_cons, List.mem_cons, or_iff_right (Ne.symm e)]
  · intro v hv
    have e : x.1 ≠ v.1 := fun e => fresh (List.mem_map.mpr ⟨v, hv, e.symm⟩)
    rw [GMap.lookup_delete_ne _ e, h.values v (List.mem_cons_of_mem _ hv)]

/-- Promotion and peer URL changes replace the extra record at the same ID. -/
theorem Tracks.replace (h : Tracks mem (x :: xs)) (m : apply.MemberM) (he : m.id = x.1) :
    Tracks (<[m.id := m]> mem) (view m :: xs) := by
  have ha := h.remove.add m (by rw [he, GMap.lookup_delete])
  rw [← he] at ha
  have e : <[m.id := m]> (mem.delete m.id) = <[m.id := m]> mem := by
    apply GMap.ext
    intro k
    by_cases hk : m.id = k
    · subst k; simp
    · rw [GMap.lookup_insert_ne _ _ hk, GMap.lookup_delete_ne _ hk, GMap.lookup_insert_ne _ _ hk]
  rw [e] at ha
  exact ha

theorem Tracks.publish (h : Tracks mem xs) {k : w64} {m : apply.MemberM}
    (hk : mem !! k = some m) (a : apply.MemberAttrModel) :
    Tracks (<[k := m.withAttrs a]> mem) xs := by
  refine ⟨h.distinct, ?_, ?_⟩
  · intro i
    rw [← h.keys]
    by_cases e : k = i
    · subst i; rw [GMap.lookup_insert, hk]; rfl
    · rw [GMap.lookup_insert_ne _ _ e]
  · intro v hv
    rw [← h.values v hv]
    by_cases e : k = v.1
    · rw [← e, GMap.lookup_insert, hk]; rfl
    · rw [GMap.lookup_insert_ne _ _ e]

theorem Tracks.extra (h : Tracks mem (x :: xs)) :
    ∃ m, mem !! x.1 = some m ∧ view m = x :=
  Option.map_eq_some_iff.mp (h.values x (List.mem_cons_self ..))

/-- UpdateRaftAttributes copies the URLs and leaves the old learner bit alone. -/
theorem Tracks.update {id : w64} {urls : List GoString} {learner : Bool} {m : apply.MemberM}
    (h : Tracks mem ((id, urls, learner) :: xs)) (hm : mem !! id = some m)
    (pu : GoSlice) (peer : GoString) :
    Tracks (<[id := m.withPeers pu [peer]]> mem) ((id, [peer], learner) :: xs) := by
  obtain ⟨n, hn, he⟩ := h.extra
  change mem !! id = some n at hn
  rw [hm] at hn
  cases Option.some.inj hn
  have hi : m.id = id := congrArg Prod.fst he
  have hl : m.isLearner = learner := congrArg (fun x => x.2.2) he
  have hr := h.replace (m.withPeers pu [peer]) hi
  change Tracks (<[m.id := m.withPeers pu [peer]]> mem) ((m.id, [peer], m.isLearner) :: xs) at hr
  rwa [hi, hl] at hr

theorem Tracks.promote {id : w64} {urls : List GoString} {m : apply.MemberM}
    (h : Tracks mem ((id, urls, true) :: xs)) (hm : mem !! id = some m) :
    Tracks (<[id := {m with isLearner := false}]> mem) ((id, urls, false) :: xs) := by
  obtain ⟨n, hn, he⟩ := h.extra
  change mem !! id = some n at hn
  rw [hm] at hn
  cases Option.some.inj hn
  have hi : m.id = id := congrArg Prod.fst he
  have hu : m.peerURLs = urls := congrArg (fun x => x.2.1) he
  have hr := h.replace {m with isLearner := false} hi
  change Tracks (<[m.id := {m with isLearner := false}]> mem) ((m.id, m.peerURLs, false) :: xs) at hr
  rw [hi, hu] at hr ⊢
  exact hr

theorem Tracks.restUpdateAttrs [GooseExts] {r : apply.RestM} (h : Tracks r.mem xs)
    (v3 : Bool) (a : apply.MemberAttrModel) :
    Tracks (apply.restUpdateAttrs v3 a r).mem xs := by
  unfold apply.restUpdateAttrs
  cases hm : r.mem.lookup a.memberID with
  | none => exact h
  | some m =>
    have hp := h.publish (k := a.memberID) (m := m) hm a
    cases v3 <;> exact hp

theorem Tracks.ccRemove [GooseExts] {r : apply.RestM} (cc : ConfChangeM)
    (h : Tracks r.mem (x :: xs)) (hi : cc.nodeId = x.1) (ht : cc.type = W32 1)
    (hv : membership.ccValidOn r.bk cc = true) :
    Tracks (ccRest true cc r).mem xs := by
  unfold ccRest
  rw [ite_eq_left ⟨rfl, hv⟩, ite_eq_right (show cc.type ≠ W32 0 by rw [ht]; exact (by decide : (W32 1 : w32) ≠ W32 0)),
    ite_eq_left ht, hi]
  exact h.remove

/-- Members() can enumerate the map in any order. The conversion to the
    protobuf response preserves exactly the fields checked by the writer. -/
theorem Tracks.reply (h : Tracks mem xs) {vs : List apply.MemberM}
    (hv : membership.memVals mem vs) :
    ((vs.map v3rpc.protoMember).map memberView).Perm xs := by
  obtain ⟨ks, hnd, hks, hp⟩ := hv
  have hkeys := (List.perm_ext_iff_of_nodup hnd h.distinct).mpr
    (fun k => (hks k).trans (h.keys k))
  let fetch := fun k => (mem !! k).getD default
  rw [List.map_map]
  refine (hp.map view).trans (((hkeys.map fetch).map view).trans ?_)
  rw [List.map_map, List.map_map]
  suffices xs.map ((view ∘ fetch) ∘ Prod.fst) = xs by rw [this]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro v hv
  obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.mp (h.values v hv)
  simp [fetch, hm, he]

theorem Tracks.checkSet {d : Deployment} {id : w64} {peer : GoString}
    {learner : Bool} {vs : List apply.MemberM}
    (h : Tracks mem ((if id = W64 0 then [] else [(id, [peer], learner)]) ++
      d.members.map (initialMemberView d))) (hv : membership.memVals mem vs) :
    memberSetMatches d (vs.map v3rpc.protoMember) id peer learner := by
  have hn := h.distinct
  rw [List.map_append, List.map_map] at hn
  change (List.map Prod.fst (if id = W64 0 then [] else [(id, [peer], learner)]) ++ d.ids).Nodup at hn
  apply memberSetMatches.of_perm _ _ (h.reply hv)
  · exact (List.nodup_append.mp hn).2.1
  · intro hz
    rw [ite_eq_right hz] at hn
    exact (List.nodup_cons.mp hn).1

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
end
