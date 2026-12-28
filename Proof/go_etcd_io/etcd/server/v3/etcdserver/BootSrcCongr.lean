/-
**The initial cluster's values depend on its names and URL texts only** (pure): `bootGo.members` and what is computed of
it are the same for two clusters with the same names and, for each name, the same URL texts, whatever slices hold the URLs.
And the cluster a discovery text gives (`bootGo.textOf`). Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- A URL parsed from a plain peer URL is plain. -/
theorem types.parsedPeerURL_plain [GooseExts] [GoGlobalContext] {s : GoString} {u : _root_.Perennial.net.url.URL}
    (h : types.parsedPeerURL s u) : http.urlRootPlain u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hh, -⟩ := h
  obtain ⟨hne, hb⟩ := types.plainHostPort_noEscape _ hh
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hne, hb⟩

namespace bootGo
section
variable [GooseExts] [GoGlobalContext]

/-- `U` and `U'` have the same names, with the same URL texts. -/
structure SameText (U U' : BootURLs) : Prop where
  dom : ∀ k, (U.initMap.lookup k).isSome ↔ (U'.initMap.lookup k).isSome
  urls : ∀ k, (U.initMap.lookup k).isSome → (U.initURLs k).map urlStr = (U'.initURLs k).map urlStr

theorem SameText.perm {U U' : BootURLs} (h : SameText U U') : U.initMap.domList.Perm U'.initMap.domList :=
  (List.perm_ext_iff_of_nodup (GMap.nodup_dom_list _) (GMap.nodup_dom_list _)).2 fun k => by
    rw [GMap.mem_dom_list, GMap.mem_dom_list]; exact h.dom k

theorem SameText.memberOf {U U' : BootURLs} (h : SameText U U') (tok k : GoString)
    (hk : (U.initMap.lookup k).isSome) : bootGo.memberOf U tok k = bootGo.memberOf U' tok k := by
  unfold bootGo.memberOf
  rw [h.urls k hk]

/-- A map over the names, of what the texts say. -/
theorem SameText.permMap {β : Type} {U U' : BootURLs} (h : SameText U U') (f g : GoString → β)
    (hfg : ∀ k, (U.initMap.lookup k).isSome → f k = g k) :
    (U.initMap.domList.map f).Perm (U'.initMap.domList.map g) := by
  rw [List.map_congr_left (fun k hk => hfg k ((GMap.mem_dom_list _ _).1 hk))]
  exact h.perm.map g

theorem SameText.mapOk {U U' : BootURLs} (h : SameText U U') (tok : GoString) (hi : initMapOk U tok) :
    initMapOk U' tok := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hi
  have p1 := h.permMap (fun k => (bootGo.memberOf U tok k).id) (fun k => (bootGo.memberOf U' tok k).id)
    (fun k hk => by rw [h.memberOf tok k hk])
  have p2 := h.permMap (fun k => (U.initURLs k).length) (fun k => (U'.initURLs k).length)
    (fun k hk => by have := congrArg List.length (h.urls k hk); simpa using this)
  have p3 := h.permMap (fun k => ((U.initURLs k).map (fun u => k.length + (urlStr u).length + 2)).sum)
    (fun k => ((U'.initURLs k).map (fun u => k.length + (urlStr u).length + 2)).sum)
    (fun k hk => by
      have := congrArg (fun l => (l.map (fun s : GoString => k.length + s.length + 2)).sum) (h.urls k hk)
      simpa [List.map_map, Function.comp_def] using this)
  refine ⟨p1.nodup_iff.1 h1, fun hm => h2 (p1.mem_iff.2 hm), ?_, ?_, ?_⟩
  · rw [GMap.size_eq_dom_list_length, ← h.perm.length_eq, ← GMap.size_eq_dom_list_length]; exact h3
  · rw [← p2.sum_nat]; exact h4
  · rw [← p3.sum_nat]; exact h5

theorem SameText.members {U U' : BootURLs} (h : SameText U U') (tok : GoString) (hi : initMapOk U tok) :
    bootGo.members U tok = bootGo.members U' tok := by
  have hp : (bootGo.members U tok).Perm (bootGo.members U' tok) := by
    unfold bootGo.members
    exact (List.mergeSort_perm _ _).trans ((h.permMap _ _ (h.memberOf tok)).trans (List.mergeSort_perm _ _).symm)
  have hnd : ((bootGo.members U tok).map (·.id)).Nodup :=
    ((members_perm U tok).map _).nodup_iff.2 (entries_ids_nodup U tok hi)
  apply List.Perm.eq_of_pairwise (le := fun a b : apply.MemberM => decide (a.id.toNat ≤ b.id.toNat) = true)
  · intro a b ha hb hab hba
    have hb' := hp.mem_iff.2 hb
    simp only [decide_eq_true_eq] at hab hba
    exact FromMathlib.inj_on_of_nodup_map hnd ha hb' (BitVec.eq_of_toNat_eq (by omega))
  · unfold bootGo.members
    exact List.pairwise_mergeSort (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  · unfold bootGo.members
    exact List.pairwise_mergeSort (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  · exact hp

theorem SameText.memMap {U U' : BootURLs} (h : SameText U U') (tok : GoString) (hi : initMapOk U tok) :
    bootGo.memMap U tok = bootGo.memMap U' tok := by
  unfold bootGo.memMap; rw [h.members tok hi]

theorem SameText.cid {U U' : BootURLs} (h : SameText U U') (tok : GoString) (hi : initMapOk U tok) :
    bootGo.cid U tok = bootGo.cid U' tok := by
  unfold bootGo.cid bootGo.ps; rw [h.members tok hi]

/-- **`s` is the text of the cluster `U`** (`--initial-cluster`'s, what the discovery service gives): `name=url` for each
name of `U`, in any order, each with one plain URL. -/
def textOf (U : BootURLs) (s : GoString) : Prop :=
  ∃ es : List (GoString × GoString), s = types.clusterStr es ∧ (es.map (·.1)).Nodup ∧
    (∀ e ∈ es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) ∧
    (∀ k, (U.initMap.lookup k).isSome ↔ k ∈ es.map (·.1)) ∧
    ∀ e ∈ es, (U.initURLs e.1).map urlStr = [e.2]

/-- The text is shorter than the bound on the cluster's bytes. -/
theorem clusterStr_length (es : List (GoString × GoString)) :
    (types.clusterStr es).length ≤ (es.map (fun e => e.1.length + e.2.length + 2)).sum := by
  unfold types.clusterStr
  refine Nat.le_trans (types.intercalate_length_le go!"," _) ?_
  have hsep : (go!"," : GoString).length = 1 := rfl
  rw [hsep, List.map_map]
  apply Nat.le_of_eq
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, types.entryStr, List.length_append]
  have : (go!"=" : GoString).length = 1 := rfl
  omega

theorem textOf_length {U : BootURLs} {tok : GoString} (hi : initMapOk U tok) (es : List (GoString × GoString))
    (hnd : (es.map (·.1)).Nodup) (hdom : ∀ k, (U.initMap.lookup k).isSome ↔ k ∈ es.map (·.1))
    (hu : ∀ e ∈ es, (U.initURLs e.1).map urlStr = [e.2]) : (types.clusterStr es).length < 2 ^ 63 := by
  have h5 := hi.2.2.2.2
  have hp : (es.map (·.1)).Perm U.initMap.domList :=
    (List.perm_ext_iff_of_nodup hnd (GMap.nodup_dom_list _)).2 fun k => by rw [GMap.mem_dom_list]; exact (hdom k).symm
  have h := clusterStr_length es
  have he : es.map (fun e => e.1.length + e.2.length + 2) =
      (es.map (·.1)).map (fun k => ((U.initURLs k).map (fun u => k.length + (urlStr u).length + 2)).sum) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e hm
    have := congrArg (fun l => (l.map (fun s : GoString => e.1.length + s.length + 2)).sum) (hu e hm)
    simpa [List.map_map, Function.comp_def] using this.symm
  rw [he, (hp.map _).sum_nat] at h
  omega

/-- The URLs of a name of distinct entries: its one URL's text. -/
theorem parsed_text {es : List (GoString × GoString)} (hnd : (es.map (·.1)).Nodup) {e : GoString × GoString}
    (he : e ∈ es) {us : List _root_.Perennial.net.url.URL} (hl : us.length = (types.urlsAt es e.1).length)
    (hp : ∀ u ∈ us, ∃ s ∈ types.urlsAt es e.1, types.parsedPeerURL s u) :
    us.map urlStr = [e.2] ∧ ∀ u ∈ us, http.urlRootPlain u := by
  have h1 : types.urlsAt es e.1 = [e.2] := types.urlsAt_nodup es hnd e he
  rw [h1] at hl hp
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨s, hs, hpu⟩ := hp u (List.mem_singleton_self u)
  rw [List.mem_singleton] at hs
  subst hs
  have hr := types.parsedPeerURL_plain hpu
  refine ⟨?_, fun v hv => by rw [List.mem_singleton] at hv; rw [hv]; exact hr⟩
  show [urlStr u] = [e.2]
  rw [hpu.2.2.2.2.2.2.2.2.2.2.2]; rfl

end
end bootGo

end EtcdGrove
end Perennial
