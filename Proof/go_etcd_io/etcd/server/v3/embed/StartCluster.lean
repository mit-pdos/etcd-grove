/-
**The initial cluster that `PeerURLsMapAndToken` returns is `StartEtcd`'s** (`embed.isInitialCluster`; p2-su-start, 2026-12-25; Lean-first): the map and
its slices, read-only from here on.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartReady
public import Proof.go_etcd_io.etcd.server.v3.embed.SrvCfgOf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std Iris.ProofMode

/-- A map of slices, each with some contents, is one with the contents named. -/
private theorem slices_fun [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
    [sem : go.Semantics] (φ : GoString → List _root_.Perennial.net.url.URL → Prop) (M : GMap GoString GoSlice) :
    ⊢ ([∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦*□ us ∗ ⌜φ n us⌝) -∗
      ∃ urls : GoString → List _root_.Perennial.net.url.URL, ⌜∀ n, (M.lookup n).isSome → φ n (urls n)⌝ ∗
        ([∗map] n ↦ sl ∈ M, (sl ↦*□ urls n : IProp GF)) := by
  refine GMap.map_ind (P := fun M => ⊢ ([∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦*□ us ∗ ⌜φ n us⌝) -∗
      ∃ urls : GoString → List _root_.Perennial.net.url.URL, ⌜∀ n, (M.lookup n).isSome → φ n (urls n)⌝ ∗
        ([∗map] n ↦ sl ∈ M, (sl ↦*□ urls n : IProp GF))) ?_ ?_ M
  · iintro -
    iexists fun _ => []
    isplitr
    · ipureintro; intro n h; cases h
    iapply BigSepM.bigSepM_empty.2
    iempintro
  · intro k x m Hk IH
    iintro H
    icases (BigSepM.bigSepM_insert (Φ := fun n sl => iprop(∃ us : List _root_.Perennial.net.url.URL, sl ↦*□ us ∗ ⌜φ n us⌝)) (m := m) Hk).1 $$ H
      with ⟨⟨%us, #Hx, %hx⟩, Hm⟩
    icases IH $$ Hm with ⟨%urls, %hu, #Hm⟩
    iexists fun n => if n = k then us else urls n
    isplitr
    · ipureintro
      intro n h
      by_cases hn : n = k
      · subst hn; simpa using hx
      · show φ n (if n = k then us else urls n)
        rw [ite_eq_right hn]
        refine hu n ?_
        change ((<[k := x]> m) !! n).isSome at h
        rw [GMap.lookup_insert_ne _ _ (fun e : k = n => hn e.symm)] at h
        exact h
    iapply (BigSepM.bigSepM_insert (Φ := fun n sl => (sl ↦*□ (if n = k then us else urls n) : IProp GF)) (m := m) Hk).2
    isplitr
    · rw [ite_eq_left rfl]; iexact Hx
    iapply BigSepM.bigSepM_impl $$ Hm
    imodintro
    iintro %n %sl %hn #Hs
    rw [ite_eq_right (fun e => by have h2 : m !! n = some sl := hn; rw [e, Hk] at h2; cases h2)]
    iexact Hs

theorem embed.isInitialCluster_intro [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
    [sem : go.Semantics] (es : List (GoString × GoString)) (mp : Loc) (M : GMap GoString GoSlice) :
    mp ↦$ M ∗
      ([∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦* us ∗
        ⌜us.length = (types.urlsAt es n).length ∧ ∀ u ∈ us, ∃ s ∈ types.urlsAt es n, types.parsedPeerURL s u⌝) ∗
      ⌜∀ n, (M.lookup n).isSome ↔ n ∈ es.map (·.1)⌝ ⊢ |==> embed.isInitialCluster (GF := GF) (hG := hG) true es mp := by
  iintro ⟨Hm, Hs, %hdom⟩
  imod ownMap_persist $$ Hm with #Hm
  ihave Hs : |==> [∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦*□ us ∗
        ⌜us.length = (types.urlsAt es n).length ∧ ∀ u ∈ us, ∃ s ∈ types.urlsAt es n, types.parsedPeerURL s u⌝ $$ [Hs]
  · iapply BigSepM.bigSepM_bupd
    iapply BigSepM.bigSepM_impl $$ Hs
    imodintro
    iintro %n %sl %hn ⟨%us, Hs, %h⟩
    imod ownSlice_persist $$ Hs with #Hs
    imodintro
    iexists us
    iframe Hs
    ipureintro; exact h
  imod Hs with Hs
  icases slices_fun _ M $$ Hs with ⟨%urls, %hu, #Hs⟩
  imodintro
  unfold embed.isInitialCluster
  simp only [↓reduceIte]
  iexists M, urls
  iframe Hm Hs
  ipureintro
  exact ⟨hdom, hu⟩

/-- The own entry's map (`PeerURLsMapAndToken.specDisc`) is the initial cluster of `ownEntries`. -/
theorem embed.isInitialCluster_own [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
    [sem : go.Semantics] (name : GoString) (ap : List _root_.Perennial.net.url.URL) (hne : ap ≠ [])
    (hap : ∀ u ∈ ap, types.parsedPeerURL (embed.urlStr u) u) (sl : GoSlice) (mp : Loc) :
    mp ↦$ (<[name := sl]> (∅ : GMap GoString GoSlice)) ∗ sl ↦*□ ap ⊢
      |==> embed.isInitialCluster (GF := GF) (hG := hG) true (embed.ownEntries name ap) mp := by
  have hat : types.urlsAt (embed.ownEntries name ap) name = ap.map embed.urlStr := by
    unfold types.urlsAt embed.ownEntries
    rw [List.filter_eq_self.2 (by simp), List.map_map]
    rfl
  have hdom : ∀ n, ((<[name := sl]> (∅ : GMap GoString GoSlice)).lookup n).isSome ↔ n = name := by
    intro n
    by_cases h : n = name
    · subst h
      exact ⟨fun _ => rfl, fun _ => by
        change ((<[n := sl]> (∅ : GMap GoString GoSlice)) !! n).isSome
        rw [GMap.lookup_insert_eq]; rfl⟩
    · refine ⟨fun h2 => ?_, fun h2 => absurd h2 h⟩
      change ((<[name := sl]> (∅ : GMap GoString GoSlice)) !! n).isSome at h2
      rw [GMap.lookup_insert_ne _ _ (fun e : name = n => h e.symm)] at h2
      cases h2
  iintro ⟨Hm, #Hs⟩
  imod ownMap_persist $$ Hm with #Hm
  imodintro
  unfold embed.isInitialCluster
  rw [ite_eq_left rfl]
  iexists _, fun _ => ap
  isplitr
  · ipureintro
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [hdom n]
      unfold embed.ownEntries
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil ap hne
      simp only [List.map_map, List.mem_map, Function.comp]
      exact ⟨fun h => ⟨u, hu, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
    · obtain rfl := (hdom n).1 hn
      rw [hat]
      exact ⟨(List.length_map _).symm, fun u hu => ⟨_, List.mem_map_of_mem hu, hap u hu⟩⟩
  iframe Hm
  iapply (BigSepM.bigSepM_insert (Φ := fun _ s => (s ↦*□ ap : IProp GF)) (m := (∅ : GMap GoString GoSlice)) (i := name) (x := sl) rfl).2
  iframe Hs
  iapply BigSepM.bigSepM_empty.2
  iempintro

end EtcdGrove
end Perennial
