/-
**What a joined cluster's text says when the registrations are the members' own** (`joined_members`): the returned
`--initial-cluster` is the members' `name=url` texts in some order (that of the registrations), and `types.NewURLsMap` of it
gives the map of the whole cluster (`types.NewURLsMap.wp_perm`). A member is `(id, name, url)`. Lean-first (discovery,
2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Contract
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery client
  go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **Every registration of the cluster `tok` in `σ` is a member's own**: of some `(id, name, url)` of `ds`, at that id's key, with
the text `name=url`. -/
def OwnRegs (tok : GoString) (ds : List (w64 × GoString × GoString)) (σ : KVState) : Prop :=
  ∀ m, Reg tok σ σ.rev m → ∃ d ∈ ds, m.peerRegKey' = memberKey tok (types.idStr d.1) ∧
    m.peerURLsMap' = types.clusterStr [(d.2.1, d.2.2)]

/-- A member for each of some registrations, with the same keys and texts. -/
theorem ownRegs_choose {tok : GoString} {σ : KVState} {ds : List (w64 × GoString × GoString)} (ho : OwnRegs tok ds σ) :
    ∀ l : List memberInfo, (∀ m ∈ l, Reg tok σ σ.rev m) → ∃ ds' : List (w64 × GoString × GoString),
      l.map (·.peerRegKey') = ds'.map (fun d => memberKey tok (types.idStr d.1)) ∧
      l.map (·.peerURLsMap') = ds'.map (fun d => types.clusterStr [(d.2.1, d.2.2)]) ∧ ds' ⊆ ds
  | [], _ => ⟨[], rfl, rfl, List.nil_subset _⟩
  | m :: l, h => by
    obtain ⟨d, hd, hk, hv⟩ := ho m (h m (by simp))
    obtain ⟨ds', h1, h2, h3⟩ := ownRegs_choose ho l fun m hm => h m (List.mem_cons_of_mem _ hm)
    refine ⟨d :: ds', ?_, ?_, List.cons_subset.2 ⟨hd, h3⟩⟩
    · rw [List.map_cons, List.map_cons, h1, hk]
    · rw [List.map_cons, List.map_cons, h2, hv]

/-- The first `ds.length` registrations are the members, in some order. -/
theorem ownRegs_perm {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ)
    {ds : List (w64 × GoString × GoString)} (ho : OwnRegs tok ds σ) (hn : sint.nat size = ds.length) {c : Nat}
    (hc : c ≤ σ.rev) {ms : List memberInfo} (hm : IsRegs tok σ c ms) (hl : sint.nat size ≤ ms.length) :
    ∃ ds' : List (w64 × GoString × GoString), ds'.Perm ds ∧
      (ms.take (sint.nat size)).map (·.peerURLsMap') = ds'.map (fun d => types.clusterStr [(d.2.1, d.2.2)]) := by
  have hreg : ∀ m ∈ ms.take (sint.nat size), Reg tok σ σ.rev m := fun m h' =>
    h.keep _ _ _ hc (Nat.le_refl _) ((hm.2.2 m).1 (List.mem_of_mem_take h'))
  obtain ⟨ds', h1, h2, h3⟩ := ownRegs_choose ho _ hreg
  have hnd : (ds'.map fun d => memberKey tok (types.idStr d.1)).Nodup := by
    rw [← h1]
    exact hm.2.1.sublist ((List.take_sublist _ _).map _)
  have hnd' : ds'.Nodup := List.Pairwise.imp (fun hk he => hk (by rw [he])) (List.pairwise_map.1 hnd)
  have hlen : ds'.length = ds.length := by
    have := congrArg List.length h1
    rw [List.length_map, List.length_map, List.length_take] at this
    omega
  exact ⟨ds', (List.subperm_of_subset hnd' h3).perm_of_length_le (by omega), h2⟩

theorem urlsAt_perm {es es' : List (GoString × GoString)} (hp : es.Perm es') (hnd : (es'.map (·.1)).Nodup)
    (n : GoString) : types.urlsAt es n = types.urlsAt es' n := by
  have hnd' : (es.map (·.1)).Nodup := ((hp.map _).nodup_iff).2 hnd
  by_cases h : n ∈ es.map (·.1)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    rw [types.urlsAt_nodup es hnd' e he, types.urlsAt_nodup es' hnd e (hp.mem_iff.1 he)]
  · rw [types.urlsAt_none es n h, types.urlsAt_none es' n fun h' => h (((hp.map _).mem_iff).2 h')]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **In every state the KV has been in, the registrations are the members' own** (persistent). -/
def discMembers (γ : KVNames) (tok : GoString) (ds : List (w64 × GoString × GoString)) : IProp GF :=
  iprop(□ ∀ σ : KVState, kvPast γ σ ={⊤}=∗ ⌜OwnRegs tok ds σ⌝)

instance discMembers_persistent (γ : KVNames) (tok : GoString) (ds : List (w64 × GoString × GoString)) :
    Persistent (discMembers (GF := GF) γ tok ds) := by
  unfold discMembers; infer_instance

/-- **The text a successful `JoinCluster` returned is the members' `name=url` texts, in some order**, for the cluster of
the members `ds`. (The members' ids need not be assumed distinct: `size` registrations have as many keys.) -/
theorem joined_members (γ : KVNames) (tok : GoString) (size : w64) (key config s : GoString)
    (ds : List (w64 × GoString × GoString)) (hn : sint.nat size = ds.length) :
    joined (GF := GF) γ tok size key config s ∗ discMembers γ tok ds ⊢
      |={⊤}=> ⌜∃ es : List (GoString × GoString), es.Perm (ds.map (·.2)) ∧ s = types.clusterStr es ∧
        (types.clusterStr es).length < 2 ^ 63⌝ := by
  unfold joined regsAt discMembers
  iintro ⟨⟨%c, %ms, ⟨%σ, #Hp, %hσ⟩, %hj⟩, #Hm⟩
  imod Hm $$ Hp with %ho
  imodintro
  ipureintro
  obtain ⟨hw, hc, hr⟩ := hσ
  obtain ⟨hl, hs, -⟩ := hj
  obtain ⟨ds', hperm, ht⟩ := ownRegs_perm hw ho hn hc hr hl
  have hcs : types.clusterStr (ds'.map (·.2)) = clusterText size ms := by
    unfold clusterText
    rw [ht]
    unfold types.clusterStr
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    simp
  refine ⟨ds'.map (·.2), hperm.map _, by rw [hcs]; exact hs, ?_⟩
  rw [hcs]
  unfold clusterText
  have h1 := intercalate_length_le (2 ^ 27) ((ms.take (sint.nat size)).map (·.peerURLsMap')) (by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    exact reg_val_length hw hc ((hr.2.2 x).1 (List.mem_of_mem_take hx)))
  rw [List.length_map, List.length_take] at h1
  have hz := hw.size.2.1
  have hz2 : sint.nat size ≤ 2 ^ 31 := by word
  have h2 : min (sint.nat size) ms.length ≤ 2 ^ 31 := by omega
  have h3 := Nat.mul_le_mul_right (2 ^ 27 + 1) h2
  omega

/-- **`types.NewURLsMap` of the entries `es'` in any order `es`**, their names distinct: `types.NewURLsMap.spec`'s result
for `es'` itself. -/
theorem types.NewURLsMap.wp_perm (wp : types.NewURLsMap.spec (GF := GF) (hG := hG))
    (es es' : List (GoString × GoString)) (hp : es.Perm es') (hnd : (es'.map (·.1)).Nodup)
    (hok : ∀ e ∈ es', W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) (hl : (types.clusterStr es).length < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap)) (Val #(types.clusterStr es)))
    {{ (mp : Loc) (M : GMap GoString GoSlice), RET (PairV #mp #GoInterface.nil);
        mp ↦$ M ∗
        ([∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦* us ∗
          ⌜us.length = (types.urlsAt es' n).length ∧ ∀ u ∈ us, ∃ s ∈ types.urlsAt es' n, types.parsedPeerURL s u⌝) ∗
        ⌜∀ n, (M.lookup n).isSome ↔ n ∈ es'.map (·.1)⌝ }} := by
  have hu : ∀ n, types.urlsAt es n = types.urlsAt es' n := urlsAt_perm hp hnd
  have hn : ∀ n, n ∈ es.map (·.1) ↔ n ∈ es'.map (·.1) := fun n => (hp.map _).mem_iff
  have hw := wp es (fun e he => hok e (hp.mem_iff.1 he)) hl
  simp only [hu, hn] at hw
  exact hw

end defs

end v3discovery
end EtcdGrove
end Perennial
