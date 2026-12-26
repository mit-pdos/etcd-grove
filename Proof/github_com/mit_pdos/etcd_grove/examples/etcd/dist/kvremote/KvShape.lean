/- Lean-first (no Rocq counterpart).

# `etcd/dist/kvremote`: the shape of M1's deployments, and two facts of indexed lists

Moved out of `TopLevelRobustness.lean`, unchanged (2026-12-26).
-/
module
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section shape

theorem forall₂_mem_left' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ a ∈ l1, ∃ b ∈ l2, R a b
  | _, _, .nil, a, ha => by simp at ha
  | _, _, .cons h t, a, ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨b, hb, h'⟩ := forall₂_mem_left' t a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- **The shape of a well-formed `kv`-only deployment**: no workload, or one `kv` workload `w` with its client
machines `ns`, within `kv_start`'s bounds (`BoundsOk`, `nodeCount`; `Compatible`'s distinct kinds). -/
theorem kvOnly_shape {d : Deployment} (Hd : d.WellFormed) (hkv : KvOnly d) :
    (d.workloads = [] ∧ d.nodes = []) ∨
    ∃ (w : Workload) (ns : List GoString), d.workloads = [w] ∧ d.nodes = [ns] ∧ ns.length < 2 ^ 31 ∧
      0 ≤ sint.Z w.ops ∧ (ns.length : Int) * sint.Z w.ops < 2 ^ 60 := by
  have hnl := wellFormed_nodes_length Hd
  obtain ⟨t, ⟨-, -, -, hws, hnn⟩, hwf⟩ := Hd
  -- `WellFormed`'s conjuncts by their statements, not their positions
  have hcnt : ∀ p ∈ t.workloads.zip t.nodes, p.2.length = p.1.nodeCount := by
    grind [typed.Deployment.WellFormed]
  have hcomp : typed.Compatible t.workloads := by grind [typed.Deployment.WellFormed]
  have hbnd : ∀ tw ∈ t.workloads, tw.BoundsOk := by grind [typed.Deployment.WellFormed]
  have hkind : ∀ tw ∈ t.workloads, ∃ c o, tw = .kv c o := by
    intro tw htw
    obtain ⟨w, hw, he⟩ := forall₂_mem_left' hws tw htw
    have hk := hkv w hw
    cases tw with
    | kv c o => exact ⟨c, o, rfl⟩
    | _ => simp [typed.Workload.Encodes, hk] at he
  have hlen : t.workloads.length ≤ 1 := by
    have hnd := hcomp.1
    rcases htw : t.workloads with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp
    · simp
    · exfalso
      try rw [htw] at hnd
      try rw [htw] at hkind
      obtain ⟨c, o, rfl⟩ := hkind a (by simp)
      obtain ⟨c', o', rfl⟩ := hkind b (by simp)
      simp [typed.Workload.kind] at hnd
  have hdl : d.workloads.length = t.workloads.length := hws.length_eq.symm
  rcases hdw : d.workloads with _ | ⟨w, _ | ⟨w2, r⟩⟩
  · left
    try rw [hdw] at hnl
    exact ⟨by first | rfl | exact hdw, List.eq_nil_of_length_eq_zero (by simpa using hnl)⟩
  · right
    try rw [hdw] at hnl
    try rw [hdw] at hws
    obtain ⟨ns, hn⟩ : ∃ ns, d.nodes = [ns] := by
      rcases hn : d.nodes with _ | ⟨ns, _ | ⟨_, _⟩⟩
      · rw [hn] at hnl; simp at hnl
      · exact ⟨ns, rfl⟩
      · rw [hn] at hnl; simp at hnl
    rcases htw : t.workloads with _ | ⟨tw, tws⟩
    · try rw [htw] at hws
      cases hws
    · try rw [htw] at hws
      cases hws with
      | cons he hr =>
        cases hr
        obtain ⟨c, o, rfl⟩ := hkind tw (by rw [htw]; simp)
        obtain ⟨-, -, hops⟩ := he
        have hb := hbnd (.kv c o) (by rw [htw]; simp)
        simp only [typed.Workload.BoundsOk] at hb
        have hc := hcnt (.kv c o, ns) (by rw [htw, hnn, hn]; simp)
        simp only [typed.Workload.nodeCount] at hc
        refine ⟨w, ns, by first | rfl | exact hdw, hn, by omega, by omega, ?_⟩
        rw [hc, hops]
        exact_mod_cast hb.2
  · exfalso
    try rw [hdw] at hdl
    simp at hdl
    omega

theorem mem_zipIdx_fst {α : Type} : ∀ (l : List α) (s : Nat) (q : α × Nat), q ∈ l.zipIdx s → q.1 ∈ l
  | [], _, _, h => by simp [List.zipIdx] at h
  | a :: l, s, q, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zipIdx_fst l (s + 1) q h)

/-- A client machine of the one workload has one of its addresses. -/
theorem nodeList_addr {d : Deployment} {w : Workload} {ns : List GoString} (hw : d.workloads = [w])
    (hn : d.nodes = [ns]) {k : Nat} {w' : Workload} {c : Nat} {a : GoString}
    (hk : d.nodeList[k]? = some (w', c, a)) : a ∈ ns := by
  have hm : (w', c, a) ∈ d.nodeList := List.mem_of_getElem? hk
  simp only [Deployment.nodeList, hw, hn, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_map] at hm
  obtain ⟨q, hq, he⟩ := hm
  have : q.1 = a := by
    have := congrArg (fun x => x.2.2) he
    simpa using this
  rw [← this]
  exact mem_zipIdx_fst ns 0 q hq

theorem nodeList_length {d : Deployment} {w : Workload} {ns : List GoString} (hw : d.workloads = [w])
    (hn : d.nodes = [ns]) : d.nodeList.length = ns.length := by
  simp [Deployment.nodeList, hw, hn]

end shape

section bigops
variable {GF : BundledGFunctors}

theorem bigSepL_idx' {A B : Type _} :
    ∀ (Φ : Nat → IProp GF) (l : List A) (l' : List B), l.length = l'.length →
      ([∗list] i ↦ _x ∈ l, Φ i) ⊢ [∗list] i ↦ _y ∈ l', Φ i
  | _, [], [], _ => by
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | Φ, a :: l, b :: l', h => by
    iintro H
    ihave H := BigSepL.bigSepL_cons.1 $$ H
    icases H with ⟨H0, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [H0]
    · iexact H0
    iapply (bigSepL_idx' (fun i => Φ (i + 1)) l l' (by simpa using h))
    iexact H
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem bigSepL_of_box {A : Type _} {P : IProp GF} [Persistent P] :
    ∀ (l : List A) (Φ : Nat → A → IProp GF), (∀ k x, l[k]? = some x → P ⊢ Φ k x) →
      P ⊢ [∗list] k ↦ x ∈ l, Φ k x
  | [], _, _ => by
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | a :: l, Φ, h => by
    iintro #HP
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iapply (h 0 a rfl)
      iexact HP
    · iapply (bigSepL_of_box l (fun k x => Φ (k + 1) x) (fun k x hk => h (k + 1) x hk))
      iexact HP

end bigops

end etcd_dist
end EtcdGrove
end Perennial

end
