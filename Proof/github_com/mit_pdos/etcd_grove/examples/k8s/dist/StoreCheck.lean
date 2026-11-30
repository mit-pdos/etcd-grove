/-
Lean-first (no Rocq counterpart).

# k8s-dist K8-8: the check's argument (`notes/k8s-dist-k8-scope.md`, "Scope step K8-8 plan")

`RunStore` (`examples/k8s/dist/store.go`) panics when `CheckShared` answers `Illegal` after `RunLin2`.

- `storeLin_shared`: a linearization of the run's history by the store's lintest model (`pMF g0 decOp`,
  the semantic model with foreign revisions, `SharedPend.lean`) is one by `SharedModel`'s full mode
  (`sharedM g0 R 2`), in the same order: the ordered operations decode (`decOp_box`), `pMF_run` gives a
  run of the semantic model (`SRun`, over the plain outputs), `searchRun_accepts` (K9) runs the full mode
  over them; the real-time order is the order's, not the model's. So `CheckShared`'s `Illegal` is
  excluded (`CheckShared.spec`'s post).
- (`storeLin_real`, K8-8 step 2, the same linearization as one of Kubernetes' model on a failure-free
  history showing no foreign revision, and `NoForeignErase.lean` under it, were deleted 2026-11-30 with
  `realCheck_of_shared`, their only user: ledger "2026-11-30 · D3".)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SharedPend
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SharedAccept

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open k8s_etcd3
open github_com.anishathalye.porcupine
open github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section pure
variable [GooseExts]

/-- An operation the linearization orders is one of the history's. -/
theorem mem_vals_histOf {ops : List Operation} {π : List Nat} {a : OpV}
    (ha : a ∈ vals (histOf ops) π) : ∃ o ∈ ops, a = (o.Input', o.Output') := by
  unfold vals at ha
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp ha
  obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp hk
  unfold histOf at hop
  rw [List.getElem?_map] at hop
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hop
  exact ⟨o, List.mem_of_getElem? ho, rfl⟩

/-- A list whose elements are images of `xs`'s is the image of a list of `xs`'s elements. -/
theorem exists_map_of_mem {α β : Type} (f : α → β) (xs : List α) :
    ∀ (l : List β), (∀ a ∈ l, ∃ p ∈ xs, a = f p) → ∃ ys : List α, l = List.map f ys ∧ ∀ p ∈ ys, p ∈ xs := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl, by simp⟩
  | cons a l ih =>
    intro h
    obtain ⟨p, hp, rfl⟩ := h a List.mem_cons_self
    obtain ⟨ys, hl, hys⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨p :: ys, by rw [hl]; rfl, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hys q hq

theorem Forall₂_mem_left {α β : Type} {r : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ r l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', r a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

end pure

section go
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

include sem package_sem in
/-- **The store's linearization is the full mode's** (K8-8 step 1): a linearization `π` of the run's history
`ops` (whose operations box `xs`, `HistoryRevs`' premise) by the store's lintest model is one by
`SharedModel`'s full mode, for the revisions `R` of `HistoryRevs`' post and a seeded `g0` (`SeededAt`). -/
theorem storeLin_shared (g0 : HSt) (R : RevsL) (ops : List Operation) (xs : List (Input × Output))
    (π : List Nat)
    (hops : List.Forall₂ (fun o p => o.Input' = boxIn p.1 ∧ o.Output' = boxOut p.2) ops xs)
    (hw : HWf g0)
    (hseed : ∀ g ∈ g0.hist, ∀ it ∈ g.items, uint.nat it.obj'.ResourceVersion' ≤ uint.nat g0.st.rv)
    (hA : AnchorsOk (0 :: R.anchors.map uint.nat) xs)
    (hlin : IsLinearization (pMF g0 decOp) (histOf ops) π) :
    IsLinearization (sharedM g0 R 2) (histOf ops) π := by
  obtain ⟨hnd, hmem, hrun, hpw⟩ := hlin
  refine ⟨hnd, hmem, ?_, hpw⟩
  have hbox : ∀ a ∈ vals (histOf ops) π, ∃ p ∈ xs, a = (boxIn p.1, boxOut p.2) := by
    intro a ha
    obtain ⟨o, ho, rfl⟩ := mem_vals_histOf ha
    obtain ⟨p, hp, h1, h2⟩ := Forall₂_mem_left hops ho
    exact ⟨p, hp, by rw [h1, h2]⟩
  obtain ⟨ys, hys, hysx⟩ := exists_map_of_mem (fun p : Input × Output => (boxIn p.1, boxOut p.2)) xs _ hbox
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hrun
  rw [hys] at hS'
  have hdec : List.Forall₂ (fun a p => decOp a = some (p.1, ansOf p.2))
      (ys.map fun p : Input × Output => (boxIn p.1, boxOut p.2)) (ys.map plainIO) := by
    clear hS' hys hysx
    induction ys with
    | nil => exact .nil
    | cons p ys ih =>
      refine .cons ?_ ih
      exact decOp_box (sem := sem) (package_sem := package_sem) p.1 p.2
  obtain ⟨c', hc'⟩ := pMF_run g0 decOp _ _ hdec hS'
  have hA' : AnchorsOk (0 :: R.anchors.map uint.nat) ys := ⟨hA.1, fun p hp => hA.2 p (hysx p hp)⟩
  obtain ⟨S, hS⟩ := searchRun_accepts (sem := sem) (package_sem := package_sem) g0 R ys c' hw hseed hA' hc'
  rw [hys, hS]
  rfl

include sem package_sem in
theorem storeLin_shared_linearizable (g0 : HSt) (R : RevsL) (ops : List Operation)
    (xs : List (Input × Output)) (π : List Nat)
    (hops : List.Forall₂ (fun o p => o.Input' = boxIn p.1 ∧ o.Output' = boxOut p.2) ops xs)
    (hw : HWf g0)
    (hseed : ∀ g ∈ g0.hist, ∀ it ∈ g.items, uint.nat it.obj'.ResourceVersion' ≤ uint.nat g0.st.rv)
    (hA : AnchorsOk (0 :: R.anchors.map uint.nat) xs)
    (hlin : IsLinearization (pMF g0 decOp) (histOf ops) π) :
    Linearizable (sharedM g0 R 2) (histOf ops) :=
  linearizable_of_isLinearization
    (storeLin_shared (sem := sem) (package_sem := package_sem) g0 R ops xs π hops hw hseed hA hlin)

end go

end k8s_dist
end EtcdGrove
end Perennial
