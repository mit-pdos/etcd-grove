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
- `storeLin_real`: (K8-8 step 2) the same linearization, of a failure-free history showing no foreign
  revision (`FailureFree`'s and `NoForeign`'s posts), is one by the driver's model `linkv.pM (kSpec g0)
  decOp`, in the same order: `noForeign_erase` turns the semantic run into a `PRun`, `pRun_run` runs
  `kSpec`'s sequential model over it. What `Seeded.RealCheck.spec` takes, so its `Illegal` is excluded.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SharedPend
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SharedAccept
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NoForeignErase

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

/-- The elements of `l` at all its indices, in order, are `l`. -/
theorem filterMap_range_getElem? {α : Type} (l : List α) :
    (List.range l.length).filterMap (fun k => l[k]?) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero]
    congr 1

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

include sem package_sem in
/-- A linearization's values are those of the boxed operations at its indices, a permutation of `xs`. -/
theorem vals_histOf_box (ops : List Operation) (xs : List (Input × Output)) (π : List Nat)
    (hops : List.Forall₂ (fun o p => o.Input' = boxIn p.1 ∧ o.Output' = boxOut p.2) ops xs)
    (hp : π.Perm (List.range ops.length)) :
    ∃ ys : List (Input × Output), vals (histOf ops) π = ys.map (fun p => (boxIn p.1, boxOut p.2)) ∧
      ys.Perm xs := by
  have hlen : ops.length = xs.length := hops.length_eq
  have hk : ∀ k : Nat, ((histOf ops)[k]?).map Op.val =
      (xs[k]?).map (fun p : Input × Output => (boxIn p.1, boxOut p.2)) := by
    intro k
    unfold histOf
    rw [List.getElem?_map]
    clear hp hlen
    induction hops generalizing k with
    | nil => rfl
    | cons h _ ih =>
      cases k with
      | zero => simp [opOf, h.1, h.2]
      | succ k => simpa using ih k
  refine ⟨π.filterMap (fun k => xs[k]?), ?_, ?_⟩
  · unfold vals
    rw [List.map_filterMap]
    congr 1
    funext k
    exact hk k
  · have := hp.filterMap (fun k => xs[k]?)
    rw [hlen, filterMap_range_getElem?] at this
    exact this

include sem package_sem in
/-- **The store's linearization is the driver's model's** (K8-8 step 2): a linearization `π` of the run's
history by the store's lintest model, when the history is failure-free and shows no foreign revision above
the seeded store's (`m` the largest revision `NoForeign` saw), is one by `linkv.pM (kSpec g0) decOp`. -/
theorem storeLin_real (g0 : HSt) (ops : List Operation) (xs : List (Input × Output)) (π : List Nat)
    (m : w64)
    (hops : List.Forall₂ (fun o p => o.Input' = boxIn p.1 ∧ o.Output' = boxOut p.2) ops xs)
    (hw : HWf g0)
    (hseed : ∀ g ∈ g0.hist, ∀ it ∈ g.items, uint.nat it.obj'.ResourceVersion' ≤ uint.nat g0.st.rv)
    (hnf : NoForeignOk g0.st.rv xs m) (hff : FailureFreeL xs)
    (hlin : IsLinearization (pMF g0 decOp) (histOf ops) π) :
    IsLinearization (linkv.pM (kSpec g0) decOp) (histOf ops) π := by
  obtain ⟨hnd, hmem, hrun, hpw⟩ := hlin
  have hp : π.Perm (List.range (histOf ops).length) := by
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro k
    rw [hmem k, List.mem_range]
    exact ⟨fun e => e.1, fun e => ⟨e, fun x => x⟩⟩
  have hlo : (histOf ops).length = ops.length := List.length_map _
  rw [hlo] at hp
  obtain ⟨ys, hys, hyx⟩ := vals_histOf_box (sem := sem) (package_sem := package_sem) ops xs π hops hp
  refine ⟨hnd, hmem, ?_, hpw⟩
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hrun
  rw [hys] at hS'
  have hdec : List.Forall₂ (fun a p => decOp a = some (p.1, ansOf p.2))
      (ys.map fun p : Input × Output => (boxIn p.1, boxOut p.2)) (ys.map plainIO) := by
    clear hS' hys hyx
    induction ys with
    | nil => exact .nil
    | cons p ys ih =>
      refine .cons ?_ ih
      exact decOp_box (sem := sem) (package_sem := package_sem) p.1 p.2
  obtain ⟨c', hc'⟩ := pMF_run g0 decOp _ _ hdec hS'
  have hmem' : ∀ p, p ∈ ys.map plainIO ↔ ∃ q ∈ xs, plainIO q = p := fun p => by
    rw [List.mem_map]
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hyx.mem_iff.mp hq, e⟩, fun ⟨q, hq, e⟩ => ⟨q, hyx.mem_iff.mpr hq, e⟩⟩
  have hnf' : NoForeignOk g0.st.rv (ys.map plainIO) m := by
    refine ⟨fun v => ?_, hnf.2.1, fun p hp => ?_⟩
    · rw [hnf.1 v]
      constructor
      · rintro ⟨q, hq, e⟩
        exact ⟨plainIO q, (hmem' _).mpr ⟨q, hq, rfl⟩, e⟩
      · rintro ⟨p, hp, e⟩
        obtain ⟨q, hq, rfl⟩ := (hmem' p).mp hp
        exact ⟨q, hq, e⟩
    · obtain ⟨q, hq, rfl⟩ := (hmem' p).mp hp
      exact hnf.2.2 q hq
  have hff' : FailureFreeL (ys.map plainIO) := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := (hmem' p).mp hp
    exact hff q hq
  obtain ⟨c'', hc''⟩ := noForeign_erase g0 _ c' m hw.1 hw.2 hseed hnf' hff' hc'
  obtain ⟨S, hS, -⟩ := pRun_run hc'' (linkv.pInit (kSpec g0)) rfl linkv.pInit_closed
  have hr : ∀ (S : linkv.PSet HSt Input) (l : List OpV) (zs : List (Input × Output)),
      List.Forall₂ (fun a p => decOp a = some (p.1, ansOf p.2)) l zs →
      run (linkv.pM (kSpec g0) decOp) S l =
        run (linkv.pSeq (kSpec g0)) S (zs.map fun p => (p.1, ansOf p.2)) := by
    intro S l zs hf
    induction hf generalizing S with
    | nil => rfl
    | cons ha _ ih =>
      simp only [List.map_cons, run]
      rw [linkv.pM_step _ decOp _ _ _ _ ha]
      split <;> simp_all
  rw [hys, show (linkv.pM (kSpec g0) decOp).init = linkv.pInit (kSpec g0) from rfl, hr _ _ _ hdec, hS]
  rfl

end go

end k8s_dist
end EtcdGrove
end Perennial
