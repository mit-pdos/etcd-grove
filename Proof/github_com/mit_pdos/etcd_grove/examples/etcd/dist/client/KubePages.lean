/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

# What the kube workload's check reads (`kubeCheck`)

- `kubeList_all`, `kubeList_page`: the reply of a List of all the counters, and of a page of them at an earlier List's
  revision: a piece of that List, from the first key the page asks for.
- `kubePage_next`: the page after a page starts at its last key followed by a zero byte.
- `kubeSeen_mid`: a state read between two reads of one revision is at that revision too.
- `kubeInv_rec`, `kubeInv_bounds`: with no request in flight, the sum of a List made after `kubeInv_rec` lies between
  the tally's bounds.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeTallyDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeView
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
public import Proof.go_etcd_io.etcd.client.v3.ServerKVGetDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open k8s (fromL scopeL)

section pure
variable [GooseExts]

/-- The counters of a state, as a List's scope. -/
theorem scopeL_view (σ : KVState) : scopeL σ.store kubePfx true = pfxView kubePfx σ := by
  unfold k8s.scopeL pfxView KVState.kvs
  apply List.filter_congr
  intro v _
  simp [k8s.kInScope]

theorem kubeSum_take_succ (A : List EtcdKv) (j : Nat) (x : EtcdKv) (h : A[j]? = some x) :
    kubeSum (A.take (j + 1)) = kubeSum (A.take j) + kubeNum x.value := by
  rw [List.take_add_one, h]
  simp [kubeSum]

theorem kubeSum_take_le (A : List EtcdKv) (hp : ∀ x ∈ A, 0 < kubeNum x.value) (j : Nat) :
    0 ≤ kubeSum (A.take j) ∧ kubeSum (A.take j) ≤ kubeSum A := by
  induction A generalizing j with
  | nil => simp [kubeSum]
  | cons a l ih =>
    cases j with
    | zero =>
      have := (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) l.length)
      rw [List.take_length] at this
      have ha := hp a List.mem_cons_self
      simp only [kubeSum, List.take_zero, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at this ⊢
      omega
    | succ j =>
      have := (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) j)
      have ha := hp a List.mem_cons_self
      simp only [kubeSum, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- A counter's number, read as `kubeValue` does. -/
theorem kubeKvOk.num {x : EtcdKv} (h : kubeKvOk x) :
    kubeCnt (some x) ∧ (kubeN (some x) : Int) = kubeNum x.value ∧ 0 < kubeNum x.value := by
  obtain ⟨-, m, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro v hv; cases hv; exact ⟨m, h1, h2, h3⟩
  · rw [kubeN_some h2 h3, h3, kubeNum_str m h2]
  · rw [h3, kubeNum_str m h2]; omega

/-- **The page after `m` elements** starts at the last one's key and a zero byte. -/
theorem kubePage_next (s : KVStore) (st : GoString) (A : List EtcdKv) (n m : Nat)
    (h : fromL s kubePfx true st = A.drop n) (hm0 : 0 < m) (x : EtcdKv) (hx : (A.drop n)[m - 1]? = some x) :
    fromL s kubePfx true (x.key ++ [W8 0]) = A.drop (n + m) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hx
  have hlt' : m - 1 < (fromL s kubePfx true st).length := by rw [h]; exact hlt
  have hn := k8s.fromL_next s kubePfx true st m hm0 (by omega)
  have he' : (fromL s kubePfx true st)[m - 1]'hlt' = x := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlt', h, hx]
  rw [he'] at hn
  rw [hn, h, List.drop_drop]

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The reply of a List of all the counters.** -/
theorem kubeList_all (resp : go_etcd_io.etcd.client.v3.kubernetes.ListResponse) (σ : KVState) :
    k8s.listRespIs (GF := GF) resp σ kubePfx true (W64 0) (W64 0) kubePfx ⊢
      ⌜resp.Revision' = W64 (σ.rev : Int)⌝ ∗ ∃ ps, resp.Kvs' ↦* ps ∗ [∗list] q;kv ∈ ps;pfxView kubePfx σ, txn.kvIs q kv := by
  unfold k8s.listRespIs
  rw [show σ.readRev (W64 0) = σ.rev by simp [KVState.readRev], show σ.at σ.rev = σ.store from rfl]
  simp only [↓reduceIte, show k8s.limN (W64 0) = 0 by decide, k8s.pageKvsL_eq, k8s.fromL_kp, scopeL_view]
  iintro ⟨%h, H⟩
  iframe H
  ipureintro; exact h.1

/-- **The reply of a page, at the revision of the List that read `σ`**: at most `m` of the counters `A` it read, from
the `n`-th, and how many are left from there. -/
theorem kubeList_page (γh : GName) (σ₀ σ σ' : KVState) (resp : go_etcd_io.etcd.client.v3.kubernetes.ListResponse)
    (m n : Nat) (st : GoString) (hm : 0 < m ∧ m < 2 ^ 63) (hr : 1 ≤ σ.rev ∧ σ.rev < 2 ^ 63)
    (hle : σ'.readRev (W64 (σ.rev : Int)) ≤ σ'.rev)
    (hst : fromL σ.store kubePfx true st = (pfxView kubePfx σ).drop n) :
    k8s.listRespIs (GF := GF) resp σ' kubePfx true (W64 (σ.rev : Int)) (W64 (m : Int)) st ∗
        mirSeen (Gg := hG.goose_globalGS) γh σ₀ σ ∗ mirSeen (Gg := hG.goose_globalGS) γh σ₀ σ' ⊢
      ⌜resp.Count' = W64 (((pfxView kubePfx σ).drop n).length : Int)⌝ ∗
        ∃ ps, resp.Kvs' ↦* ps ∗ [∗list] q;kv ∈ ps;((pfxView kubePfx σ).drop n).take m, txn.kvIs q kv := by
  have hrr : σ'.readRev (W64 (σ.rev : Int)) = σ.rev := by
    have h1 : sint.Z (W64 (σ.rev : Int)) = σ.rev := by word
    unfold KVState.readRev
    rw [ite_eq_right (by rw [h1]; omega), show sint.nat (W64 (σ.rev : Int)) = (sint.Z (W64 (σ.rev : Int))).toNat from rfl, h1]
    omega
  have hlim : k8s.limN (W64 (m : Int)) = m := by
    have h1 : sint.Z (W64 (m : Int)) = m := by word
    unfold k8s.limN
    rw [ite_eq_left (by rw [h1]; omega), show sint.nat (W64 (m : Int)) = (sint.Z (W64 (m : Int))).toNat from rfl, h1]
    omega
  rw [hrr] at hle
  iintro ⟨H, #H1, #H2⟩
  ihave %hat := mirSeen_at (Gg := hG.goose_globalGS) γh σ₀ σ σ' σ.rev $$ H1 H2
  have hs : σ'.at σ.rev = σ.store := (hat (Nat.le_refl _) hle).symm
  iunfold k8s.listRespIs at H
  rw [hrr, hs, hlim, k8s.pageKvsL_eq, hst]
  simp only [↓reduceIte, show m ≠ 0 by omega]
  icases H with ⟨%h, H⟩
  iframe H
  ipureintro; exact h.2

/-- **A state read between two reads of one revision is that revision's.** -/
theorem kubeSeen_mid (γh : GName) (σ₀ σ1 σ2 σ3 : KVState) (h12 : σ1.changes <+: σ2.changes)
    (h23 : σ2.changes <+: σ3.changes) (hr : σ3.rev = σ1.rev) :
    mirSeen (GF := GF) (Gg := hG.goose_globalGS) γh σ₀ σ1 ∗ mirSeen (Gg := hG.goose_globalGS) γh σ₀ σ2 ∗
      mirSeen (Gg := hG.goose_globalGS) γh σ₀ σ3 ⊢ ⌜σ2.store = σ1.store⌝ := by
  iintro ⟨#H1, #H2, #H3⟩
  iunfold mirSeen at H1
  iunfold mirSeen at H2
  iunfold mirSeen at H3
  icases H1 with ⟨%h1, -⟩
  icases H2 with ⟨%h2, -⟩
  icases H3 with ⟨%h3, -⟩
  ipureintro
  have e1 := h1.1.rev_eq
  have e2 := h2.1.rev_eq
  have e3 := h3.1.rev_eq
  have l1 := h12.length_le
  have l2 := h23.length_le
  have he : σ2.rev = σ1.rev := by omega
  have := KVExt.at_eq h1.1 h2.1 h12 σ1.rev (Nat.le_refl _)
  rw [show σ2.store = σ2.at σ2.rev from rfl, he, ← this]; rfl

/-- **What is recorded has happened**: a bound on the log for the List to come. -/
theorem kubeInv_rec (γ : KubeNames) (γv : GName) (tl : KTally) :
    kubeInv (GF := GF) (Gg := hG.goose_globalGS) γ γv ∗ kubeRec (Gg := hG.goose_globalGS) γ tl ⊢
      |={⊤}=> kubeRec (Gg := hG.goose_globalGS) γ tl ∗ ∃ F0 : List Nat, monoListLbOwn γ.log F0 ∗
        ⌜(∀ i ∈ tl.2.2.2.2, i ∈ F0) ∧ tl.1 ≤ 25600 ∧ tl.2.1 ≤ 25600 ∧ tl.2.2.1 ≤ 25600 ∧ tl.2.2.2.1 ≤ 25600⌝ :=
  kubeInv_upd γ γv _ _ fun v => (kubeW_rec (Gg := hG.goose_globalGS) γ v tl).trans BIUpdate.intro

/-- **The bounds**, for a List made after `kubeInv_rec`, no request being in flight. -/
theorem kubeInv_bounds (γ : KubeNames) (γv : GName) (u : List EtcdKv) (tl : KTally) (F0 : List Nat) (n : Nat → Nat)
    (h0 : ∀ i ∈ tl.2.2.2.2, i ∈ F0) :
    kubeInv (GF := GF) (Gg := hG.goose_globalGS) γ γv ∗ kubeRec (Gg := hG.goose_globalGS) γ tl ∗
        ([∗list] c ∈ List.range 4, kubeSlot (Gg := hG.goose_globalGS) γ c (n c, none)) ∗
        kubeSnap (Gg := hG.goose_globalGS) γ F0 u ⊢
      |={⊤}=> kubeRec (Gg := hG.goose_globalGS) γ tl ∗
        ([∗list] c ∈ List.range 4, kubeSlot (Gg := hG.goose_globalGS) γ c (n c, none)) ∗
        ⌜(tl.1 : Int) - tl.2.2.1 - tl.2.2.2.1 ≤ kubeSum u ∧ kubeSum u ≤ (tl.1 : Int) + tl.2.1 - tl.2.2.1⌝ := by
  apply kubeInv_upd γ γv
  intro v
  iintro ⟨HW, Hr, Hs, #Hsn⟩
  ihave %h := kubeW_bounds (Gg := hG.goose_globalGS) γ v u tl F0 n h0 $$ [HW Hr Hs Hsn]
  · iframe HW Hr Hs Hsn
  imodintro
  iframe HW Hr Hs
  ipureintro; exact h

end ghost

end etcd_dist_client
end EtcdGrove
end Perennial
