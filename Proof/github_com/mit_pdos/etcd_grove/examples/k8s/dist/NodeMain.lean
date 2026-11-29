/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/NodeMain.lean` (K12 S4): the checks, then
`StoreNode` or `CompactorNode` at the machine's share (`nodeArmK`), over their (draft) specs.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeMain
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreNode
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorNode
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeCount
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.AddrCount

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode Net k8s client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.k8s

section pure
variable [GooseExts]

theorem sum_nowrap (a b : w64) (ha : 0 ≤ sint.Z a) (hb : 0 ≤ sint.Z b) (h : sint.Z a + sint.Z b < 2 ^ 31) :
    sint.Z (a + b) = sint.Z a + sint.Z b := by
  word

/-- A store workload's address count is its clients, without wrapping. -/
theorem addrCount_store (w : Workload) (h : w.StoreOk) :
    sint.Z (distAddrCount w.val) = w.storeClients := by
  obtain ⟨hk, hc, hw, -, -, -, hlt, -⟩ := h
  have hk0 : w.kind = W64 0 := hk
  unfold distAddrCount Workload.val Workload.storeClients
  simp only [hk0, ↓reduceIte]
  exact sum_nowrap _ _ hc hw hlt

theorem len_of {α : Type} (l : List α) (s : GoSlice) (x : w64)
    (h : l.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len) (he : s.len = x) : (l.length : Int) = sint.Z x := by
  subst he; word

theorem ne_nil_of {α : Type} (l : List α) (s : GoSlice)
    (h : l.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len) (hne : ¬s.len = W64 0) : l ≠ [] := by
  intro he; rw [he] at h; apply hne; simp at h; word

theorem w1_ne_w0 : (W64 1 : w64) ≠ W64 0 := by decide

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

set_option hygiene false in
/-- A return: the post is `True`. -/
local macro "ret_exit" : tactic =>
  `(tactic| first | (iapply HΦ; all_goals itrivial) | (wp_auto; iapply HΦ; all_goals itrivial))

theorem NodeMain.wp_proof (sN : Workload → w64 → List GoString → List GoString → IProp GF)
    (cN : w64 → List GoString → List GoString → IProp GF)
    (hNC : NodeCount.spec (GF := GF) (hG := hG))
    (hAC : AddrCount.spec (GF := GF) (hG := hG))
    (hSN : StoreNode.spec (GF := GF) (hG := hG) sN)
    (hCN : CompactorNode.spec (GF := GF) (hG := hG) cN) :
    NodeMain.spec (GF := GF) (hG := hG) sN cN := by
  intro π w c addrs eps addrsL epsL hw
  wp_start as ⟨Htok, #Haddrs, #Heps, Hsh⟩
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_auto
  wp_if_destruct <;> try ret_exit
  wp_apply hNC
  wp_if_destruct <;> try ret_exit
  wp_if_destruct <;> try ret_exit
  wp_apply hAC
  wp_if_destruct <;> try ret_exit
  rename_i hc0 hcn hen
  have hlen := len_of addrsL addrs _ Hal Hif
  have hepsne := ne_nil_of epsL eps Hel hen
  wp_if_destruct
  · -- the store's API server machine
    have h0 := Hif
    have hk : w.kind = storeKind := h0
    have hs := hw.1 hk
    have hnc : distNodeCount w.val = w.apiservers := by
      unfold distNodeCount Workload.val; simp only [h0, ↓reduceIte]
    have hac := addrCount_store w hs
    rw [hnc] at hcn
    rw [show nodeArmK sN cN w c addrsL epsL = sN w c addrsL epsL by unfold nodeArmK; rw [if_pos hk]]
    try wp_auto
    wp_apply (hSN w c addrs eps addrsL epsL hs (by word) (by word) (by rw [hlen, hac]) hepsne) $$ [Htok Hsh]
    · iframe #; iframe
    ret_exit
  · have h0 := Hif
    wp_if_destruct
    · -- the compactor's machine
      have h1 := Hif
      have hk : w.kind = compactorKind := h1
      have hnk : ¬w.kind = storeKind := h0
      have hnc : distNodeCount w.val = W64 5 := by
        unfold distNodeCount Workload.val; simp only [h1]; rw [if_neg w1_ne_w0]; simp
      have hac : distAddrCount w.val = W64 5 := by
        unfold distAddrCount; rw [hnc]; simp only [Workload.val, h1]; rw [if_neg w1_ne_w0]
      rw [hnc] at hcn
      rw [hac] at hlen
      have hc5 : sint.Z c < 5 := by word
      have hcl : sint.nat c < addrsL.length := by word
      obtain ⟨a, ha⟩ : ∃ a, addrsL[sint.nat c]? = some a := ⟨_, List.getElem?_eq_getElem hcl⟩
      rw [show nodeArmK sN cN w c addrsL epsL = cN c addrsL epsL by
        unfold nodeArmK; rw [if_neg hnk, if_pos hk]]
      have hb : 0 ≤ sint.Z c ∧ sint.Z c < sint.Z addrs.len := ⟨by word, by word⟩
      simp only [hb]
      wp_apply (wp_load_slice_index addrs (sint.Z c) addrsL DFrac.discard a hb.1) $$ [] as -
      · iframe #; ipureintro; exact ha
      wp_apply (hCN c a eps addrsL epsL hb.1 (by unfold compactorMachines; word) ha hepsne) $$ [Htok Hsh]
      · iframe #; iframe
      ret_exit
    · ret_exit

end proof

end k8s_dist
end EtcdGrove
end Perennial
