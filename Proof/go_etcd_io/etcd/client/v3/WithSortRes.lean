/-
Proof of `Spec/go_etcd_io/etcd/client/v3/WithSortRes.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.WithSortRes
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem WithSort.wp_proofRes : WithSort.specRes (GF := GF) (hG := hG) := by
  intro target order
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist target
  imodintro
  iapply HΦ
  -- the captured `order`: the caller's, or `SortNone` once the closure has rewritten it
  iexists iprop(∃ v : w64, order_ptr ↦ v ∗
    ⌜v = order ∨ (target = W64 0 ∧ order = W64 1 ∧ v = W64 0)⌝)
  isplitl [order]
  · iexists order
    iframe order
    ipureintro; left; rfl
  unfold optSpecRes
  imodintro
  iintro %opp %op %o
  wp_start as ⟨⟨%v, Hord, %Hv⟩, Hop, #Hat⟩
  iapply wp_fupd
  simp only [go_etcd_io.etcd.client.v3.SortAscend, go_etcd_io.etcd.client.v3.SortByKey,
    go_etcd_io.etcd.client.v3.SortNone]
  wp_auto
  -- the value the closure stores, and what is left in `order`
  have Hfin : ∀ (w : w64) (r : Loc), w = (if target = W64 0 ∧ order = W64 1 then W64 0 else order) →
      ⊢ ⌜r ≠ null⌝ -∗ r ↦□ go_etcd_io.etcd.client.v3.SortOption.mk target w -∗ opFullAt (GF := GF) op o -∗
        opFullAt { op with sort' := r } (withSortM target order o) := by
    intro w r hw
    iintro %Hnn #Hr #Hat
    unfold opFullAt opAt OpFields
    icases Hat with ⟨⟨%Hf, #He⟩, #Hk, %Ht, #Hv, #Hs⟩
    simp only [withSortM]
    iframe #
    isplitl []
    · ipureintro; simp_all
    isplitl []
    · ipureintro; simp_all
    unfold opSortAt
    simp only [↓reduceIte]
    rw [← hw]
    iexact Hr
  wp_if_destruct
  · wp_if_destruct
    · (try wp_auto)
      ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
      ipersist «$r0»
      imodintro
      iapply HΦ
      iframe Hop
      have ho : order = W64 1 := by rcases Hv with h | ⟨-, h, -⟩ <;> simp_all
      isplitl [Hord]
      · iexists W64 0
        iframe Hord
        ipureintro; right; simp [ho]
      iapply (Hfin (W64 0) _ (by simp [ho])) $$ %Hnn «$r0» Hat
    · (try wp_auto)
      ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
      ipersist «$r0»
      imodintro
      iapply HΦ
      iframe Hop
      isplitl [Hord]
      · iexists v
        iframe Hord
        ipureintro; simpa using Hv
      iapply (Hfin v _ (by rcases Hv with h | ⟨-, h, h'⟩ <;> simp_all)) $$ %Hnn «$r0» Hat
  · (try wp_auto)
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
    ipersist «$r0»
    imodintro
    iapply HΦ
    iframe Hop
    isplitl [Hord]
    · iexists v
      iframe Hord
      ipureintro; exact Hv
    iapply (Hfin v _ (by rcases Hv with h | ⟨h, -, -⟩ <;> simp_all)) $$ %Hnn «$r0» Hat

end proof

end EtcdGrove
end Perennial
