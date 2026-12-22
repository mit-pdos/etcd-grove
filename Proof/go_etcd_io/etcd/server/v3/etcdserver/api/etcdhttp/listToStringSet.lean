/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/listToStringSet.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.listToStringSet
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! The range loop is proved by `wp_slice_for_range_ro`, at the `slice.forRange` it is about, not unfolded by
`wp_auto`. -/
attribute [-instance] pure_wp_slice_for_range

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.listToStringSet.wp_proof :
    etcdhttp.listToStringSet.spec (GF := GF) (hG := hG) := by
  intro sl xs dq
  wp_start as Hsl
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Unit)) as %mp Hm
  wp_apply (membership.wp_slice_for_range_ro (V := GoString) _ sl xs dq _
    (fun i => iprop(∃ (x : GoString) (m : GMap GoString Unit), s_ptr ↦ x ∗ set_ptr ↦ mp ∗ mp ↦$ m ∗
      ⌜∀ k, (m !! k).isSome ↔ k ∈ xs.take i⌝))) $$ Hsl [s set Hm]
  · iexists _, _
    iframe
    ipureintro; intro k; simp
  · imodintro
    iintro %i %x %hx ⟨%x0, %m, Hs, Hset, Hm, %Hk⟩ Hsl
    wp_auto
    wp_apply (wp_mapInsert (K := GoString) (V := Unit)) $$ Hm as Hm
    isplitr
    · ipureintro; rfl
    iframe Hsl
    iexists _, _
    iframe
    ipureintro
    intro k
    rw [List.take_add_one, hx, GMap.lookup_insert_eq_iff]
    by_cases h : x = k
    · subst h; simp
    · simp only [h, ↓reduceIte, Hk]; simp [Ne.symm h]
  iintro ⟨%x0, %m, Hs, Hset, Hm, %Hk⟩ Hsl
  rw [List.take_length] at Hk
  wp_auto
  iapply HΦ
  iframe
  ipureintro; exact Hk

end proof

end EtcdGrove
end Perennial
