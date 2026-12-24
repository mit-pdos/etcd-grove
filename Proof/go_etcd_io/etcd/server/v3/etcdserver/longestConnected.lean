/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/longestConnected.lean`: a range over the ids, each
asked of the transport (`ActiveSince`), the earliest non-zero time kept. Lean-first; #102 item 6 (2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.longestConnected
public import Perennial.Spec.time.Time__IsZero

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem longestConnected.wp_proof
    (hZ : time.Time.IsZero.spec (GF := GF) (hG := hG)) :
    longestConnected.spec (GF := GF) (hG := hG) := by
  intro tr Rd membs ids
  wp_start as ⟨#Htr, HRd, Hsl⟩
  iunfold rafthttp.isTransporter at Htr
  icases Htr with ⟨%ti, %Hti, #HAS, -⟩
  subst Hti
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave %Hsll := ownSlice_len $$ Hsl
  wp_auto
  ihave IH : iprop(∃ (n lg x : w64) (old : time.Time),
      "i" ∷ i_ptr ↦ n ∗ "longest" ∷ longest_ptr ↦ lg ∗ "oldest" ∷ oldest_ptr ↦ old ∗
      "id" ∷ id_ptr ↦ x ∗ "Hsl" ∷ membs ↦* ids ∗ "HRd" ∷ Rd ∗
      "tp" ∷ tp_ptr ↦ GoInterface.ok ti ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (ids.length : Int)⌝ ∗
      "%Hlg" ∷ ⌜lg = W64 0 ∨ lg ∈ ids⌝) $$ [i longest oldest id Hsl HRd tp]
  · iexists W64 0, W64 0, zero_val w64, zero_val time.Time
    simp only [named]
    iframe
    ipureintro; exact ⟨⟨by word, by word⟩, Or.inl trivial⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < ids.length := by word
    obtain ⟨id0, Hid0⟩ : ∃ m0, ids[sint.nat n]? = some m0 := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hmem : id0 ∈ ids := List.mem_of_getElem? Hid0
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z membs.len := ⟨Hn.1, Hif⟩
    rw [ite_eq_left Hbnd]
    wp_apply wp_load_slice_index membs (sint.Z n) ids (DFrac.own 1) id0 Hn.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hid0
    (try wp_auto)
    ihave #HAS1 := HAS $$ %id0
    wp_bind (App (Val #(methods ti.ty go!"ActiveSince" ti.v)) (Val #id0))
    iapply HAS1 $$ HRd
    iintro !> %t HRd
    (try wp_auto)
    wp_apply hZ
    generalize decide (t.wall' = W64 0 ∧ t.ext' = W64 0) = b0
    cases b0
    · (try wp_auto)
      wp_apply hZ
      generalize decide (old.wall' = W64 0 ∧ old.ext' = W64 0) = b1
      cases b1
      · (try wp_auto)
        wp_apply time.Time.wp_Before
        generalize _root_.Perennial.time.Time.before _ _ = b2
        cases b2 <;> (try wp_auto) <;> wp_for_post <;>
        · iframe
          iexists n + W64 1, _, id0, _
          simp only [named]
          iframe
          ipureintro; exact ⟨⟨by word, by word⟩, by first | exact Hlg | exact Or.inr Hmem⟩
      · (try wp_auto)
        wp_apply time.Time.wp_Before
        generalize _root_.Perennial.time.Time.before _ _ = b2
        cases b2 <;> (try wp_auto) <;> wp_for_post <;>
        · iframe
          iexists n + W64 1, _, id0, _
          simp only [named]
          iframe
          ipureintro; exact ⟨⟨by word, by word⟩, by first | exact Hlg | exact Or.inr Hmem⟩
    · -- inactive: `continue`
      (try wp_auto)
      wp_for_post
      iframe
      iexists n + W64 1, lg, id0, old
      simp only [named]
      iframe
      ipureintro; exact ⟨⟨by word, by word⟩, Hlg⟩
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ
      iframe
      ipureintro; exact fun h => by cases h
    · (try wp_auto)
      iapply HΦ
      iframe
      ipureintro
      exact fun _ => ⟨Hlg.resolve_left Hif, Hif⟩

end proof

end EtcdGrove
end Perennial
