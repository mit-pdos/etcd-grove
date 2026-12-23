/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/UnsafeReadLeasePrimaryClaim.lean` (lease timing S5
stage B, #90, 2026-12-07). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadLeasePrimaryClaim
public import Spec.encoding.binary.bigEndian__Uint64
public import Perennial.Proof.encoding.binary.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.UnsafeReadLeasePrimaryClaim.wp_proof
    (hU : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG)) :
    schema.UnsafeReadLeasePrimaryClaim.spec (GF := GF) (hG := hG) := by
  intro r Tok
  wp_start as ⟨#Hcl, HT⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hbinit := encoding.binary.isInit_access $$ Hbin
  icases Hbinit with ⟨-, #Hbe, -⟩
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨⟨%mb, #Hmb, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%lk, #Hlk, #Hlkb⟩⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  unfold claimRangeSpec
  wp_auto
  wp_bind (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #mb)) (Val #lk))
    (Val #(slice.nil))) (Val #(W64 0)))
  iapply Hcl $$ %mb %lk %_ Hmb Hlkb HT
  iintro %ks %vs ⟨#Hvs, HT⟩
  (try wp_auto)
  unfold svValsA
  icases Hvs with ⟨%ss, #Hss, (%h | ⟨%s, %rest, %h, #Hacc⟩)⟩
  · -- no value: `len(vs) == 0`
    subst h
    ihave %Hlen := ownSlice_len _ _ _ $$ Hss
    have hl : vs.len = W64 0 := by simp only [List.length_nil] at Hlen; word
    wp_if_destruct
    · iapply HΦ $$ HT
    · exact absurd hl Hif
  · subst h
    ihave %Hlen := ownSlice_len _ _ _ $$ Hss
    have h0 : (0 : Int) ≤ sint.Z (W64 0) := by decide
    have hlt : sint.Z (W64 0) < sint.Z vs.len := by simp only [List.length_cons] at Hlen; word
    wp_if_destruct
    · simp only [List.length_cons] at Hlen; word
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0, hlt⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z vs.len))]
    wp_apply wp_load_slice_index vs (sint.Z (W64 0)) (s :: rest) DFrac.discard s h0 $$ [Hss] as _
    · iframe Hss; ipureintro; rfl
    (try wp_auto)
    wp_if_destruct
    · -- a 16-byte value: decoded
      have h16 : s.len = W64 16 := by simpa using Hif
      icases Hacc $$ HT with ⟨%dq, %bs, Hs, Hback⟩
      ihave %Hsl := ownSlice_len _ _ _ $$ Hs
      ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
      have hlenZ : sint.Z s.len = 16 := by rw [h16]; decide
      have hbl : bs.length = 16 := by
        have h := Hsl.1; rw [h16] at h; exact h.trans (by decide)
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0, hlt⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z vs.len))]
      wp_apply wp_load_slice_index vs (sint.Z (W64 0)) (s :: rest) DFrac.discard s h0 $$ [Hss] as _
      · iframe Hss; ipureintro; rfl
      (try wp_auto)
      -- `vs[0][:8]`
      have h8z : sint.Z (W64 8) = 8 := by decide
      have Hsb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ sint.Z s.cap :=
        ⟨by decide, by decide, by have := Hwf.2; rw [hlenZ] at this; rw [h8z]; omega⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true Hsb0)]
      icases (ownSlice_slice (W64 0) (W64 8) s dq bs ⟨by decide, by decide, by rw [hlenZ, h8z]; decide⟩).1
        $$ Hs with ⟨H0, H1, H2⟩
      rw [show sint.nat (W64 0) = 0 by decide, show sint.nat (W64 8) = 8 by decide]
      have hl1 : (subslice 0 8 bs).length = 8 := by simp [subslice, hbl]
      have hl2 : (bs.drop 8).length = 8 := by simp [hbl]
      rw [← List.append_nil (subslice 0 8 bs)]
      (try wp_auto)
      wp_apply (hU _ (slice.slice s w8 (W64 0) (W64 8)) (subslice 0 8 bs) [] dq hl1) $$ [$H1] as H1
      (try wp_auto)
      -- `vs[0][8:]`
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0, hlt⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z vs.len))]
      wp_apply wp_load_slice_index vs (sint.Z (W64 0)) (s :: rest) DFrac.discard s h0 $$ [Hss] as _
      · iframe Hss; ipureintro; rfl
      (try wp_auto)
      have Hsb8 : 0 ≤ sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap :=
        ⟨by decide, by rw [hlenZ, h8z]; decide, Hwf.2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true Hsb8)]
      rw [← List.append_nil (bs.drop 8)]
      (try wp_auto)
      wp_apply (hU _ (slice.slice s w8 (W64 8) s.len) (bs.drop 8) [] dq hl2) $$ [$H2] as H2
      (try wp_auto)
      simp only [List.append_nil]
      ihave Hs := (ownSlice_slice (W64 0) (W64 8) s dq bs ⟨by decide, by decide, by rw [hlenZ, h8z]; decide⟩).2
        $$ [H0 H1 H2]
      · rw [show sint.nat (W64 0) = 0 by decide, show sint.nat (W64 8) = 8 by decide]
        iframe H0 H1 H2
      ihave HT := Hback $$ Hs
      iapply HΦ $$ HT
    · -- `len(vs[0]) != 16`: no claim
      (try wp_auto)
      iapply HΦ $$ HT

end proof

end EtcdGrove
end Perennial
