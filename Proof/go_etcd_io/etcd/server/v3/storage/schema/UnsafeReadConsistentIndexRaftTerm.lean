/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/UnsafeReadConsistentIndexRaftTerm.lean` (M5 bootfix,
2026-12-10). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadConsistentIndexRaftTerm
public import Spec.encoding.binary.bigEndian__Uint64
public import Perennial.Proof.encoding.binary.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.UnsafeReadConsistentIndexRaftTerm.wp_proof
    (hU : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG)) :
    schema.UnsafeReadConsistentIndexRaftTerm.spec (GF := GF) (hG := hG) := by
  intro r ViewR Tok
  wp_start as ⟨#Hrd, HT⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hbinit := encoding.binary.isInit_access $$ Hbin
  icases Hbinit with ⟨-, #Hbe, -⟩
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨⟨%mb, #Hmb, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%rk, #Hrk, #Hrkb⟩, -⟩
  unfold metaRangeSpecR
  wp_auto
  wp_bind (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #mb)) (Val #rk))
    (Val #(slice.nil))) (Val #(W64 0)))
  iapply Hrd $$ %mb %rk %_ Hmb Hrkb HT
  iintro %x %ks %vs HV ⟨#Hvs, HT⟩
  wp_auto
  unfold metaValsR
  rcases x with _ | ⟨i, t⟩
  · -- the key absent or not 16 bytes: `(0, 0, false)`
    icases Hvs with (#Hvs | ⟨%s, #Hvs, #Hacc⟩)
    · ihave %Hlen := ownSlice_len _ _ _ $$ Hvs
      have hl : vs.len = W64 0 := by simp only [List.length_nil] at Hlen; word
      rw [show decide (vs.len = W64 0) = true by simp [hl]]
      wp_auto
      simp only [raftTermRet]
      iapply HΦ $$ HV HT
    · ihave %Hlen := ownSlice_len _ _ _ $$ Hvs
      have hl : vs.len = W64 1 := by simp only [List.length_singleton] at Hlen; word
      rw [show decide (vs.len = W64 0) = false by simp [hl]]
      wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hl]; decide))]
      wp_apply wp_load_slice_index vs (sint.Z (W64 0)) [s] DFrac.discard s (by decide) $$ [Hvs] as _
      · iframe Hvs; ipureintro; rfl
      icases Hacc $$ HT with ⟨%dq, %bs, %hbl, Hs, Hb⟩
      ihave %Hsl := ownSlice_len _ _ _ $$ Hs
      have hsl : s.len ≠ W64 16 := by
        intro h; apply hbl; rw [Hsl.1, h]; decide
      (try wp_auto)
      rw [decide_eq_false hsl]
      wp_auto
      simp only [raftTermRet]
      iapply HΦ $$ HV
      iapply Hb $$ Hs
  · -- the key's 16 bytes: `(index, raftTerm, true)`
    icases Hvs with ⟨%s, #Hvs, #Hacc⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hvs
    have hl : vs.len = W64 1 := by simp only [List.length_singleton] at Hlen; word
    rw [show decide (vs.len = W64 0) = false by simp [hl]]
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hl]; decide))]
    wp_apply wp_load_slice_index vs (sint.Z (W64 0)) [s] DFrac.discard s (by decide) $$ [Hvs] as _
    · iframe Hvs; ipureintro; rfl
    icases Hacc $$ HT with ⟨%dq, Hs, Hb⟩
    ihave %Hsl := ownSlice_len _ _ _ $$ Hs
    have hs16 : s.len = W64 16 := by
      simp only [List.length_append, u64Be_length] at Hsl; word
    rw [decide_eq_true hs16]
    wp_auto
    have hl8 : (u64Be i).length = 8 := u64Be_length i
    have hsub8 : subslice 0 8 (u64Be i ++ u64Be t) = u64Be i := by
      unfold subslice
      rw [List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop8 : (u64Be i ++ u64Be t).drop 8 = u64Be t := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
    have htake8 : (u64Be i ++ u64Be t).take 8 = u64Be i := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hsub816 : subslice 8 (u64Be i ++ u64Be t).length (u64Be i ++ u64Be t) = u64Be t := by
      unfold subslice
      rw [List.take_length, hdrop8]
    have h8z : sint.Z (W64 8) = 8 := by decide
    have hlenZ : sint.Z s.len = 16 := by rw [hs16]; decide
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
    -- `vs[0][:8]`: the index
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hl]; decide))]
    wp_apply wp_load_slice_index vs (sint.Z (W64 0)) [s] DFrac.discard s (by decide) $$ [Hvs] as _
    · iframe Hvs; ipureintro; rfl
    (try wp_auto)
    have Hsb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ sint.Z s.cap :=
      ⟨by decide, by decide, by rw [h8z]; have := Hwf.2; rw [hlenZ] at this; omega⟩
    (try simp only [Hsb0, _root_.and_self, ite_true])
    icases (ownSlice_slice (W64 0) (W64 8) s dq _
      ⟨by decide, by decide, by rw [h8z, hlenZ]; omega⟩).1 $$ Hs with ⟨-, H1, H2⟩
    rw [show sint.nat (W64 0) = 0 by decide, show sint.nat (W64 8) = 8 by decide, hsub8]
    (try wp_auto)
    wp_apply (wp_beUint64 hU _ (slice.slice s w8 (W64 0) (W64 8)) i dq) $$ [$H1] as H1
    (try wp_auto)
    ihave Hs := ownSlice_combine (W64 8) s dq (u64Be i) ((u64Be i ++ u64Be t).drop 8)
      (W64 0) s.len ⟨by rw [hl8]; decide, by decide, by decide, by rw [h8z, hlenZ]; omega⟩
      $$ H1 H2
    ihave Hs := (ownSlice_trivial_slice s dq _).2 $$ Hs
    rw [hdrop8]
    -- `vs[0][8:]`: the raft term
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hl]; decide))]
    wp_apply wp_load_slice_index vs (sint.Z (W64 0)) [s] DFrac.discard s (by decide) $$ [Hvs] as _
    · iframe Hvs; ipureintro; rfl
    (try wp_auto)
    have Hsb8 : 0 ≤ sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap :=
      ⟨by decide, by rw [h8z, hlenZ]; omega, Hwf.2⟩
    (try simp only [Hsb8, _root_.and_self, ite_true])
    icases (ownSlice_slice (W64 8) s.len s dq _
      ⟨by decide, by rw [h8z, hlenZ]; omega, Int.le_refl _⟩).1 $$ Hs with ⟨H0, H1, -⟩
    rw [show sint.nat (W64 8) = 8 by decide, ← Hsl.1, hsub816, htake8]
    (try wp_auto)
    wp_apply (wp_beUint64 hU _ (slice.slice s w8 (W64 8) s.len) t dq) $$ [$H1] as H1
    (try wp_auto)
    ihave Hs := ownSlice_combine (W64 8) s dq (u64Be i) (u64Be t) (W64 0) s.len
      ⟨by rw [hl8]; decide, by decide, by decide, by rw [h8z, hlenZ]; omega⟩ $$ H0 H1
    ihave Hs := (ownSlice_trivial_slice s dq _).2 $$ Hs
    (try wp_auto)
    simp only [raftTermRet]
    iapply HΦ $$ HV
    iapply Hb $$ Hs

end proof

end EtcdGrove
end Perennial
