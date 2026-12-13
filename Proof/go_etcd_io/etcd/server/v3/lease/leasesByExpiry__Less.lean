/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasesByExpiry__Less.lean`. Lean-first (no Rocq
counterpart); the lease-read plan (2026-10-31), as `MembersByID.Less`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasesByExpiry__Less
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.leasesByExpiry.Less.wp_proof
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG)) :
    lease.leasesByExpiry.Less.spec (GF := GF) (hG := hG) := by
  intro γl sl ls dq i j a b oe t
  wp_start as ⟨Hs, #Hls, Htt, %Hb, Hfr, #Ht, %Hij⟩
  wp_auto
  obtain ⟨hi0, hj0, ha, hb⟩ := Hij
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  have hilt : sint.nat i < ls.length := (List.getElem?_eq_some_iff.1 ha).1
  have hjlt : sint.nat j < ls.length := (List.getElem?_eq_some_iff.1 hb).1
  have Hbi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := by have := Hl.1; refine ⟨hi0, ?_⟩; word
  have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := by have := Hl.1; refine ⟨hj0, ?_⟩; word
  ihave #Ha := BigSepL.bigSepL_lookup (Φ := fun _ l => isLeaseObj (GF := GF) γl l) ha $$ Hls
  ihave #Hb' := BigSepL.bigSepL_lookup (Φ := fun _ l => isLeaseObj (GF := GF) γl l) hb $$ Hls
  try simp only [Hbi, _root_.and_self, ite_true]
  wp_apply wp_load_slice_index sl (sint.Z i) _ dq a hi0 $$ [Hs] as Hs
  · iframe; ipureintro; exact ha
  icases (BigSepL.bigSepL_lookup_acc (Φ := fun k x => expiryFrag (GF := GF) x (oe k)) ha).1 $$ Hfr
    with ⟨Hfa, Hfr⟩
  wp_apply hRem γl a (oe (sint.nat i)) none t _ (.inl rfl) $$ [$Ht $Ha $Htt $Hfa]
    as %di ⟨Htt, Hfa, %ea, %Hea, -, -, #Hra⟩
  · isplitr
    · ipureintro; exact Hb
    iapply leaseAnchor_none_intro
  ihave Hfr := Hfr $$ Hfa
  rw [list_set_lookup_self ls (sint.nat i) a ha]
  (try wp_auto)
  try simp only [Hbj, _root_.and_self, ite_true]
  wp_apply wp_load_slice_index sl (sint.Z j) _ dq b hj0 $$ [Hs] as Hs
  · iframe; ipureintro; exact hb
  -- the second call is passed the first's reading (or `t`, under `leasesNoExpiry`)
  iunfold remainingAt at Hra
  icases Hra with (%Hne | ⟨%sa, %u, #Hsa, #Hu, %Htu, -, %Hda, -⟩)
  · icases (BigSepL.bigSepL_lookup_acc (Φ := fun k x => expiryFrag (GF := GF) x (oe k)) hb).1 $$ Hfr
      with ⟨Hfb, Hfr⟩
    wp_apply hRem γl b (oe (sint.nat j)) none t _ (.inl rfl) $$ [$Ht $Hb' $Htt $Hfb]
      as %dj ⟨Htt, Hfb, %eb, %Heb, -, -, -⟩
    · isplitr
      · ipureintro; exact Hb
      iapply leaseAnchor_none_intro
    ihave Hfr := Hfr $$ Hfb
    rw [list_set_lookup_self ls (sint.nat j) b hb]
    (try wp_auto)
    iapply HΦ
    iframe
    iexists ea, eb
    isplitr
    · ipureintro; exact Hea
    isplitr
    · ipureintro; exact Heb
    ileft; ipureintro; exact Hne
  · icases (BigSepL.bigSepL_lookup_acc (Φ := fun k x => expiryFrag (GF := GF) x (oe k)) hb).1 $$ Hfr
      with ⟨Hfb, Hfr⟩
    wp_apply hRem γl b (oe (sint.nat j)) none u _ (.inl rfl) $$ [$Hu $Hb' $Htt $Hfb]
      as %dj ⟨Htt, Hfb, %eb, %Heb, -, -, #Hrb⟩
    · isplitr
      · ipureintro; exact Hb
      iapply leaseAnchor_none_intro
    ihave Hfr := Hfr $$ Hfb
    rw [list_set_lookup_self ls (sint.nat j) b hb]
    (try wp_auto)
    iapply HΦ
    iframe
    iexists ea, eb
    isplitr
    · ipureintro; exact Hea
    isplitr
    · ipureintro; exact Heb
    iunfold remainingAt at Hrb
    icases Hrb with (%Hne | ⟨%sb, %v, #Hsb, #Hv, %Huv, -, %Hdb, -⟩)
    · ileft; ipureintro; exact Hne
    iright
    iexists sa, sb, u, v, di, dj
    iframe Hsa Hsb Hv
    ipureintro
    exact ⟨Htu, Huv, rfl, Hda, Hdb⟩

end proof

end EtcdGrove
end Perennial
