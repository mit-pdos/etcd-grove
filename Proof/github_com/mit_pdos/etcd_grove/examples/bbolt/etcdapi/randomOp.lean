/-
Lean-first (no Rocq counterpart).

The proof of `randomOp`: a random kind (in a writable transaction any but `opSnapshot`), a random
bucket and key, and, by kind, a random value (`opPut`) or range end and limit (`opRange`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.bucket
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.key
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomValue
public import Perennial.Spec.math.rand.Intn
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem randomOp.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_bucket : bucket.spec (GF := GF) (hG := hG)) (wp_key : key.spec (GF := GF) (hG := hG))
    (wp_randomValue : randomValue.spec (GF := GF) (hG := hG)) :
    randomOp.spec (GF := GF) (hG := hG) := by
  intro w
  wp_start
  ihave #Hr : (isPkgInit (PROP := IProp GF) pkg_id.math.rand) $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Intn (W64 (uint.Z (W8 5)) + W64 1) as %x %Hx
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  wp_if_destruct
  · have hkp : (if false then (W8 (sint.Z x)).toNat ≤ 9 ∧ W8 (sint.Z x) ≠ kSnapshot
        else (W8 (sint.Z x)).toNat ≤ 5) := by
      simp only [Bool.false_eq_true, ↓reduceIte]; exact kind_ro x Hx
    generalize W8 (sint.Z x) = k at hkp ⊢
    wp_apply wp_bucket as %bk %Hbk
    try wp_auto
    wp_apply wp_key as %ky %Hky
    try wp_auto
    wp_if_destruct
    · wp_apply wp_randomValue as %v %Hv
      try wp_auto
      iapply HΦ
      ipureintro
      refine ⟨hkp, Hbk, Hky, ?_, ?_⟩
      · simp only [kPut, ↓reduceIte]; exact Hv
      · simp [kRange]
    · try wp_auto
      wp_if_destruct
      · wp_apply wp_Intn (W64 2) as %b %Hb
        · (try iframe Hr); ipureintro; decide
        try wp_auto
        wp_if_destruct
        · wp_apply wp_key as %e %He
          try wp_auto
          wp_apply wp_Intn (W64 4) as %l %Hl
          · (try iframe Hr); ipureintro; decide
          try wp_auto
          iapply HΦ
          ipureintro
          refine ⟨hkp, Hbk, Hky, by simp [kPut], ?_⟩
          simp only [kRange, ↓reduceIte]
          refine ⟨Or.inr He, ?_⟩
          have h4 : sint.Z (W64 4) = 4 := rfl
          word
        · try wp_auto
          wp_apply wp_Intn (W64 4) as %l %Hl
          · (try iframe Hr); ipureintro; decide
          try wp_auto
          iapply HΦ
          ipureintro
          refine ⟨hkp, Hbk, Hky, by simp [kPut], ?_⟩
          simp only [kRange, ↓reduceIte]
          refine ⟨Or.inl trivial, ?_⟩
          have h4 : sint.Z (W64 4) = 4 := rfl
          word
      · try wp_auto
        iapply HΦ
        ipureintro
        refine ⟨hkp, Hbk, Hky, ?_, ?_⟩
        · simp_all [kPut]
        · simp_all [kRange]
  · wp_apply wp_Intn (W64 (uint.Z (W8 9))) as %x2 %Hx2
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_if_destruct
    · try wp_auto
      have hkp : (if true then (W8 (sint.Z x2) + W8 1).toNat ≤ 9 ∧ W8 (sint.Z x2) + W8 1 ≠ kSnapshot
          else (W8 (sint.Z x2) + W8 1).toNat ≤ 5) := kind_w_hi x2 Hx2 Hif
      clear Hif
      generalize W8 (sint.Z x2) + W8 1 = k at hkp ⊢
      wp_apply wp_bucket as %bk %Hbk
      try wp_auto
      wp_apply wp_key as %ky %Hky
      try wp_auto
      wp_if_destruct
      · wp_apply wp_randomValue as %v %Hv
        try wp_auto
        iapply HΦ
        ipureintro
        refine ⟨hkp, Hbk, Hky, ?_, ?_⟩
        · simp only [kPut, ↓reduceIte]; exact Hv
        · simp [kRange]
      · try wp_auto
        wp_if_destruct
        · wp_apply wp_Intn (W64 2) as %b %Hb
          · (try iframe Hr); ipureintro; decide
          try wp_auto
          wp_if_destruct
          · wp_apply wp_key as %e %He
            try wp_auto
            wp_apply wp_Intn (W64 4) as %l %Hl
            · (try iframe Hr); ipureintro; decide
            try wp_auto
            iapply HΦ
            ipureintro
            refine ⟨hkp, Hbk, Hky, by simp [kPut], ?_⟩
            simp only [kRange, ↓reduceIte]
            refine ⟨Or.inr He, ?_⟩
            have h4 : sint.Z (W64 4) = 4 := rfl
            word
          · try wp_auto
            wp_apply wp_Intn (W64 4) as %l %Hl
            · (try iframe Hr); ipureintro; decide
            try wp_auto
            iapply HΦ
            ipureintro
            refine ⟨hkp, Hbk, Hky, by simp [kPut], ?_⟩
            simp only [kRange, ↓reduceIte]
            refine ⟨Or.inl trivial, ?_⟩
            have h4 : sint.Z (W64 4) = 4 := rfl
            word
        · try wp_auto
          iapply HΦ
          ipureintro
          refine ⟨hkp, Hbk, Hky, ?_, ?_⟩
          · simp_all [kPut]
          · simp_all [kRange]
    · try wp_auto
      have hkp : (if true then (W8 (sint.Z x2)).toNat ≤ 9 ∧ W8 (sint.Z x2) ≠ kSnapshot
          else (W8 (sint.Z x2)).toNat ≤ 5) := kind_w_lo x2 Hx2 Hif
      clear Hif
      generalize W8 (sint.Z x2) = k at hkp ⊢
      wp_apply wp_bucket as %bk %Hbk
      try wp_auto
      wp_apply wp_key as %ky %Hky
      try wp_auto
      wp_if_destruct
      · wp_apply wp_randomValue as %v %Hv
        try wp_auto
        iapply HΦ
        ipureintro
        refine ⟨hkp, Hbk, Hky, ?_, ?_⟩
        · simp only [kPut, ↓reduceIte]; exact Hv
        · simp [kRange]
      · try wp_auto
        wp_if_destruct
        · wp_apply wp_Intn (W64 2) as %b %Hb
          · (try iframe Hr); ipureintro; decide
          try wp_auto
          wp_if_destruct
          · wp_apply wp_key as %e %He
            try wp_auto
            wp_apply wp_Intn (W64 4) as %l %Hl
            · (try iframe Hr); ipureintro; decide
            try wp_auto
            iapply HΦ
            ipureintro
            refine ⟨hkp, Hbk, Hky, by simp [kPut], ?_⟩
            simp only [kRange, ↓reduceIte]
            refine ⟨Or.inr He, ?_⟩
            have h4 : sint.Z (W64 4) = 4 := rfl
            word
          · try wp_auto
            wp_apply wp_Intn (W64 4) as %l %Hl
            · (try iframe Hr); ipureintro; decide
            try wp_auto
            iapply HΦ
            ipureintro
            refine ⟨hkp, Hbk, Hky, by simp [kPut], ?_⟩
            simp only [kRange, ↓reduceIte]
            refine ⟨Or.inl trivial, ?_⟩
            have h4 : sint.Z (W64 4) = 4 := rfl
            word
        · try wp_auto
          iapply HΦ
          ipureintro
          refine ⟨hkp, Hbk, Hky, ?_, ?_⟩
          · simp_all [kPut]
          · simp_all [kRange]

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
