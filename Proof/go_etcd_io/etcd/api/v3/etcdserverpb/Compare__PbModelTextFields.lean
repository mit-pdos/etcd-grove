/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Compare__PbModelTextFields.lean`: field by field, the union's cases apart.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelTextFields
public import Net.Proof.models_lab.pbtext.WireLemmas
public import Net.Spec.models_lab.pbtext.Encoder__WriteName
public import Net.Spec.models_lab.pbtext.Encoder__WriteInt
public import Net.Spec.models_lab.pbtext.Encoder__WriteString
public import Net.Spec.models_lab.pbtext.Encoder__WriteLiteral
public import Net.Spec.models_lab.pbtext.Encoder__WriteUnknown

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem Compare.PbModelTextFields.wp_proof
    (wp_WriteName : models_lab.pbtext.Encoder.WriteName.spec (GF := GF) (hG := hG))
    (wp_WriteInt : models_lab.pbtext.Encoder.WriteInt.spec (GF := GF) (hG := hG))
    (wp_WriteString : models_lab.pbtext.Encoder.WriteString.spec (GF := GF) (hG := hG))
    (wp_WriteLiteral : models_lab.pbtext.Encoder.WriteLiteral.spec (GF := GF) (hG := hG))
    (wp_WriteUnknown : models_lab.pbtext.Encoder.WriteUnknown.spec (GF := GF) (hG := hG)) :
    Compare.PbModelTextFields.spec (GF := GF) (hG := hG) := by
  intro l e n k
  wp_start as ⟨#Hro, He⟩
  iunfold Compare.textRoK at Hro
  icases Hro with ⟨%Hl, %b3, %bv, %b5, %uf, ⟨%f1, #F1⟩, ⟨%f2, #F2⟩, ⟨%f3, #F3, #B3⟩, ⟨%u, #F4, #HO⟩, ⟨%f5, #F5, #B5⟩, #HU, %Huf, %Hk⟩
  iunfold EtcdPb.pbUfRo at HU
  icases HU with ⟨%us, #HUc, #HUs⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  wp_join iprop(m_ptr ↦ l ∗ e_ptr ↦ e ∗ models_lab.pbtext.ownEncoderN e (n + 60)) with [m e He] as ⟨m, e, He⟩
  all_goals try (ihave He := models_lab.pbtext.ownEncoderN_mono e (m := (n + 60)) (by first | omega | (simp; done) | (simp; omega)) $$ He; first | (wp_join_done; done) | (iframe; done))
  all_goals try
    (wp_apply wp_WriteName $$ [$He] as He
     repeat any_goals first
        | (ihave He := models_lab.pbtext.ownEncoderN_mono e (m := (n + 60)) (by first | omega | (simp; done) | (simp; omega)) $$ He; first | (wp_join_done; done) | (iframe; done))
        | (wp_apply wp_WriteLiteral $$ [$He] as He)
        | (wp_apply wp_WriteInt $$ [$He] as He)
        | wp_auto
        | wp_if_destruct
     done)
  wp_join iprop(m_ptr ↦ l ∗ e_ptr ↦ e ∗ models_lab.pbtext.ownEncoderN e (n + 120)) with [m e He] as ⟨m, e, He⟩
  all_goals try (ihave He := models_lab.pbtext.ownEncoderN_mono e (m := (n + 120)) (by first | omega | (simp; done) | (simp; omega)) $$ He; first | (wp_join_done; done) | (iframe; done))
  all_goals try
    (wp_apply wp_WriteName $$ [$He] as He
     repeat any_goals first
        | (ihave He := models_lab.pbtext.ownEncoderN_mono e (m := (n + 120)) (by first | omega | (simp; done) | (simp; omega)) $$ He; first | (wp_join_done; done) | (iframe; done))
        | (wp_apply wp_WriteLiteral $$ [$He] as He)
        | (wp_apply wp_WriteInt $$ [$He] as He)
        | wp_auto
        | wp_if_destruct
     done)
  wp_join iprop(m_ptr ↦ l ∗ e_ptr ↦ e ∗ models_lab.pbtext.ownEncoderN e (n + 138 + 6 * b3.length)) with [m e He] as ⟨m, e, He⟩
  all_goals try (ihave He := models_lab.pbtext.ownEncoderN_mono e (m := (n + 138 + 6 * b3.length)) (by first | omega | (simp; done) | (simp; omega)) $$ He; first | (wp_join_done; done) | (iframe; done))
  all_goals try
    (wp_apply wp_WriteName $$ [$He] as He
     repeat any_goals first
        | (ihave He := models_lab.pbtext.ownEncoderN_mono e (m := (n + 138 + 6 * b3.length)) (by first | omega | (simp; done) | (simp; omega)) $$ He; first | (wp_join_done; done) | (iframe; done))
        | (wp_apply wp_WriteString $$ [$He] as He)
        | (wp_apply wp_bytes_to_string f3 b3 DFrac.discard $$ B3 as -)
        | wp_auto
        | wp_if_destruct
     done)
  -- the union: each switch of the generated code tests one member
  iunfold Compare.unionRo at HO
  icases HO with (%hu | ⟨%w, %x, %hu, #W⟩ | ⟨%w, %x, %hu, #W⟩ | ⟨%w, %x, %hu, #W⟩ | ⟨%w, %x, %hu, #W, #Bx⟩ | ⟨%w, %x, %hu, #W⟩)
  all_goals
    subst hu
    repeat any_goals first
      | (wp_apply wp_WriteName $$ [$He] as He)
      | (wp_apply wp_WriteInt $$ [$He] as He)
      | (wp_apply wp_WriteString $$ [$He] as He)
      | (wp_apply wp_bytes_to_string x bv DFrac.discard $$ Bx as -)
      | (wp_apply wp_bytes_to_string f5 b5 DFrac.discard $$ B5 as -)
      | (wp_apply (wp_WriteUnknown e _ us DFrac.discard uf Huf) $$ [$He $HUs] as ⟨He, -⟩)
      | (iapply HΦ; iapply (models_lab.pbtext.ownEncoderN_mono e (by first | omega | (simp; done) | (simp; omega))) $$ He; done)
      | wp_auto
      | wp_if_destruct

end proof

end EtcdGrove
end Perennial
