/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/restoreFieldValueAction.lean` (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.restoreFieldValueAction

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.restoreFieldValueAction.wp_proof :
    schema.restoreFieldValueAction.spec (GF := GF) (hG := hG) := by
  intro tx b k P M
  wp_start as ⟨HP, #Hr⟩
  iunfold schema.rangeDoes at Hr
  wp_auto
  wp_apply Hr $$ [$HP] as %ks %vs ⟨%ss, #Hvs, HM⟩
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hvs
  wp_if_destruct
  · obtain ⟨v, rfl⟩ : ∃ v, ss = [v] := by
      apply List.length_eq_one_iff.1
      have := Hlen.1
      simp_all
      word
    have h0 : (0 : Int) ≤ sint.Z (W64 0) := by decide
    have hlt : sint.Z (W64 0) < sint.Z vs.len := by simp only [List.length_cons, List.length_nil] at Hlen; word
    (try wp_auto)
    (try simp only [h0, hlt, and_self, ↓reduceIte, decide_true])
    wp_apply wp_load_slice_index vs (sint.Z (W64 0)) [v] DFrac.discard v h0 $$ [Hvs] as _
    · iframe Hvs; ipureintro; rfl
    (try wp_auto)
    wp_alloc p as Hp
    ipersist Hp
    (try wp_auto)
    iapply HΦ
    iexists [v]
    iframe HM
    unfold schema.restores
    iexists p
    iframe Hp
    ipureintro; rfl
  · (try wp_auto)
    wp_alloc p as Hp
    ipersist Hp
    (try wp_auto)
    iapply HΦ
    iexists ss
    iframe HM
    unfold schema.restores
    split
    · exfalso
      simp only [List.length_cons, List.length_nil] at Hlen
      apply Hif; word
    · iexists p
      iframe Hp
      ipureintro; rfl

end proof

end EtcdGrove
end Perennial
