/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/updateCipherSuites.lean`: both tests fail. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.updateCipherSuites

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.updateCipherSuites.wp_proof :
    embed.updateCipherSuites.spec (GF := GF) (hG := hG) := by
  intro tls t ss h0
  wp_start as Ht
  wp_auto
  have hf : ¬ sint.Z (W64 0) < sint.Z ss.len := by rw [h0]; decide
  by_cases h : sint.Z (W64 0) < sint.Z t.CipherSuites'.len
  all_goals
    simp only [h, hf, _root_.decide_true, _root_.decide_false]
    wp_auto
    try (simp only [hf, _root_.decide_false]; wp_auto)
    try (simp only [hf, _root_.decide_false]; wp_auto)
    iapply HΦ; iexact Ht

end proof

end EtcdGrove
end Perennial
