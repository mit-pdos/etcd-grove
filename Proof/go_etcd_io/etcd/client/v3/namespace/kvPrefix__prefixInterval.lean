/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__prefixInterval.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixInterval
public import Spec.go_etcd_io.etcd.client.v3.namespace.prefixInterval

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem kvPrefix.prefixInterval.wp_proof
    (wp_PI : EtcdGrove.prefixInterval.spec (GF := GF) (hG := hG)) :
    kvPrefix.prefixInterval.spec (GF := GF) (hG := hG) := by
  intro kv q ksl esl key e dk de
  wp_start as ⟨#Hq, Hk, He, %Hsz⟩
  try wp_auto
  wp_apply (wp_PI q ksl esl key e dk de) $$ [Hk He] as %k' %e' ⟨Hk, He, Hk', He', %Hnil⟩
  · iframe
    ipureintro; exact Hsz
  try wp_auto
  iapply HΦ
  iframe
  ipureintro; exact Hnil

end proof

end EtcdGrove
end Perennial
