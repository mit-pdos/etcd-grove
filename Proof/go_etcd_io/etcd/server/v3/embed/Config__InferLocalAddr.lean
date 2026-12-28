/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__InferLocalAddr.lean`: the gate is asked first. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__InferLocalAddr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_ServerFeatureGate

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.InferLocalAddr.wp_proof
    (hEnabled : featuregate.featureGate.Enabled.spec (GF := GF) (hG := hG)) :
    embed.Config.InferLocalAddr.spec (GF := GF) (hG := hG) := by
  intro p g dq c K E hg hK hv
  wp_start as ⟨#Hg, Hc⟩
  wp_auto
  rw [hg]
  wp_auto
  wp_apply hEnabled g K E _ (.inr hK) $$ [$Hpkg $Hg]
  rw [hv]
  wp_auto
  iapply HΦ
  iexact Hc

end proof

end EtcdGrove
end Perennial
