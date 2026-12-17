/-
**Witness of `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk`** (etcd-grove#94 N9b,
2026-12-15): `implSpec` of a concrete model body, proved in every semantics instance with Lean's three
axioms only, so that reading the opaque `CheckClient.impl` as the model turns the axiom into a theorem
(coordinator-E 7742304004, 7742502006). The model returns, as the real one does once it has started the
per-endpoint goroutines (`feature_support_checker.go:116`, `:133`) or logged an unknown feature (`:118`).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.feature.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace storagefeature

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `CheckClient`'s model: it returns. -/
theorem defaultFeatureSupportChecker.CheckClient.implOk_witness :
    defaultFeatureSupportChecker.CheckClient.implSpec (GF := GF) (hG := hG)
      (λ: "f", λ: "ctx", λ: "c", λ: "feature", #() : val) := by
  intro p ctx cl f
  wp_start as ⟨_, Hok⟩
  iunfold k8s_io.apiserver.pkg.storage.etcd3.checkClientOk at Hok
  icases Hok with ⟨%kc, %c', %mp, %mu, %h, %cx, %hpure, -⟩
  obtain ⟨rfl, rfl, -⟩ := hpure
  wp_auto
  iapply HΦ
  ipureintro; trivial

end witnesses

end storagefeature
end EtcdGrove
end Perennial
