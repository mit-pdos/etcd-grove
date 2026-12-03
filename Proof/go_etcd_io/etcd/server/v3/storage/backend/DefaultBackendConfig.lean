/-
The proof of `backend.DefaultBackendConfig` (`Spec/.../storage/backend/DefaultBackendConfig.lean`): the
three defaults read from `backendInit`'s points-to facts. Lean-first (no Rocq counterpart); KC-16.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.DefaultBackendConfig

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.DefaultBackendConfig.wp_proof :
    backend.DefaultBackendConfig.spec (GF := GF) (hG := hG) := by
  intro lg
  wp_start as #Hpkg
  ihave Hbi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hbi with ⟨-, -, -, -, -, #Hbi, #Hbl, #Hms, -⟩
  wp_auto
  iapply HΦ
  ipureintro
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
