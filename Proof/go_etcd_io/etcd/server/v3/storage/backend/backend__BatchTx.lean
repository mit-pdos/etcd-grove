/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__BatchTx.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.backend.BatchTx.wp_proofM (md : BMode hlc GF) : backend.backend.BatchTx.specM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b
  wp_start as #Hb
  unfold isBackend isBackendX
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  wp_auto
  iapply HΦ
  iexact Ht

/-- The plain instance (G1). -/
theorem backend.backend.BatchTx.wp_proof : backend.backend.BatchTx.spec (GF := GF) (hG := hG) := by
  have h := backend.backend.BatchTx.wp_proofM (GF := GF) (hG := hG) .plain
  simpa only [backend.backend.BatchTx.specM, backend.backend.BatchTx.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial
