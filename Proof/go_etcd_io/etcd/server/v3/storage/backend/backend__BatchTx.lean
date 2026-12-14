/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__BatchTx.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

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

theorem backend.backend.BatchTx.wp_proofG : backend.backend.BatchTx.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b
  wp_start as #Hb
  iunfold isBackendG at Hb
  icases Hb with ⟨%Pkh, %Sv, %HkC, #Hb⟩
  iunfold isBackendSG at Hb
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  wp_auto
  iapply HΦ
  iexact Ht

theorem backend.backend.BatchTx.wp_proof : backend.backend.BatchTx.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b
  iintro %Φ ⟨#Hpkg, #Hb⟩ HΦ
  iapply (backend.backend.BatchTx.wp_proofG (fun _ => iprop(True)) γ P W Pk Pr b) $$ [] HΦ
  iframe Hpkg
  iapply isBackendG_of_true $$ Hb

end proof

end EtcdGrove
end Perennial
