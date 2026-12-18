/-
Lean-first (no Rocq counterpart).

The proof of `rollback`: `tx.Rollback()` (bbolt's `Tx.Rollback.spec`: nil, the transaction done, a
read-only one's `levelTok γ.lvl` back), so the panic arm is dead.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback
public import Spec.go_etcd_io.bbolt.Tx__Rollback
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem rollback.wp_proof
    (hRollback : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Rollback.spec (GF := GF) (hG := hG)) :
    rollback.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ T
  wp_start as Htx
  wp_auto
  have hR := hRollback tx γ T false false
  simp only [Bool.false_eq_true, ↓reduceIte] at hR
  wp_apply hR $$ [$Htx] as %err ⟨%He, Hpost⟩
  subst He
  try wp_auto
  iapply HΦ
  iexact Hpost

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
