/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/ReadConsistentIndexRaftTerm.lean` (M5 bootfix, 2026-12-10).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndexRaftTerm

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.ReadConsistentIndexRaftTerm.wp_proof
    (hR : schema.UnsafeReadConsistentIndexRaftTerm.spec (GF := GF) (hG := hG)) :
    schema.ReadConsistentIndexRaftTerm.spec (GF := GF) (hG := hG) := by
  intro rt E View RT ViewR
  wp_start as ⟨#Hrt, HRT⟩
  unfold metaReadTx
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply Hrt $$ [$HRT] as ⟨%Tok, HTok, -, -, #HrR, #HRUnlock⟩
  wp_apply_core (hR rt E ViewR Tok) $$ [HTok] [HΦ defer index raftTerm ok]
  · iframe Hpkg HrR HTok
  imod HΦ with ⟨%x, HV, Hcl⟩
  imodintro
  iexists x
  iframe HV
  iintro HV
  imod Hcl $$ HV with HΦ
  imodintro
  iintro HTok
  rcases x with _ | ⟨i, t⟩ <;> simp only [raftTermRet] <;> wp_auto <;>
    (wp_apply HRUnlock $$ [$HTok] as HRT; iapply HΦ $$ HRT)

end proof

end EtcdGrove
end Perennial
