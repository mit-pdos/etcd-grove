/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/deleteKeyAction__unsafeDo.lean` (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.deleteKeyAction__unsafeDo
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.restoreFieldValueAction

public import Proof.ReceiptTactics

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

theorem schema.deleteKeyAction.unsafeDo.wp_proof
    (hRes : schema.restoreFieldValueAction.spec (GF := GF) (hG := hG)) :
    schema.deleteKeyAction.unsafeDo.spec (GF := GF) (hG := hG) := by
  intro a tx P M Q
  wp_start as ⟨HP, #Hr, #Hw⟩
  wp_take_receipt as Hrc
  (try wp_auto)
  wp_apply (hRes tx a.Bucket' a.FieldName' P M) $$ [$HP] as %r ⟨%ss, #Hrs, HM⟩
  · iexact Hr
  (try wp_auto)
  ihave #Hw' := Hw $$ %ss
  iunfold schema.deleteDoes at Hw'
  wp_apply Hw' $$ [$HM $Hrc] as HQ
  (try wp_auto)
  iapply HΦ
  iexists ss
  iframe HQ Hrs

end proof

end EtcdGrove
end Perennial
