/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/unsafeValidate.lean` (b1-schema, 2026-12-04). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.unsafeValidate
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeDetectSchemaVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.localBinaryVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.newPlan
public import Spec.go_uber_org.zap.Logger__Warn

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

/-- `schema.unsafeValidate.wp_proof` for any predicate of the error (p2-su-err). -/
theorem schema.unsafeValidate.wp_proofErr (Er : GoInterface → IProp GF)
    (hDetect : schema.UnsafeDetectSchemaVersion.spec (GF := GF) (hG := hG))
    (hLBV : schema.localBinaryVersion.spec (GF := GF) (hG := hG))
    (hNewPlan : schema.newPlan.specErr Er (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    schema.unsafeValidate.specErr Er (GF := GF) (hG := hG) := by
  intro lg r E View Tok
  wp_start as ⟨#Hlg, #Hsv, #Hrd, #Ho, HT⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  ihave #Hsv' : □ schema.svRangeSpecIn r (fun _ => True) Tok $$ []
  · iintro !>
    iapply schema.svRangeSpecIn_of $$ Hsv
  wp_apply (hDetect lg r E View (fun _ => True) Tok) $$ [$HT] as %cur %err ⟨HT, -⟩
  · iframe #
  (try wp_auto)
  cases err with
  | ok e =>
    (try wp_auto)
    wp_apply hWarn $$ []
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe HT; iapply errOrNil_nil
  | nil =>
    (try wp_auto)
    wp_apply hLBV as %bv -
    wp_apply hNewPlan $$ [] as %p %e2 ⟨-, He2, -⟩
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe HT He2

theorem schema.unsafeValidate.wp_proof
    (hDetect : schema.UnsafeDetectSchemaVersion.spec (GF := GF) (hG := hG))
    (hLBV : schema.localBinaryVersion.spec (GF := GF) (hG := hG))
    (hNewPlan : schema.newPlan.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    schema.unsafeValidate.spec (GF := GF) (hG := hG) := by
  intro lg r E View Tok
  iintro %Φ Hpre HΦ
  wp_apply (schema.unsafeValidate.wp_proofErr errNe hDetect hLBV (schema.newPlan.specErr_errNe hNewPlan) hWarn lg r E View Tok)
    $$ Hpre as %err ⟨H, -⟩
  iapply HΦ
  iexact H

end proof

end EtcdGrove
end Perennial
