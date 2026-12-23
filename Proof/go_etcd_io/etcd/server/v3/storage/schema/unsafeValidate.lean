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

theorem schema.unsafeValidate.wp_proof
    (hDetect : schema.UnsafeDetectSchemaVersion.spec (GF := GF) (hG := hG))
    (hLBV : schema.localBinaryVersion.spec (GF := GF) (hG := hG))
    (hNewPlan : schema.newPlan.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    schema.unsafeValidate.spec (GF := GF) (hG := hG) := by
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
    iapply HΦ; iexact HT
  | nil =>
    (try wp_auto)
    wp_apply hLBV as %bv -
    wp_apply hNewPlan $$ [] as %p %e2 -
    · iframe #
    (try wp_auto)
    iapply HΦ; iexact HT

end proof

end EtcdGrove
end Perennial
