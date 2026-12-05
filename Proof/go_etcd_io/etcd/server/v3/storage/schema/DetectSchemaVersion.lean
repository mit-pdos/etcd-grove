/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/DetectSchemaVersion.lean` (#85, 2026-12-04). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.DetectSchemaVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeDetectSchemaVersion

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

theorem schema.DetectSchemaVersion.wp_proof
    (hUD : schema.UnsafeDetectSchemaVersion.spec (GF := GF) (hG := hG)) :
    schema.DetectSchemaVersion.spec (GF := GF) (hG := hG) := by
  intro lg rt E View RT
  wp_start as ⟨#Hrt, #Ho, HRT⟩
  unfold metaReadTx
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply Hrt $$ [$HRT] as ⟨%Tok, HTok, #Hrd, #Hsv, #HRUnlock⟩
  (try wp_auto)
  wp_apply hUD $$ [$HTok] as %v %err HTok
  · iframe #
  (try wp_auto)
  wp_apply HRUnlock $$ [$HTok] as HRT
  (try wp_auto)
  iapply HΦ; iexact HRT

end proof

end EtcdGrove
end Perennial
