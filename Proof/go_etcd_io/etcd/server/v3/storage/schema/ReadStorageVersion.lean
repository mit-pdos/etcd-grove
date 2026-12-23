module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadStorageVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadStorageVersion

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

theorem schema.ReadStorageVersion.wp_proof
    (hRead : schema.UnsafeReadStorageVersion.spec (GF := GF) (hG := hG)) :
    schema.ReadStorageVersion.spec (GF := GF) (hG := hG) := by
  intro rt RT
  wp_start as ⟨#Hrt, HRT⟩
  unfold metaReadTxAny
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply Hrt $$ [$HRT] as ⟨%Tok, HTok, -, #Hsv, -, #HRUnlock⟩
  wp_apply (hRead rt Tok) $$ [$HTok $Hsv] as %v ⟨HTok, Hv⟩
  wp_apply HRUnlock $$ [$HTok] as HRT
  iapply HΦ
  iframe HRT Hv

end proof

end EtcdGrove
end Perennial
