/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/ReadLeasePrimaryClaim.lean`: `UnsafeReadLeasePrimaryClaim`
between `RLock` and `RUnlock`, the read of the claim key `metaReadTxAny`'s `claimRangeSpec` (lease timing S5
stage B, #90, 2026-12-07; until then a trust-boundary axiom, the function names-only). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadLeasePrimaryClaim
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadLeasePrimaryClaim

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.ReadLeasePrimaryClaim.wp_proof
    (hR : schema.UnsafeReadLeasePrimaryClaim.spec (GF := GF) (hG := hG)) :
    schema.ReadLeasePrimaryClaim.spec (GF := GF) (hG := hG) := by
  intro rt RT
  wp_start as ⟨#Hrt, HRT⟩
  unfold metaReadTxAny
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply Hrt $$ [$HRT] as ⟨%Tok, HTok, -, -, #Hcl, #HRUnlock⟩
  (try wp_auto)
  wp_apply (hR rt Tok) $$ [$HTok] as %index %member %ok HTok
  · iframe #
  (try wp_auto)
  wp_apply HRUnlock $$ [$HTok] as HRT
  (try wp_auto)
  iapply HΦ; iexact HRT

end proof

end EtcdGrove
end Perennial
