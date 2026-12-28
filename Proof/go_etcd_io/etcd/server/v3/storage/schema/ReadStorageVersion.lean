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

/-- RUnlock returns the read token and preserves the reader's result. -/
theorem schema.ReadStorageVersion.wp_proofPost (P : Loc → IProp GF)
    (hRead : ∀ (r : GoInterfaceOk) (Tok : IProp GF),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ □ svRangeSpec r Tok ∗ Tok }}
        (App (Val (@! UnsafeReadStorageVersion)) (Val #(GoInterface.ok r)))
      {{ (v : Loc), RET #v; Tok ∗ P v }}) :
    ∀ (rt : GoInterfaceOk) (RT : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        metaReadTxAny rt RT ∗ RT }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.ReadStorageVersion)) (Val #(GoInterface.ok rt)))
    {{ (v : Loc), RET #v; RT ∗ P v }} := by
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

theorem schema.ReadStorageVersion.wp_proof
    (hRead : schema.UnsafeReadStorageVersion.spec (GF := GF) (hG := hG)) :
    schema.ReadStorageVersion.spec (GF := GF) (hG := hG) := by
  refine schema.ReadStorageVersion.wp_proofPost
    (fun v => iprop(⌜v = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x)) ?_
  intro r Tok
  iintro %Φ ⟨#Hpkg, #Hsv, HT⟩ HΦ
  ihave #Hsv' := schema.svRangeSpecIn_of r Tok $$ Hsv
  wp_apply hRead r (fun _ => True) Tok $$ [HT] as %v ⟨HT, Hv⟩
  · iframe #; iframe HT
  iapply HΦ; iframe HT
  icases Hv with (%h | ⟨%x, Hx, -⟩)
  · ileft; ipureintro; exact h
  · iright; iexists x; iexact Hx

end proof

end EtcdGrove
end Perennial
