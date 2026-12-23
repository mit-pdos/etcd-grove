/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/UnsafeReadStorageVersion.lean` (b1-schema, 2026-12-04). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadStorageVersion
public import Spec.github_com.Masterminds.semver.v3.NewVersion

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

theorem schema.UnsafeReadStorageVersion.wp_proof
    (hNV : semver.NewVersion.spec (GF := GF) (hG := hG)) :
    schema.UnsafeReadStorageVersion.spec (GF := GF) (hG := hG) := by
  intro r SV Tok
  wp_start as ⟨#Hsv, HT⟩
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨⟨%mb, #Hmb, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%svk, #Hsvk, #Hsvkb⟩, -⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  unfold schema.svRangeSpecIn
  wp_auto
  wp_bind (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #mb)) (Val #svk))
    (Val #(slice.nil))) (Val #(W64 1)))
  iapply Hsv $$ %mb %svk %_ Hmb Hsvkb HT
  iintro %ks %vs ⟨#Hvs, HT⟩
  (try wp_auto)
  unfold schema.svValsIn
  icases Hvs with ⟨%ss, #Hss, (%h | ⟨%s, %rest, %h, #Hacc⟩)⟩
  · subst h
    ihave %Hlen := ownSlice_len _ _ _ $$ Hss
    have hl : vs.len = W64 0 := by simp only [List.length_nil] at Hlen; word
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ; iframe HT; ileft; ipureintro; rfl
    · exact absurd hl Hif
  · subst h
    ihave %Hlen := ownSlice_len _ _ _ $$ Hss
    wp_if_destruct
    · simp only [List.length_cons] at Hlen; word
    (try wp_auto)
    have h0 : (0 : Int) ≤ sint.Z (W64 0) := by decide
    have hlt : sint.Z (W64 0) < sint.Z vs.len := by simp only [List.length_cons] at Hlen; word
    (try simp only [h0, hlt, and_self, ↓reduceIte, decide_true])
    wp_apply wp_load_slice_index vs (sint.Z (W64 0)) (s :: rest) DFrac.discard s h0 $$ [Hss] as _
    · iframe Hss; ipureintro; rfl
    icases Hacc $$ HT with ⟨%dq, %bs, %hbs, Hs, Hback⟩
    wp_apply wp_bytes_to_string s bs dq $$ [$Hs] as Hs
    ihave HT : Tok $$ [Hback Hs]
    · iapply Hback $$ Hs
    wp_apply hNV as %v %err Hr
    icases Hr with (⟨%Hok, %x, #Hx, %hx⟩ | %Hbad)
    · obtain ⟨-, -, rfl⟩ := Hok
      (try wp_auto)
      iapply HΦ; iframe HT; iright; iexists x; iframe Hx; ipureintro; exact ⟨bs, hbs, hx⟩
    · obtain ⟨-, Herr⟩ := Hbad
      cases err with
      | nil => exact absurd rfl Herr
      | ok e =>
        (try wp_auto)
        iapply HΦ; iframe HT; ileft; ipureintro; rfl

/-- Retain the parse result for callers that need the version on the wire. -/
theorem schema.UnsafeReadStorageVersion.wp_proofPost
    (hNV : semver.NewVersion.spec (GF := GF) (hG := hG)) (P : Loc → IProp GF)
    (hnil : ⊢ P null)
    (hok : ∀ (v : Loc) (x : github_com.Masterminds.semver.v3.Version) (s : GoString),
      semver.parse s = some x → v ↦□ x ⊢ P v) :
    ∀ (r : GoInterfaceOk) (Tok : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ □ svRangeSpec r Tok ∗ Tok }}
      (App (Val (@! UnsafeReadStorageVersion)) (Val #(GoInterface.ok r)))
    {{ (v : Loc), RET #v; Tok ∗ P v }} := by
  intro r Tok
  iintro %Φ ⟨#Hpkg, #Hsv, HT⟩ HΦ
  ihave #Hsv' := schema.svRangeSpecIn_of r Tok $$ Hsv
  wp_apply schema.UnsafeReadStorageVersion.wp_proof hNV r (fun _ => True) Tok $$ [HT] as %v ⟨HT, Hv⟩
  · iframe #; iframe HT
  iapply HΦ; iframe HT
  icases Hv with (%h | ⟨%x, Hx, %hs⟩)
  · subst h; iapply hnil
  · have ⟨s, h⟩ := hs
    iapply hok _ _ _ h $$ Hx

end proof

end EtcdGrove
end Perennial
