/-
Lean-first (no Rocq counterpart).

The proof of `client`: each request (`randomOneShot`, `session`, `defrag`) gives the history's handle
back; the loop keeps it.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.client
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomOneShot
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.session
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.defrag
public import Perennial.Spec.math.rand.Intn
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas
public import Net.Proof.net.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)
open Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : Net.NetProtoGS] [σ : Net.NetSlotGS]

theorem client.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_randomOneShot : randomOneShot.spec (GF := GF) (hG := hG))
    (wp_session : session.spec (GF := GF) (hG := hG))
    (wp_defrag : defrag.spec (GF := GF) (hG := hG)) :
    client.spec (GF := GF) (hG := hG) := by
  intro d h ρ q
  wp_start as ⟨#Ha, Hh⟩
  ihave #Hr : (isPkgInit (PROP := IProp GF) pkg_id.math.rand) $$ []
  · iPkgInit
  wp_auto
  wp_for
  wp_apply wp_Intn (W64 7) as %i %Hi
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  wp_if_destruct
  · wp_apply wp_Intn (W64 2) as %b %Hb
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_apply wp_randomOneShot d h ρ q true _ (W8 0) (Or.inl rfl) $$ [$Ha $Hh] as Hh
    wp_apply wp_Intn (W64 8) as %j %Hj
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iapply HΦ; iexact Hh
    · try wp_auto
      wp_for_post
      iframe
  wp_if_destruct
  · wp_apply wp_randomOneShot d h ρ q false false (W8 0) (Or.inl rfl) $$ [$Ha $Hh] as Hh
    wp_apply wp_Intn (W64 8) as %j %Hj
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iapply HΦ; iexact Hh
    · try wp_auto
      wp_for_post
      iframe
  wp_if_destruct
  · wp_apply wp_randomOneShot d h ρ q false false (W8 1) (Or.inr ⟨Or.inl rfl, rfl, rfl⟩) $$ [$Ha $Hh] as Hh
    wp_apply wp_Intn (W64 8) as %j %Hj
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iapply HΦ; iexact Hh
    · try wp_auto
      wp_for_post
      iframe
  wp_if_destruct
  · wp_apply wp_randomOneShot d h ρ q false false (W8 2) (Or.inr ⟨Or.inr rfl, rfl, rfl⟩) $$ [$Ha $Hh] as Hh
    wp_apply wp_Intn (W64 8) as %j %Hj
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iapply HΦ; iexact Hh
    · try wp_auto
      wp_for_post
      iframe
  wp_if_destruct
  · wp_apply wp_session d h ρ q true $$ [$Ha $Hh] as Hh
    wp_apply wp_Intn (W64 8) as %j %Hj
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iapply HΦ; iexact Hh
    · try wp_auto
      wp_for_post
      iframe
  wp_if_destruct
  · wp_apply wp_session d h ρ q false $$ [$Ha $Hh] as Hh
    wp_apply wp_Intn (W64 8) as %j %Hj
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iapply HΦ; iexact Hh
    · try wp_auto
      wp_for_post
      iframe
  wp_apply wp_defrag d h ρ q $$ [$Ha $Hh] as Hh
  wp_apply wp_Intn (W64 8) as %j %Hj
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  wp_if_destruct
  · try wp_auto
    wp_for_post
    iapply HΦ; iexact Hh
  · try wp_auto
    wp_for_post
    iframe

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
