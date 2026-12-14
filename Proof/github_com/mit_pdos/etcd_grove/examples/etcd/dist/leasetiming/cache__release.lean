/-
Lean-first (no Rocq counterpart).

The proof of `cache.release.spec` (`Spec/.../leasetiming/cache__release.lean`): the key's entry (`entryOf`,
`entryOf_res`); not owned, the zero output; owned, its ownership dropped (`owned := false`, the entry's resource then
`True`), R2's element released (`ltOwn_release`: `L ↪[γn.o]□ none`), from which `revoke.law`'s boxed update
(`ltNode_revokeAu`), and the revocation with the entry's revoke right `revokeTok Γ L 0`. The output is not constrained.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__release
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__entryOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ctx
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.OwnOps

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Net client etcd_dist etcd_dist.view go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem cache.release.wp_proof
    (wp_entryOf : cache.entryOf.spec (GF := GF) (hG := hG))
    (wp_ctx : ctx.spec (GF := GF) (hG := hG))
    (wp_Revoke : revoke.law (GF := GF) (hG := hG)) :
    cache.release.spec (GF := GF) (hG := hG) := by
  intro π γ c Γ x hvok
  obtain ⟨hauth, hlm, hinj, hAs, -⟩ := hvok
  wp_start as ⟨Hlt, Hc⟩
  iunfold cacheRes at Hc
  icases Hc with ⟨%γn, %cli, %mref, %ents, %lp, %eps, %V, #Hinv, #Hcli, #Hents, Hm, Hall, #Hlc, #Hcl⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hlc' := Hlc
  iunfold leaseClientAtL at Hlc'
  icases Hlc' with ⟨-, -, #Hlf, -⟩
  wp_auto
  wp_apply (wp_entryOf c mref ents x.Key') $$ [Hm] as %e He
  · iframe Hm
    iframe #
  ihave ⟨%ents', Hm, He, Hback⟩ := entryOf_res γn Γ mref ents x.Key' e $$ [He Hall]
  · iframe He Hall
  iunfold entryRes at He
  icases He with ⟨%v, He, Hown⟩
  wp_auto
  cases hv : v.owned'
  · ------------------------------------------------------------------------------------------------
    -- not owned: the zero output
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl; rotate_left
    · ipureintro; rfl
    iunfold cacheRes
    iexists γn, cli, mref, ents', lp, eps, V
    iframe Hm
    iframe #
    iapply Hback
    iunfold entryRes
    iexists v
    iframe He
    rw [hv]
    iexact Hown
  · ------------------------------------------------------------------------------------------------
    -- owned: ownership dropped, then the revocation
    ihave Hown : ownedRes γn Γ x.Key' v.lease' v.val' v.deadline' $$ [Hown]
    · iExactEq Hown
      simp
    iunfold ownedRes at Hown
    icases Hown with ⟨Htok, Hel, -⟩
    wp_auto
    iapply fupd_wp
    imod ltOwn_release γ γn Γ v.lease' (x.Key', v.val') ⊤ (by simp) $$ Hinv Hel with #Hrel
    imodintro
    ihave #Hau := ltNode_revokeAu γ γn Γ v.lease' $$ Hinv Hrel
    wp_apply (wp_ctx hAs) as %rctx %rcd %rcancel ⟨#Hrcancel, #Hrctx, #Hrce, -⟩
    (try wp_auto)
    rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Revoke_unfold.method_unfold]
    wp_pures
    wp_auto
    wp_apply (wp_Revoke cli lp eps V Γ (fun _ => True) rctx rcd v.lease' 0 (fun _ => iprop(True)) hlm hauth hinj)
      $$ [Hlt Htok] as %resp %err ⟨Hlt, Hres⟩
    · iframe Hlt Htok
      iframe #
    (try wp_auto)
    wp_apply Hrcancel
    (try wp_auto)
    ihave Hall' := Hback $$ [He]
    · iunfold entryRes
      iexists _
      iframe He
      simp
      itrivial
    icases Hres with (⟨%Herr, -⟩ | ⟨%Herr, -⟩)
    · subst Herr
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl; rotate_left
      · ipureintro; rfl
      iunfold cacheRes
      iexists γn, cli, mref, ents', lp, eps, V
      iframe Hm Hall'
      iframe #
    · cases err with
      | nil => exact absurd rfl Herr
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl; rotate_left
      · ipureintro; rfl
      iunfold cacheRes
      iexists γn, cli, mref, ents', lp, eps, V
      iframe Hm Hall'
      iframe #

end proof

end leasetiming
end EtcdGrove
end Perennial
