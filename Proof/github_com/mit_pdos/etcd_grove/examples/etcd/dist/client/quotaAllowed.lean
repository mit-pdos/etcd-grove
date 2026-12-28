/-
Lean-first (no Rocq counterpart).

# `quotaAllowed` of `examples/etcd/dist/client/quota.go` (#102 item 16)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaAllowed
public import Spec.errors.IsStatusErr
public import Proof.go_etcd_io.etcd.client.v3.NoSpaceCalls
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdErrorVar

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

theorem quotaAllowed.wp_proof (wp_Is : errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    quotaAllowed.spec (GF := GF) (hG := hG) := by
  intro err
  wp_start as #Herr
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  icases errNoSpace_of_init $$ Hrpc with ⟨%x, #Hx, %Hd⟩
  ihave #Htd : descIs (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x) noSpaceDesc $$ []
  · iapply descIs_etcdError_of x noSpaceDesc Hd
  wp_auto
  icases Herr with (%Hnil | ⟨⟨%Hne, #Hst⟩, #Hns⟩)
  · subst Hnil
    ihave #Hst : statusErrOk (GF := GF) GoInterface.nil $$ []
    · iunfold statusErrOk; iintro !> %e %h; cases h
    ihave #Hnd := descIs_nil (GF := GF)
    wp_apply (wp_Is GoInterface.nil _ (some (go!"", noSpaceDesc)) (Or.inl ⟨x, rfl⟩)) $$ [] as %b ⟨%Hb, -⟩
    · iframe #
      iapply isDescs_some $$ Hnd Htd
    cases b with
    | true =>
      exfalso
      rcases (Hb rfl).1 _ _ rfl with h | h
      · simp [interface.mkOk] at h
      · exact absurd h (by decide)
    | false =>
      wp_auto
      iapply HΦ
      itrivial
  · iunfold client.notNoSpaceErr at Hns
    icases Hns with ⟨%d, #Hds, %Hdn⟩
    wp_apply (wp_Is err _ (some (d, noSpaceDesc)) (Or.inl ⟨x, rfl⟩)) $$ [] as %b ⟨%Hb, -⟩
    · iframe #
      iapply isDescs_some $$ Hds Htd
    cases b with
    | true =>
      rcases (Hb rfl).1 _ _ rfl with h | h
      · subst h
        ihave %h := descIs_etcdError_eq x d $$ Hds
        exact absurd (h.trans Hd) Hdn
      · exact absurd h Hdn
    | false =>
      wp_auto
      iapply HΦ
      itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
