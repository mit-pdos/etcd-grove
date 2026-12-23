/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaNotAdmin.lean`: each query through `aaReq`, its closure over
`Auth_<M>_dist` at the session's lower bound; an answer refuted (`aaSess_untold`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaNotAdmin
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserListDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleListDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserGetDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleGetDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseRunLemmas
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 3200000 in
theorem aaNotAdmin.wp_proof
    (wp_aaReq : aaReq.spec (GF := GF) (hG := hG))
    (wp_UserList : Auth_UserList_dist.spec (GF := GF) (hG := hG))
    (wp_RoleList : Auth_RoleList_dist.spec (GF := GF) (hG := hG))
    (wp_UserGet : Auth_UserGet_dist.spec (GF := GF) (hG := hG))
    (wp_RoleGet : Auth_RoleGet_dist.spec (GF := GF) (hG := hG)) :
    aaNotAdmin.spec (GF := GF) (hG := hG) := by
  intro π _ _ _ cl addr who V Γ cfg γR γp γf k Lc hAs hauth hlog hun
  wp_start as ⟨Hlt, #Hu, #Hms, Hs⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave ⟨%ap, #Hac⟩ := authClientAt_of_userCli cl addr V cfg Γ $$ [Hu Hms]
  · iframe #
  ihave #Hac' := Hac
  iunfold authClientAt at Hac'
  icases Hac' with ⟨-, -, -, -, #Hauf, -, -⟩
  icases (aaSess_lb2 Γ γR γp γf k Lc) $$ Hs with ⟨Hs, #HLc⟩
  wp_auto
  ipersist cli
  -- `UserList`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc)
      (fun err => iprop(aaSess Γ γR γp γf k Lc ∗ ⌜err ≠ GoInterface.nil⌝)) hAs) $$ [$Hlt $Hs]
    as %ok ⟨Hlt, %err, ⟨Hs, %He⟩, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    iapply wp_fupd
    wp_apply (wp_UserList cl ap [addr] V Γ cfg γR ctx cd none Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
    icases Hr with (⟨-, %a, -, #Hans⟩ | %He)
    · imod (aaSess_untold [addr] Γ γR γp γf k Lc (principalOf cfg) .userList a
        (fun st user hf hu => (hun st hf user hu).1 a)) $$ Hs Hans with %Hf
      exact Hf.elim
    · imodintro
      iapply HΦ
      iframe Hlt Hs
      ipureintro; exact He.1
  obtain rfl : ok = false := by
    cases ok
    · rfl
    · exact absurd (Hok.1 rfl) He
  (try wp_auto)
  -- `RoleList`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc)
      (fun err => iprop(aaSess Γ γR γp γf k Lc ∗ ⌜err ≠ GoInterface.nil⌝)) hAs) $$ [$Hlt $Hs]
    as %ok ⟨Hlt, %err, ⟨Hs, %He⟩, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    iapply wp_fupd
    wp_apply (wp_RoleList cl ap [addr] V Γ cfg γR ctx cd none Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
    icases Hr with (⟨-, %a, -, #Hans⟩ | %He)
    · imod (aaSess_untold [addr] Γ γR γp γf k Lc (principalOf cfg) .roleList a
        (fun st user hf hu => (hun st hf user hu).2.1 a)) $$ Hs Hans with %Hf
      exact Hf.elim
    · imodintro
      iapply HΦ
      iframe Hlt Hs
      ipureintro; exact He.1
  obtain rfl : ok = false := by
    cases ok
    · rfl
    · exact absurd (Hok.1 rfl) He
  (try wp_auto)
  -- `UserGet`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc)
      (fun err => iprop(aaSess Γ γR γp γf k Lc ∗ ⌜err ≠ GoInterface.nil⌝)) hAs) $$ [$Hlt $Hs]
    as %ok ⟨Hlt, %err, ⟨Hs, %He⟩, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    iapply wp_fupd
    wp_apply (wp_UserGet cl ap [addr] V Γ cfg γR ctx cd none go!"root" Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #; ipureintro; decide
    icases Hr with (⟨-, %a, -, #Hans⟩ | %He)
    · imod (aaSess_untold [addr] Γ γR γp γf k Lc (principalOf cfg) (.userGet go!"root") a
        (fun st user hf hu => (hun st hf user hu).2.2.1 a)) $$ Hs Hans with %Hf
      exact Hf.elim
    · imodintro
      iapply HΦ
      iframe Hlt Hs
      ipureintro; exact He.1
  obtain rfl : ok = false := by
    cases ok
    · rfl
    · exact absurd (Hok.1 rfl) He
  (try wp_auto)
  -- `RoleGet`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc)
      (fun err => iprop(aaSess Γ γR γp γf k Lc ∗ ⌜err ≠ GoInterface.nil⌝)) hAs) $$ [$Hlt $Hs]
    as %ok ⟨Hlt, %err, ⟨Hs, %He⟩, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    iapply wp_fupd
    wp_apply (wp_RoleGet cl ap [addr] V Γ cfg γR ctx cd none go!"rw" Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #; ipureintro; decide
    icases Hr with (⟨-, %a, -, #Hans⟩ | %He)
    · imod (aaSess_untold [addr] Γ γR γp γf k Lc (principalOf cfg) (.roleGet go!"rw") a
        (fun st user hf hu => (hun st hf user hu).2.2.2 a)) $$ Hs Hans with %Hf
      exact Hf.elim
    · imodintro
      iapply HΦ
      iframe Hlt Hs
      ipureintro; exact He.1
  obtain rfl : ok = false := by
    cases ok
    · rfl
    · exact absurd (Hok.1 rfl) He
  (try wp_auto)
  iapply HΦ
  iframe Hlt Hs

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
