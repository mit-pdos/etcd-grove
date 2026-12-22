/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaAnswers.lean`: each query through `aaReq`, its closure over
`Auth_<M>_dist` at the session's lower bound; an answer is of a state of view `aaV k` (`aaSess_answered`), so the check
passes (`aaAns_*`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaAnswers
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaNames
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaPerm
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserListDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleListDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserGetDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleGetDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthAuthStatusDist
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

/-- `b && ok`, `ok` the variable at `p`. -/
private theorem wp_aaAnd (p : Loc) (b o : Bool) :
    {{ (p ↦ o : IProp GF) }}
      (If (Val #b) (App (Val (GoInstruction (GoLoad go.bool))) (Val #p)) (Val #false))
    {{ RET #(b && o); p ↦ o }} := by
  wp_start as Hp
  cases b
  · wp_auto; iapply HΦ; iexact Hp
  · wp_auto; iapply HΦ; iexact Hp

/-- `got || !s.user`, `s` the variable at `p`. -/
private theorem wp_aaOr_user (p : Loc) (b u : Bool) :
    {{ (structFieldRef client.aaState go!"user" p ↦□ u : IProp GF) }}
      (If (Val #b) (Val #true) (App (Val (GoInstruction (GoUnOp GoNot go.bool)))
        (App (Val (GoInstruction (GoLoad go.bool)))
          (App (Val (GoInstruction (StructFieldRef client.aaState.ty go!"user"))) (Val #p)))))
    {{ RET #(b || !u); True }} := by
  wp_start as #Hp
  cases b
  · wp_auto; iapply HΦ; itrivial
  · wp_auto; iapply HΦ; itrivial

/-- `got || !s.role`, `s` the variable at `p`. -/
private theorem wp_aaOr_role (p : Loc) (b u : Bool) :
    {{ (structFieldRef client.aaState go!"role" p ↦□ u : IProp GF) }}
      (If (Val #b) (Val #true) (App (Val (GoInstruction (GoUnOp GoNot go.bool)))
        (App (Val (GoInstruction (GoLoad go.bool)))
          (App (Val (GoInstruction (StructFieldRef client.aaState.ty go!"role"))) (Val #p)))))
    {{ RET #(b || !u); True }} := by
  wp_start as #Hp
  cases b
  · wp_auto; iapply HΦ; itrivial
  · wp_auto; iapply HΦ; itrivial

set_option maxHeartbeats 6400000 in
theorem aaAnswers.wp_proof
    (wp_aaReq : aaReq.spec (GF := GF) (hG := hG))
    (wp_aaNames : aaNames.spec (GF := GF) (hG := hG))
    (wp_aaPerm : aaPerm.spec (GF := GF) (hG := hG))
    (wp_UserList : Auth_UserList_dist.spec (GF := GF) (hG := hG))
    (wp_RoleList : Auth_RoleList_dist.spec (GF := GF) (hG := hG))
    (wp_UserGet : Auth_UserGet_dist.spec (GF := GF) (hG := hG))
    (wp_RoleGet : Auth_RoleGet_dist.spec (GF := GF) (hG := hG))
    (wp_AuthStatus : Auth_AuthStatus_dist.spec (GF := GF) (hG := hG)) :
    aaAnswers.spec (GF := GF) (hG := hG) := by
  intro π _ _ _ q addr step s V Γ cfg γR γp γf k Lc hAs hauth hlog hk
  wp_start as ⟨Hlt, #Hu, #Hms, Hs⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave ⟨%ap, #Hac⟩ := authClientAt_of_userCli q addr V cfg Γ $$ [Hu Hms]
  · iframe #
  ihave #Hac' := Hac
  iunfold authClientAt at Hac'
  icases Hac' with ⟨-, -, -, -, #Hauf, -, -⟩
  icases (aaSess_lb2 Γ γR γp γf k Lc) $$ Hs with ⟨Hs, #HLc⟩
  wp_auto
  ipersist q
  iStructNamed s
  ipersist user
  ipersist held
  ipersist role
  ipersist perm
  ipersist on
  ipersist step
  -- `UserList`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc) (fun _ => aaSess Γ γR γp γf k Lc) hAs) $$ [$Hlt $Hs]
    as %okl ⟨Hlt, %err, Hs, -⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_UserList q ap [addr] V Γ cfg γR ctx cd none Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
    icases Hr with (⟨%He, %a, #Hrep, #Hans⟩ | ⟨%He, -⟩)
    rotate_left
    · cases e with
      | nil => exact absurd rfl He
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt Hs
    subst He
    imod (aaSess_answered [addr] Γ γR γp γf k Lc (principalOf cfg) .userList a) $$ Hs Hans with ⟨Hs, %hA⟩
    obtain ⟨st, user, hfit, -, hans⟩ := hA
    rw [hk] at hfit
    have hn := aaAns_userList (aaStOf s) st user a hfit hans
    iunfold authReplyAt at Hrep
    icases Hrep with ⟨%sl, #Hf, #Hsl⟩
    wp_auto
    wp_apply (wp_aaNames sl a go!"root" go!"w" s.user' _) $$ [Hsl] as %b ⟨-, %hb⟩
    · iframe #
    obtain rfl : b = true := hb.2 hn
    wp_auto
    iapply HΦ
    iframe Hlt Hs
  (try wp_auto)
  -- `RoleList`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc) (fun _ => aaSess Γ γR γp γf k Lc) hAs) $$ [$Hlt $Hs]
    as %okr ⟨Hlt, %err, Hs, -⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_RoleList q ap [addr] V Γ cfg γR ctx cd none Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
    icases Hr with (⟨%He, %a, #Hrep, #Hans⟩ | ⟨%He, -⟩)
    rotate_left
    · cases e with
      | nil => exact absurd rfl He
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt Hs
    subst He
    imod (aaSess_answered [addr] Γ γR γp γf k Lc (principalOf cfg) .roleList a) $$ Hs Hans with ⟨Hs, %hA⟩
    obtain ⟨st, user, hfit, -, hans⟩ := hA
    rw [hk] at hfit
    have hn := aaAns_roleList (aaStOf s) st user a hfit hans
    iunfold authReplyAt at Hrep
    icases Hrep with ⟨%sl, #Hf, #Hsl⟩
    ihave %Hlen := ownSlice_len $$ Hsl
    cases hx : s.role'
    · have hn : a = [] := by simpa [aaStOf, hx] using hn
      subst hn
      have hl : sl.len = W64 0 := by have h1 := Hlen.1; simp only [List.length_nil] at h1; word
      wp_auto
      simp only [hl, _root_.decide_true]
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hs
    · have hn : a = [go!"rw"] := by simpa [aaStOf, hx] using hn
      wp_auto
      wp_apply (wp_aaNames sl a go!"rw" go!"" false _) $$ [Hsl] as %b ⟨-, %hb⟩
      · iframe #
      obtain rfl : b = true := hb.2 hn
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hs
  (try wp_auto)
  wp_apply (wp_aaAnd ok_ptr okr _) $$ [$ok] as ok
  (try wp_auto)
  -- `UserGet`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc) (fun _ => aaSess Γ γR γp γf k Lc) hAs) $$ [$Hlt $Hs]
    as %okg ⟨Hlt, %err, Hs, -⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_UserGet q ap [addr] V Γ cfg γR ctx cd none go!"w" Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #; ipureintro; decide
    icases Hr with (⟨%He, %a, #Hrep, #Hans⟩ | ⟨%He, -⟩)
    rotate_left
    · cases e with
      | nil => exact absurd rfl He
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt Hs
    subst He
    imod (aaSess_answered [addr] Γ γR γp γf k Lc (principalOf cfg) (.userGet go!"w") a) $$ Hs Hans with ⟨Hs, %hA⟩
    obtain ⟨st, user, hfit, -, hans⟩ := hA
    rw [hk] at hfit
    obtain ⟨hu, hn⟩ := aaAns_userGet (aaStOf s) st user a hfit hans
    have hu : s.user' = true := hu
    iunfold authReplyAt at Hrep
    icases Hrep with ⟨%sl, #Hf, #Hsl⟩
    ihave %Hlen := ownSlice_len $$ Hsl
    wp_auto
    simp only [hu]
    (try wp_auto)
    cases hx : s.held'
    · have hn : a = [] := by simpa [aaStOf, hx] using hn
      subst hn
      have hl : sl.len = W64 0 := by have h1 := Hlen.1; simp only [List.length_nil] at h1; word
      wp_auto
      simp only [hl, _root_.decide_true]
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hs
    · have hn : a = [go!"rw"] := by simpa [aaStOf, hx] using hn
      wp_auto
      wp_apply (wp_aaNames sl a go!"rw" go!"" false _) $$ [Hsl] as %b ⟨-, %hb⟩
      · iframe #
      obtain rfl : b = true := hb.2 hn
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hs
  (try wp_auto)
  wp_apply (wp_aaOr_user s_ptr okg _) $$ [user] as -
  · iframe #
  (try wp_auto)
  wp_apply (wp_aaAnd ok_ptr _ _) $$ [$ok] as ok
  (try wp_auto)
  -- `RoleGet`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc) (fun _ => aaSess Γ γR γp γf k Lc) hAs) $$ [$Hlt $Hs]
    as %okp ⟨Hlt, %err, Hs, -⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_RoleGet q ap [addr] V Γ cfg γR ctx cd none go!"rw" Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #; ipureintro; decide
    icases Hr with (⟨%He, %a, #Hrep, #Hans⟩ | ⟨%He, -⟩)
    rotate_left
    · cases e with
      | nil => exact absurd rfl He
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt Hs
    subst He
    imod (aaSess_answered [addr] Γ γR γp γf k Lc (principalOf cfg) (.roleGet go!"rw") a) $$ Hs Hans with ⟨Hs, %hA⟩
    obtain ⟨st, user, hfit, -, hans⟩ := hA
    rw [hk] at hfit
    obtain ⟨hu, hn⟩ := aaAns_roleGet (aaStOf s) st user a hfit hans
    have hu : s.role' = true := hu
    ihave #Hrep' := Hrep
    iunfold authReplyAt at Hrep'
    icases Hrep' with ⟨%sl, %pl, #Hf, #Hsl, %Hpl, -⟩
    ihave %Hlen := ownSlice_len $$ Hsl
    wp_auto
    simp only [hu]
    (try wp_auto)
    cases hx : s.perm'
    · have hn : a = [] := by simpa [aaStOf, hx] using hn
      subst hn
      have hl : sl.len = W64 0 := by have h1 := Hlen.1; rw [Hpl] at h1; simp only [List.length_nil] at h1; word
      wp_auto
      simp only [hl, _root_.decide_true]
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hs
    · have hn : a = [etcd_dist_client.aaPerm] := by simpa [aaStOf, hx] using hn
      wp_auto
      wp_apply (wp_aaPerm resp go!"rw" a) $$ [] as %b %hb
      · iframe #
      obtain rfl : b = true := hb.2 hn
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hs
  (try wp_auto)
  wp_apply (wp_aaOr_role s_ptr okp _) $$ [role] as -
  · iframe #
  (try wp_auto)
  wp_apply (wp_aaAnd ok_ptr _ _) $$ [$ok] as ok
  (try wp_auto)
  -- `AuthStatus`
  wp_apply (wp_aaReq _ (aaSess Γ γR γp γf k Lc) (fun _ => aaSess Γ γR γp γf k Lc) hAs) $$ [$Hlt $Hs]
    as %oks ⟨Hlt, %err, Hs, -⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hs, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_AuthStatus q ap [addr] V Γ cfg γR ctx cd none Lc hauth hlog (outTokOk_none _))
        $$ [$Hlt] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
    icases Hr with (⟨%He, %a, #Hrep, #Hans⟩ | ⟨%He, -⟩)
    rotate_left
    · cases e with
      | nil => exact absurd rfl He
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt Hs
    subst He
    imod (aaSess_answered [addr] Γ γR γp γf k Lc (principalOf cfg) .authStatus a) $$ Hs Hans with ⟨Hs, %hA⟩
    obtain ⟨st, user, hfit, -, hans⟩ := hA
    rw [hk] at hfit
    have hn : a.1 = s.on' := aaAns_authStatus (aaStOf s) st user a hfit hans
    iunfold authReplyAt at Hrep
    icases Hrep with ⟨#Hen, -⟩
    wp_auto
    simp only [hn, _root_.decide_true]
    (try wp_auto)
    iapply HΦ
    iframe Hlt Hs
  (try wp_auto)
  wp_apply (wp_aaAnd ok_ptr oks _) $$ [$ok] as ok
  (try wp_auto)
  iapply HΦ
  iframe Hlt Hs

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
