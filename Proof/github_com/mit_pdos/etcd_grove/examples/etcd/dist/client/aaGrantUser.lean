/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaGrantUser.lean`: the request through
`aaReq`, its closure over `Auth_UserGrantRole_dist.specO` with the session's once-fired update. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaGrantUser
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserGrantRoleDistO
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
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem aaGrantUser.wp_proof
    (wp_aaReq : aaReq.spec (GF := GF) (hG := hG))
    (wp_UGR : Auth_UserGrantRole_dist.specO (GF := GF) (hG := hG)) :
    aaGrantUser.spec (GF := GF) (hG := hG) := by
  intro π _ _ _ root a0 V Γ cfg γR γp γf k Lc hAs hauth hlog hk
  wp_start as ⟨Hlt, #Hu, #Hms, #Honce, Hs⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave ⟨%ap, #Hac⟩ := authClientAt_of_userCli root a0 V cfg Γ $$ [Hu Hms]
  · iframe #
  ihave #Hac' := Hac
  iunfold authClientAt at Hac'
  icases Hac' with ⟨-, -, -, -, #Hauf, -, -⟩
  icases (aaSess_lb2 Γ γR γp γf k Lc) $$ Hs with ⟨Hs, #HLc⟩
  icases (aaSess_call Γ γR γp γf k Lc (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))) $$ Hs
    with ⟨Hau, Hpd⟩
  wp_auto
  ipersist root
  wp_apply (wp_aaReq _ (aaUpd Γ γR k (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfg)
        (irrUserGrantRole go!"w" go!"rw") (aaQ Γ) Lc) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs) $$ [$Hlt $Hau]
    as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_UGR root ap [a0] V Γ cfg γR ctx cd none go!"w" go!"rw" (aaQ Γ) Lc hauth hlog
        (outTokOk_none _)) $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iright
      iapply (aaUpd_at Γ γR k _ _ (by rw [hk])) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  · subst He
    have hok : ok = true := by
      cases ok
      · exact absurd rfl (Hok.2 rfl)
      · rfl
    subst hok
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    isplitr
    · ipureintro; rfl
    iapply (aaPend_done [a0] Γ γR γp γf k Lc (principalOf cfg) (irrUserGrantRole go!"w" go!"rw")
      (by rw [hk])) $$ Hpd Hr
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    ipureintro; rfl

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
