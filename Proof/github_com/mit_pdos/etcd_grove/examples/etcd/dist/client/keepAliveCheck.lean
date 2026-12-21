/-
Proof of `keepAliveCheck.spec` (#101 item 2, 2026-12-21). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.keepAliveCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseKeepAliveOnceDist
public import Spec.go_etcd_io.etcd.client.v3.lessor__KeepAlive
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSession

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem keepAliveCheck.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_KAO_dist : Lease_KeepAliveOnce_dist.spec (GF := GF) (hG := hG))
    (wp_KeepAlive : lessor.KeepAlive.spec (GF := GF) (hG := hG)) :
    keepAliveCheck.spec (GF := GF) (hG := hG) := by
  intro π cl ep V Γ mid g id hAs hauth hlm
  wp_start as ⟨Hlt, #Hmc, #Hgid⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  icases leaseClientV_of_memberCli cl ep V Γ mid $$ Hmc with ⟨%lp, #Hlc⟩
  ihave #Hlc' := Hlc
  iunfold leaseClientAt at Hlc'
  icases Hlc' with ⟨-, -, #Hlf, -⟩
  ihave #HlcL := leaseClientAtL_of_one cl lp ep V Γ mid $$ Hlc
  ihave #Heof := client.eofOk_of_init hAs $$ Pio
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, #Hic, -⟩
  (try wp_auto)
  wp_apply (wp_KAO_dist cl lp [ep] V Γ (· = mid) ctx cd id hlm hauth) $$ [$Hlt]
    as %resp %err ⟨Hlt, Hres⟩
  · iframe #
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  ihave #Hok : iprop(□ (⌜err = GoInterface.nil⌝ -∗ ∃ r : w64 × w64, keepAliveRespAt resp r ∗ ⌜r.1 = id⌝)) $$ [Hres]
  · icases Hres with (⟨%hne, %r, #Hr, %hid, -, %herr⟩ | %herr)
    · iintro !> %he
      iexists r
      iframe Hr
      ipureintro; exact hid
    · iintro !> %he
      exact absurd he herr.1
  by_cases he : err = GoInterface.nil
  case' pos =>
    ihave ⟨%r, #Hr, %hid⟩ := Hok $$ %he
    iunfold keepAliveRespAt at Hr
    icases Hr with ⟨#HrID, -⟩
    subst he
    (try wp_auto)
    rw [show decide (r.fst = id) = true from decide_eq_true hid]
    (try wp_auto)
  case' neg =>
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl he
      | ok e => exact ⟨e, rfl⟩
    (try wp_auto)
  all_goals
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %ctx2 %cd2 %cancel2 ⟨#Hcancel2, -, -, #Hic2, #Hout2⟩
    (try wp_auto)
    ihave ⟨#Hla, #Hks⟩ := lessorKA_of_leaseClientAtL cl lp ep V Γ (· = mid) hauth hlm $$ HlcL
    ihave #HcAW := client.ctxErrClientAllW_of wp_ErrAny hAs $$ Pctx
    ihave #HcA : client.ctxErrClientAll (GF := GF) $$ []
    · iunfold client.ctxErrClientAll
      iunfold client.ctxErrClientAllW at HcAW
      iexact HcAW
    ihave #Htg := EtcdGrove.ctxErrTargets_of $$ Pctx
    wp_apply (wp_KeepAlive lp ep ctx2 cd2 id) $$ [] as %ch %err2 Hka
    · iframe #
    (try wp_auto)
    icases Hka with (%he2 | ⟨%he2, %γ, #Hch⟩)
    · obtain ⟨e2, rfl⟩ : ∃ e, err2 = GoInterface.ok e := by
        cases err2 with
        | nil => exact absurd rfl he2
        | ok e => exact ⟨e, rfl⟩
      (try wp_auto)
      wp_apply Hcancel2
      (try wp_auto)
      iapply HΦ
      iframe Hlt
    subst he2
    (try wp_auto)
    ihave #Hch' := Hch
    iunfold isChanAnyP at Hch'
    icases Hch' with ⟨#Hkach, -⟩
    ihave IH : iprop(∃ (nv : w64) (rv : Loc), n_ptr ↦ nv ∗ r_ptr ↦ rv) $$ [n r]
    · iexists _, _
      iframe
    wp_for IH
    icases IH with ⟨Hn, Hr⟩
    (try rw [if_pos (decide_eq_true rfl)])
    (try wp_auto)
    wp_bind (App (Val (chan.receive _)) _)
    iapply chan.wp_receive (V := Loc) ch γ $$ Hkach
    iintro ⟨Hlc1, Hlc2, -, -⟩
    iapply concurrency.chanAnyP_recv_au γ ch (kaRespFor id) _ $$ [$Hlc1 $Hlc2] Hch
    inext
    iintro %v %ok Hv
    cases ok
    · (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply Hcancel2
      (try wp_auto)
      iapply HΦ
      iframe Hlt
    · simp only [↓reduceIte]
      icases Hv with #Hv
      iunfold kaRespFor at Hv
      icases Hv with ⟨%rr, #Hrr, %hrr⟩
      iunfold keepAliveRespAt at Hrr
      icases Hrr with ⟨#HrrID, -⟩
      (try wp_auto)
      rw [show decide (rr.fst = id) = true from decide_eq_true hrr.1]
      (try wp_auto)
      by_cases h2 : nv + W64 1 = W64 2
      · rw [decide_eq_true h2]
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        wp_apply Hcancel2
        (try wp_auto)
        iapply HΦ
        iframe Hlt
      · rw [decide_eq_false h2]
        (try wp_auto)
        wp_for_post
        iframe
        iexists _, _
        iframe

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
