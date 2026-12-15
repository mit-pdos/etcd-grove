/-
`(*clientv3.lessor).TimeToLive(ctx, id, opts...)` (`client/v3/lease.go`; the closed lease example, `notes/lease-ex-plan.md`). Lean-first (no
Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__TimeToLive
public import Spec.go_etcd_io.etcd.client.v3.toLeaseTimeToLiveRequest
public import Spec.go_etcd_io.etcd.client.v3.retryLeaseClient__LeaseTimeToLive
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__GetHeader
public import Spec.go_etcd_io.etcd.client.v3.ContextError

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 0 in
theorem lessor.TimeToLive.wp_proofWith
    (post : LeaseTTLRespM → GoSlice → IProp GF → IProp GF)
    (hpost : ∀ m ks q, (∃ ss : List GoSlice, ks ↦*□ ss ∗ [∗list] s;k ∈ ss;m.keys, s ↦*□ k) ∗ q ⊢ post m ks q)
    (wp_toReq : toLeaseTimeToLiveRequest.spec (GF := GF) (hG := hG))
    (wp_retry : retryLeaseClient.LeaseTimeToLive.spec (GF := GF) (hG := hG))
    (wp_GetHeader : LeaseTimeToLiveResponse.GetHeader.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    lessor.TimeToLive.specWith (GF := GF) (hG := hG) post := by
  intro l conn addr Spec Q ctx om cd id osl gs
  wp_start as ⟨Hlt, #Hrem, #Hrpc, #Hom, #Hpre, #Hopts, #Hctx, #Hce⟩
  iunfold lessorRemoteAtC at Hrem
  icases Hrem with ⟨%rlc, %sl, #Hremote, #Hrlc, #Hconn, #Hcopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  wp_auto
  wp_apply wp_toReq id osl gs $$ [] as %r Hr
  · iframe #
  wp_apply wp_retry rlc conn addr Spec Q ctx om cd _ _ sl vs $$ [Hlt Hr] as %resp %err ⟨Hlt, -, Hres⟩
  · iframe #
    iframe
    simp only
    iframe #
    isplitl []
    · ipureintro; exact Hcap
    ipureintro; trivial
  iunfold leaseTTLCallOut at Hres
  icases Hres with (⟨%Herr, %m, #Hm, HQ⟩ | ⟨%Herr, #Hse⟩)
  · subst Herr
    wp_auto
    iunfold leaseTTLRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %ks, %ss, #Hh, #Hhdr, #Hid, #Httl, #Hgttl, #Hks, #Hss, #Hkeys⟩
    ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
    · iPkgInit
    iapply wp_fupd
    wp_apply wp_GetHeader resp h DFrac.discard $$ [] as -
    · iframe #
      ipureintro; exact Hnn
    try wp_auto
    iStructNamed «$r0»
    ipersist ResponseHeader
    ipersist ID
    ipersist TTL
    ipersist GrantedTTL
    ipersist Keys
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists m, h, ks
    iframe #
    iapply hpost
    iframe HQ
    iexists ss
    iframe #
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
      wp_apply wp_ContextError ctx cd (GoInterface.ok ei) mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', -, -⟩
      · iframe #; ipureintro; exact fun _ => Hce'
      iapply HΦ
      iframe Hlt
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, rfl⟩

theorem lessor.TimeToLive.wp_proof
    (wp_toReq : toLeaseTimeToLiveRequest.spec (GF := GF) (hG := hG))
    (wp_retry : retryLeaseClient.LeaseTimeToLive.spec (GF := GF) (hG := hG))
    (wp_GetHeader : LeaseTimeToLiveResponse.GetHeader.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    lessor.TimeToLive.spec (GF := GF) (hG := hG) := by
  apply lessor.TimeToLive.wp_proofWith _ _ wp_toReq wp_retry wp_GetHeader wp_ContextError
  intro m ks q
  iintro ⟨-, H⟩
  iexact H

theorem lessor.TimeToLive.wp_keys
    (wp_toReq : toLeaseTimeToLiveRequest.spec (GF := GF) (hG := hG))
    (wp_retry : retryLeaseClient.LeaseTimeToLive.spec (GF := GF) (hG := hG))
    (wp_GetHeader : LeaseTimeToLiveResponse.GetHeader.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    lessor.TimeToLive.specKeys (GF := GF) (hG := hG) := by
  apply lessor.TimeToLive.wp_proofWith _ _ wp_toReq wp_retry wp_GetHeader wp_ContextError
  intro m ks q
  iintro H
  iexact H

end proof

end EtcdGrove
end Perennial
