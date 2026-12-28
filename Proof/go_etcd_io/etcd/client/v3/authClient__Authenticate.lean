/-
Proof of `Spec/go_etcd_io/etcd/client/v3/authClient__Authenticate.lean` (the auth plan's C1). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.authClient__Authenticate
public import Spec.go_etcd_io.etcd.client.v3.retryAuthClient__Authenticate
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Proof.go_etcd_io.etcd.client.v3.AuthIface
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthIfaceU
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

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

theorem authClient.Authenticate.wp_proof
    (wp_retry : retryAuthClient.Authenticate.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    authClient.Authenticate.spec (GF := GF) (hG := hG) := by
  intro api addr ci cd name pw Spec Q Ψe
  wp_start as ⟨Hlt, #Hapi, #Hctx, #Hce, #Hrpc, #Hpre, %Hsz⟩
  iunfold authObjAt at Hapi
  icases Hapi with ⟨%rac, %conn, %sl, #Hremote, #Hrac, #Hconn, #Hcopts, #Hsl⟩
  wp_auto
  imod pbAuthenticateRequestU_send_intro (GF := GF) «$a1_ptr» _ name pw $$ [«$a1»] with Hsend
  · iframe «$a1»
    ipureintro; exact ⟨rfl, rfl, rfl, strsSizeOk.lt_2 Hsz⟩
  iunfold callOptsAt at Hsl
  icases Hsl with ⟨%vs, #Hvs, -, #Hvok, -⟩
  wp_apply wp_retry rac conn addr Spec Q Ψe ci cd «$a1_ptr» ⟨name, pw⟩ sl vs $$ [Hlt Hsend]
    as %resp %err ⟨Hlt, -, Hres⟩
  · iframe #
    iframe
    try (ipureintro; exact strsSizeOk.lt_2 Hsz)
  iunfold authnCallOutE at Hres
  icases Hres with (⟨%Herr, Hq⟩ | ⟨%Herr, #Hse, #Hcl, Ho⟩)
  · subst Herr
    ihave #Hse0 := go_etcd_io.etcd.cache.v3.statusErrOk_nil (GF := GF)
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse0
    wp_apply wp_ContextError ci cd GoInterface.nil mC $$ [$Hse0 $HmC] as %err' ⟨%Herr', -, -⟩
    · iframe #; ipureintro; exact fun h => (h rfl).elim
    obtain ⟨H1, -⟩ := Herr'
    rw [H1 rfl]
    iapply HΦ
    iframe Hlt
    unfold authnApiOut
    ileft
    iframe
    ipureintro; rfl
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    iunfold directOut at Ho
    icases Ho with ⟨%mC, #HmC, Ho⟩
    wp_apply wp_ContextError ci cd err mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, #Hk, -, #Hlaw⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    ihave #Hcl' := Hclw $$ Hcl
    obtain ⟨Hne', Hce1⟩ := Herr'.2 Hne
    iapply HΦ
    iframe Hlt
    unfold authnApiOut
    iright
    iframe Hse' Hcl'
    isplitr
    · ipureintro
      exact ⟨Hne', Hce1, Hnull⟩
    -- a context's error is none of `directDescs`
    ihave #Hcx : iprop(□ (go_etcd_io.etcd.cache.v3.ctxErrIs err' -∗ ∃ d : GoString,
        go_etcd_io.etcd.cache.v3.descIs err' d ∗ ⌜d ∉ directDescs⌝)) $$ []
    · iintro !> #Hc
      iunfold go_etcd_io.etcd.cache.v3.ctxErrIs at Hc
      icases Hc with ⟨%e, %m, %H, #Hm⟩
      obtain ⟨he, hm, hs⟩ := H
      subst he
      iexists m
      isplitl []
      · iapply (ctxErr_descIs e m Hce1 hs) $$ Hm
      ipureintro
      rcases hm with rfl | rfl <;> decide
    icases Hlaw with (%Hn | #Hlaw | #Hc)
    · exact absurd Hn Hne
    · icases Hk with ((%Hn | #Hd') | #Hc)
      · exact absurd Hn Hne
      · iexists mC
        iframe Hd' Ho
        iright; iexact Hlaw
      · ihave ⟨%d, #Hd', %hd⟩ := Hcx $$ Hc
        iexists d
        iframe Hd'
        isplitr
        · ileft; ipureintro; intro h; exact hd (h ▸ by simp [directDescs])
        iintro %h
        exact absurd h hd
    · ihave ⟨%d, #Hd', %hd⟩ := Hcx $$ Hc
      iexists d
      iframe Hd'
      isplitr
      · ileft; ipureintro; intro h; exact hd (h ▸ by simp [directDescs])
      iintro %h
      exact absurd h hd

end proof

end EtcdGrove
end Perennial
