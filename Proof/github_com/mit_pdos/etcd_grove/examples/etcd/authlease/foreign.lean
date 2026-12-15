/-
Proof of `authlease.foreign`. A successful revocation requires a live lease. A successful TTL lookup
must check permission for each returned key, including the protected key if it appears.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.authlease.foreign
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.authlease.reqCtx
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.authlease.refused
public import Spec.go_etcd_io.etcd.client.v3.lessor__Revoke
public import Spec.go_etcd_io.etcd.client.v3.lessor__TimeToLive
public import Spec.go_etcd_io.etcd.client.v3.lessor__Leases
public import Spec.go_etcd_io.etcd.client.v3.WithAttachedKeys
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.authlease.LeaseAttempts
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.authlease.barrier
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_authlease

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver client etcd_auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.authlease.Assumptions]

set_option maxHeartbeats 1600000 in
theorem foreign.wp_proof
    (wp_reqCtx : reqCtx.spec (GF := GF) (hG := hG))
    (wp_refused : refused.spec (GF := GF) (hG := hG))
    (wp_Revoke : lessor.Revoke.spec (GF := GF) (hG := hG))
    (wp_TimeToLive : lessor.TimeToLive.specKeys (GF := GF) (hG := hG))
    (wp_Leases : lessor.Leases.spec (GF := GF) (hG := hG))
    (wp_WithAttachedKeys : WithAttachedKeys.spec (GF := GF) (hG := hG)) :
    foreign.spec (GF := GF) (hG := hG) := by
  intro ES FS RS cli who addr id forbidden s E ρ γa n m Qr R hwho hon hAs
  wp_start as ⟨Hlt, #Htk, #Hsv, #Hn, #Hm, HR, #HQr, #HnoR, #HnoT⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Htk0 := Htk
  iunfold clientTokAt at Htk0
  icases Htk0 with ⟨%api, %conn, -, -, #Htok, -, -, %lp, #Hlf, #Hrem⟩
  iunfold etcdstart.etcdLeaseServedOn at Hsv
  icases Hsv with ⟨-, #HrR, #HrT, #HrL⟩
  (try wp_auto)
  -- `Revoke(id)`: its success has `Qr`
  wp_apply (wp_reqCtx who hAs) as %c %cancel ⟨#Hcancel, %ci, %cd, %Hc, #Hctx, #Hce, #Hout0⟩
  subst Hc
  have hout : akOut who = akOut who := rfl
  ihave #Hout : metadata.outMD ci (akOut who) $$ []
  · unfold akOut; iexact Hout0
  (try wp_auto)
  -- (#90, ledger 2026-12-08) the off revocation's update, vacuous: auth is on
  ihave #Hvac : iprop(□ (⌜E.authOn = false⌝ → kvAu1 (ρ).kv (kvOpStep (.leaseRevoke id)) Qr)) $$ []
  · iintro !> %h; rw [hon] at h; cases h
  wp_apply (wp_Revoke lp conn [addr] (etcdLeaseRevokeSpecOn (srvTLSId s) E ρ) _
      ci (akOut who) cd id) $$ [$Hlt] as %r %err ⟨Hlt, Hr⟩
  · iframe #
    iapply (revoke_attempt s E ρ conn _ n id Qr (fun _ => iprop(∃ σ : KVState, ⌜id ∈ σ.leases.ids⌝ ∗ Qr σ)))
    iframe #
    isplitl []
    · iintro !>
      iapply HQr
      · iexact Htok
      · ipureintro; exact hout
    iintro !> %md %m' - Hres -
    iunfold v3rpc.leaseRevokeResT at Hres
    ihave Hres := Hres $$ %hon
    icases Hres with ⟨%hm, %L, -, %Hge, -, HQ⟩
    iexists _; iframe HQ; ipureintro; exact Hge.2
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  icases Hr with (⟨-, %m', -, ⟨%σ, %Hlive, HQ⟩⟩ | ⟨%Herr, -⟩)
  · iapply fupd_wp
    imod HnoR $$ %σ %Hlive HQ HR with ⟨⟩
  wp_apply (wp_refused who _ err Herr.1)
  (try wp_auto)
  -- `TimeToLive(id, WithAttachedKeys())`: its success has the check over `id`'s keys
  wp_apply (wp_reqCtx who hAs) as %c %cancel ⟨#Hcancel, %ci, %cd, %Hc, #Hctx, #Hce, #Hout0⟩
  subst Hc
  have hout : akOut who = akOut who := rfl
  ihave #Hout : metadata.outMD ci (akOut who) $$ []
  · unfold akOut; iexact Hout0
  (try wp_auto)
  wp_apply wp_WithAttachedKeys as %f #Hf
  (try wp_auto)
  wp_apply wp_slice_literal (l := [f])
  isplitr
  · ipureintro; rfl
  iintro %slo ⟨Hslo, -⟩
  ipersist Hslo
  ihave #Hopts := leaseOptsAt_one (GF := GF) _ f (fun _ => true) $$ [Hslo Hf]
  · iframe #
  (try wp_auto)
  wp_apply (wp_TimeToLive lp conn [addr] (etcdLeaseTTLSpecMd (srvTLSId s) (leaseTTLRow s (mvcc.api.mvccLeases E.γ)) E (mvcc.api.mvccLeases E.γ))
      (fun r => iprop(∃ tok : Option GoString, (|={⊤}=> akTokSeen γa who tok) ∗
        leaseCheckFrom (srvTLSId s) E tok n (fun info =>
          [∗list] j ∈ r.keys, auth.permVerdictFrom E.authMode n info j [] .read GoInterface.nil)))
      ci (akOut who) cd id _ [fun _ => true]) $$ [$Hlt] as %r %err ⟨Hlt, Hr⟩
  · iframe #
    iapply (ttl_attempt_seen s E (mvcc.api.mvccLeases E.γ) γa who conn _ n m (id, leaseKeysFold [fun _ => true] false) _ hout)
    iframe #
    iintro !> %r' %tok Hs #Hck
    iexists tok
    iframe Hs
    have hk : leaseKeysFold [fun _ => true] false = true := rfl
    isimp only [hk, ↓reduceIte] at Hck
    iexact Hck
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  icases Hr with (⟨%Herr, %m', %h, %ks, -, -, -, -, -, #Hksf, ⟨%kbs, #Hks, #Hkbs⟩, %tok, Hs, #Hck⟩ | ⟨%Herr, -⟩)
  · subst Herr
    ihave %Hkl := ownSlice_len $$ Hks
    ihave %Hkl2 := BigSepL2.bigSepL2_length $$ Hkbs
    (try wp_auto)
    ihave HI : (∃ (i : w64) (kb0 : GoSlice),
        "i" ∷ i_ptr ↦ i ∗ "kb" ∷ kb_ptr ↦ kb0 ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z ks.len⌝ : IProp GF) $$ [i kb]
    · iexists W64 0, _
      iframe
      ipureintro; constructor <;> word
    wp_for HI
    wp_if_destruct
    · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z ks.len := ⟨Hi.1, Hif⟩
      simp only [Hb', _root_.and_self, ↓reduceIte]
      list_elem kbs (sint.nat i) as kb
      obtain ⟨k, hkv⟩ : ∃ k, m'.keys[sint.nat i]? = some k :=
        ⟨_, List.getElem?_eq_getElem (by rw [← Hkl2]; exact (List.getElem?_eq_some_iff.1 Hkb_lookup).1)⟩
      wp_apply wp_load_slice_index ks (sint.Z i) kbs DFrac.discard kb Hi.1 $$ [Hks] as -
      · iframe #; ipureintro; exact Hkb_lookup
      ihave #Hkb := BigSepL2.bigSepL2_lookup Hkb_lookup hkv $$ Hkbs
      by_cases hbad : who = go!"v" ∨ k = forbidden
      · iapply fupd_wp
        imod Hs with #Hs
        have hin : k ∈ m'.keys := List.mem_of_getElem? hkv
        imod HnoT $$ %k %hbad %tok %(m'.keys) %hin Hs Hck with ⟨⟩
      (try wp_auto)
      wp_if_destruct
      · exact absurd (Or.inl rfl) hbad
      (try wp_auto)
      wp_apply wp_bytes_to_string kb k DFrac.discard $$ [Hkb] as -
      · iframe #
      (try wp_auto)
      wp_if_destruct
      · exact absurd (Or.inr Hif) hbad
      · (try wp_auto)
        wp_for_post
        iframe
        iexists i + W64 1, _
        iframe
        ipureintro
        constructor <;> word
    · (try wp_auto)
      -- The response of Leases lists IDs only.
      wp_apply (wp_reqCtx who hAs) as %c %cancel ⟨#Hcancel, %ci, %cd, %Hc, #Hctx, #Hce, #Hout0⟩
      subst Hc
      have hout : akOut who = akOut who := rfl
      ihave #Hout : metadata.outMD ci (akOut who) $$ []
      · unfold akOut; iexact Hout0
      (try wp_auto)
      wp_apply (wp_Leases lp conn [addr] (etcdLeaseLeasesSpecMd (srvTLSId s) E (mvcc.api.mvccLeases E.γ))
          (fun _ => iprop(True)) ci (akOut who) cd) $$ [$Hlt] as %r %err ⟨Hlt, -⟩
      · iframe #
        iapply (leases_attempt_seen s E (mvcc.api.mvccLeases E.γ) γa who conn _ n m _ hout)
        iframe #
        iintro !> %r' %tok %i %hi _ _ _
        itrivial
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)
      iapply HΦ; iframe Hlt HR
  cases err with
  | nil => exact absurd rfl Herr.1
  | ok ei =>
  (try wp_auto)
  -- The response of Leases lists IDs only.
  wp_apply (wp_reqCtx who hAs) as %c %cancel ⟨#Hcancel, %ci, %cd, %Hc, #Hctx, #Hce, #Hout0⟩
  subst Hc
  have hout : akOut who = akOut who := rfl
  ihave #Hout : metadata.outMD ci (akOut who) $$ []
  · unfold akOut; iexact Hout0
  (try wp_auto)
  wp_apply (wp_Leases lp conn [addr] (etcdLeaseLeasesSpecMd (srvTLSId s) E (mvcc.api.mvccLeases E.γ))
      (fun _ => iprop(True)) ci (akOut who) cd) $$ [$Hlt] as %r %err ⟨Hlt, -⟩
  · iframe #
    iapply (leases_attempt_seen s E (mvcc.api.mvccLeases E.γ) γa who conn _ n m _ hout)
    iframe #
    iintro !> %r' %tok %i %hi _ _ _
    itrivial
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ; iframe Hlt HR

end proof

end etcd_authlease
end EtcdGrove
end Perennial
