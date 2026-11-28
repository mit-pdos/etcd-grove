/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__dialWithBalancerForKey.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__dialWithBalancerForKey
public import Spec.go_etcd_io.etcd.client.v3.Client__credentialsForEndpoint
public import Spec.go_etcd_io.etcd.client.v3.Client__dialWithContext
public import Spec.google_golang_org.grpc.WithResolvers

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

theorem Client.dialWithBalancerForKey.wp_proof
    (wp_credentialsForEndpoint : Client.credentialsForEndpoint.spec (GF := GF) (hG := hG))
    (wp_WithResolvers : grpc.WithResolvers.spec (GF := GF) (hG := hG))
    (wp_dialWithContext : Client.dialWithContext.spec (GF := GF) (hG := hG)) :
    Client.dialWithBalancerForKey.spec (GF := GF) (hG := hG) := by
  intro c cfg cr ctx key r esl eps atb P n
  wp_start as ⟨Hlt, #Hc, #Hcfg, #Hdo, #Hatb, #Htb, #Hcr, Hesl, %Hplain, Hro⟩
  obtain ⟨ep, rest, rfl⟩ : ∃ ep rest, eps = ep :: rest := by
    cases eps with
    | nil => exact absurd rfl Hplain.1
    | cons a l => exact ⟨a, l, rfl⟩
  have Hp1 : plainEndpoint ep := Hplain.2 ep List.mem_cons_self
  ihave #Hgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len _ _ _ $$ Hesl
  wp_auto
  rw [decide_eq_false (show ¬ esl.len = W64 0 by
    intro h
    have h1 := Hlen.1
    rw [h] at h1
    have : sint.nat (W64 0) = 0 := by decide
    rw [this] at h1
    simp at h1)]
  wp_auto
  rw [ite_eq_left (by simp at Hlen; word)]
  wp_apply wp_load_slice_index esl (sint.Z (W64 0)) (ep :: rest) (DFrac.own 1) ep (by decide) $$ [$Hesl]
    as Hesl
  · ipureintro; rfl
  wp_apply wp_credentialsForEndpoint c ep cr $$ [$Hcr]
  · ipureintro; exact Hp1
  wp_apply wp_slice_literal (V := GoInterface) [resolverIface r]
  isplitr
  · ipureintro; rfl
  iintro %bl ⟨Hbl, -⟩
  ipersist Hbl
  (try wp_auto)
  wp_apply wp_WithResolvers _ [resolverIface r] $$ [$Hgrpc $Hbl] as %o #Ho
  wp_apply wp_slice_literal (V := GoInterface) [o]
  isplitr
  · ipureintro; rfl
  iintro %ol ⟨Hol, -⟩
  (try wp_auto)
  ihave Hnil := ownSlice_nil (V := GoInterface) (GF := GF) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := GoInterface) (GF := GF)
  wp_apply wp_slice_append (V := GoInterface) slice.nil [] _ [o] (DFrac.own 1) $$ [$Hnil $Hnilc $Hol]
    as %o2 ⟨Ho2, -, -⟩
  ipersist Ho2
  (try wp_auto)
  rw [ite_eq_left (by simp at Hlen; word)]
  wp_apply wp_load_slice_index esl (sint.Z (W64 0)) (ep :: rest) (DFrac.own 1) ep (by decide) $$ [$Hesl]
    as Hesl
  · ipureintro; rfl
  ihave Hrb := etcdResolver_grpc (GF := GF) r (ep :: rest) Hplain $$ Hro
  wp_apply wp_dialWithContext c cfg ctx key ep cr o2 (resolverIface r) (ep :: rest) atb P n
    $$ [$Hpkg $Hlt $Hc $Hcfg $Hdo $Hatb $Htb $Hrb]
    as %conn %err Hres
  · isplitr
    · ipureintro; exact ⟨Hp1, Hplain⟩
    iunfold dialOptsAt
    iexists [o]
    rw [List.nil_append]
    iframe Ho2
    iapply BigSepL2.bigSepL2_singleton.2; iexact Ho
  (try wp_auto)
  iapply HΦ
  iexact Hres

end proof

end EtcdGrove
end Perennial
