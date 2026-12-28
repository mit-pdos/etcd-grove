/-
The proof of `(*ClientConn).initParsedTargetAndResolverBuilder`
(`Spec/google_golang_org/grpc/ClientConn__initParsedTargetAndResolverBuilder.lean`).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__initParsedTargetAndResolverBuilder
public import Spec.google_golang_org.grpc.parseTarget
public import Spec.google_golang_org.grpc.ClientConn__getResolver
public import Proof.google_golang_org.grpc.ParseTargetDial

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [grpclog_sem : google_golang_org.grpc.grpclog.Assumptions]

theorem grpc.ClientConn.initParsedTargetAndResolverBuilder.wp_proof
    (wp_parseTarget : grpc.parseTarget.spec (GF := GF) (hG := hG))
    (wp_getResolver : grpc.ClientConn.getResolver.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.initParsedTargetAndResolverBuilder.spec (GF := GF) (hG := hG) := by
  refine ⟨?_, ?_⟩
  · intro cc t tq d dq rbs pt0 rb0 rb ii scheme S
    wp_start as ⟨Ht, Hd, Hrbs, Hpt, Hrb, %Hp, HS, Hsch⟩
    obtain ⟨hne, hall, hrb, hs, ht, hds⟩ := Hp
    ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hi with ⟨-, -, -, -, -, -, ⟨%lc, #Hlog⟩, -⟩
    ihave #Hint0 : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal $$ []
    · iPkgInit
    ihave #Hint : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit (hG := hG) : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hint0
    iunfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit at Hint
    icases Hint with ⟨-, -, -, #Hus, -⟩
    wp_auto
    wp_apply (wp_slice_literal (l := _))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    haveI : google_golang_org.grpc.grpclog.DepthLoggerV2.ty ≤u
        google_golang_org.grpc.grpclog.internal.DepthLoggerV2.underlying :=
      ⟨(go.underlying_unfold (t := google_golang_org.grpc.grpclog.DepthLoggerV2.ty)).trans
        (go.underlying_unfold (t := google_golang_org.grpc.grpclog.internal.DepthLoggerV2.ty))⟩
    have htest : google_golang_org.grpc.grpclog.DepthLoggerV2.ty ≤u go.GoType.InterfaceType _ := inferInstance
    wp_auto
    wp_method_call
    unfold google_golang_org.grpc.grpclog.componentData.Infof.impl
    wp_auto
    obtain ⟨hok, hsch, hfb⟩ := parseURL_hostTarget scheme t hs ht
    wp_apply (wp_parseTarget t hok)
    iintro %pt %err Hpost
    cases hp : net.url.parseURL t with
    | ok r =>
      simp only
      icases Hpost with %Hpost
      obtain ⟨rfl, ul, rfl⟩ := Hpost
      have hr : r.scheme = scheme := hsch r hp
      wp_auto
      rw [hr]
      wp_apply (wp_getResolver.1 cc d dq rbs rb ii scheme S) $$ [Hd Hrbs HS Hsch] as ⟨Hd, Hrbs, HS⟩
      · iframe
        ipureintro
        exact ⟨hne, hall, hrb⟩
      subst hrb
      wp_auto
      iapply HΦ
      iframe
      isplitr
      · ipureintro; intro _; exact ⟨r, ul, rfl, rfl⟩
      ileft
      ipureintro
      rfl
    | err =>
      simp only
      icases Hpost with %herr
      obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
        cases err with
        | nil => exact absurd rfl herr
        | ok i => exact ⟨i, rfl⟩
      obtain ⟨hok2, hp2⟩ := hfb hp d.defaultScheme' hds
      wp_auto
      wp_apply (wp_parseTarget _ hok2)
      iintro %pt2 %err2 Hpost2
      rw [hp2]
      simp only
      icases Hpost2 with %herr2
      obtain ⟨i2, rfl⟩ : ∃ i, err2 = GoInterface.ok i := by
        cases err2 with
        | nil => exact absurd rfl herr2
        | ok i => exact ⟨i, rfl⟩
      wp_auto
      iapply HΦ
      iframe
      isplitr
      · ipureintro; intro h; cases h
      iright
      isplitr
      · ipureintro; exact ⟨herr2, trivial⟩
      iexists _
      iexact Hrb
    | excluded =>
      exfalso
      unfold net.url.parseOk at hok
      rw [hp] at hok
      cases hok
  · intro cc t tq d dq pt0 rb0 ep
    wp_start as ⟨Ht, Hd, Hrbs, Hpt, Hrb, %Hp⟩
    ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hi with ⟨-, -, -, -, -, ⟨%M, #Hreg, %Hfz⟩, ⟨%lc, #Hlog⟩, -⟩
    obtain ⟨hM0, v, hMv, pb, rfl⟩ := Hfz
    ihave #Hint0 : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal $$ []
    · iPkgInit
    ihave #Hint : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit (hG := hG) : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hint0
    iunfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit at Hint
    icases Hint with ⟨-, -, -, #Hus, -⟩
    wp_auto
    wp_apply (wp_slice_literal (l := _))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    haveI : google_golang_org.grpc.grpclog.DepthLoggerV2.ty ≤u
        google_golang_org.grpc.grpclog.internal.DepthLoggerV2.underlying :=
      ⟨(go.underlying_unfold (t := google_golang_org.grpc.grpclog.DepthLoggerV2.ty)).trans
        (go.underlying_unfold (t := google_golang_org.grpc.grpclog.internal.DepthLoggerV2.ty))⟩
    have htest : google_golang_org.grpc.grpclog.DepthLoggerV2.ty ≤u go.GoType.InterfaceType _ := inferInstance
    wp_auto
    wp_method_call
    unfold google_golang_org.grpc.grpclog.componentData.Infof.impl
    wp_auto
    rcases Hp with ⟨a, hane, hab, rfl, hea⟩ | ⟨hdef, htb, ⟨b, rest, rfl, hb1, hb2⟩, hea⟩
    all_goals subst ep
    · -- `passthrough:///a`: the registry's `passthrough` builder
      obtain ⟨r, hp, hrs, hrp, -⟩ := parseURL_passthrough a hab
      have hok : net.url.parseOk (go!"passthrough:///" ++ a) := by
        unfold net.url.parseOk; rw [hp]; rfl
      wp_apply (wp_parseTarget _ hok)
      iintro %pt %err Hpost
      rw [hp]
      simp only
      icases Hpost with %Hpost
      obtain ⟨rfl, ul, rfl⟩ := Hpost
      wp_auto
      rw [hrs]
      wp_apply (wp_getResolver.2 cc d dq go!"passthrough" M) $$ [Hd Hrbs] as ⟨Hd, Hrbs⟩
      · iframe; iexact Hreg
      rw [hMv]
      simp only [Option.getD_some]
      wp_auto
      iapply HΦ
      iframe
      isplitr
      · ipureintro; rfl
      ipureintro
      exact targetEndpoint_slash r ul a hrp
    · -- a digit-first target: no scheme, or no parse; the fallback `passthrough:///target`
      have hok1 : net.url.parseOk (b :: rest) := net.url.parseOk_digit b rest ⟨hb1, hb2⟩
      obtain ⟨r2, hp2, hrs2, hrp2, -⟩ := parseURL_passthrough (b :: rest) htb
      have e2 : go!"passthrough" ++ go!":///" ++ (b :: rest) = go!"passthrough:///" ++ (b :: rest) := rfl
      rw [← e2] at hp2
      have hok2 : net.url.parseOk (go!"passthrough" ++ go!":///" ++ (b :: rest)) := by
        unfold net.url.parseOk; rw [hp2]; rfl
      wp_apply (wp_parseTarget _ hok1)
      iintro %pt %err Hpost
      cases hp : net.url.parseURL (b :: rest)
      case excluded =>
        exfalso
        unfold net.url.parseOk at hok1
        rw [hp] at hok1
        cases hok1
      case' ok r =>
        simp only
        icases Hpost with %Hpost
        obtain ⟨rfl, ul, rfl⟩ := Hpost
        have hr : r.scheme = [] := parseURL_digit_scheme b rest ⟨hb1, hb2⟩ r hp
        wp_auto
        rw [hr]
        wp_apply (wp_getResolver.2 cc d dq [] M) $$ [Hd Hrbs] as ⟨Hd, Hrbs⟩
        · iframe; iexact Hreg
        rw [hM0]
        simp only [Option.getD_none]
        wp_auto
      case' err =>
        simp only
        icases Hpost with %herr
        obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
          cases err with
          | nil => exact absurd rfl herr
          | ok i => exact ⟨i, rfl⟩
        wp_auto
      all_goals
        rw [hdef]
        wp_apply (wp_parseTarget _ hok2)
        iintro %pt2 %err2 Hpost2
        rw [hp2]
        simp only
        icases Hpost2 with %Hpost2
        obtain ⟨rfl, ul2, rfl⟩ := Hpost2
        wp_auto
        rw [hrs2]
        wp_apply (wp_getResolver.2 cc d dq go!"passthrough" M) $$ [Hd Hrbs] as ⟨Hd, Hrbs⟩
        · iframe; iexact Hreg
        rw [hMv]
        simp only [Option.getD_some]
        wp_auto
        iapply HΦ
        iframe
        isplitr
        · ipureintro; rfl
        ipureintro
        exact targetEndpoint_slash r2 ul2 (b :: rest) hrp2

end proof

end EtcdGrove
end Perennial
