/-
**etcd's resolver meets grpc's resolver contract** (#81 group D, 2026-12-03: `etcdResolver_grpc`, a
theorem over `EtcdManualResolver.Build`'s spec; until then a trust-boundary axiom in
`Proof/go_etcd_io/etcd/client/v3/InvClientNew.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.EtcdManualResolver__Build

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.internal.resolver.Assumptions]
variable [manual_sem : google_golang_org.grpc.resolver.manual.Assumptions]
variable [resolver_sem : google_golang_org.grpc.resolver.Assumptions]

open go_etcd_io.etcd.client.v3.internal.resolver (EtcdManualResolver)
open google_golang_org.grpc.resolver.manual (Resolver)

/-- `wp_method_call` at the method `m` of `t`. -/
local macro "wp_mcall" t:term:max m:term:max : tactic =>
  `(tactic| (rw [MethodUnfold.method_unfold (t := $t) (m := $m)]; (try iPkgInit)))

/-- **etcd's resolver, dialed with plain endpoints, resolves to them** (#81 group D, 2026-12-03: a
theorem; until then an axiom): `grpcResolverAt`'s contract, with the resolver's state
(`etcdResolverSt`) as the builder's: `*EtcdManualResolver` has no `OverrideAuthority` method; its
`Scheme()` (promoted from the manual resolver) returns `Schema`; its `Build` is
`EtcdManualResolver.Build`'s spec (no error, the manual resolver built over the endpoints). -/
theorem etcdResolver_grpc
    (wp_Build : resolver.EtcdManualResolver.Build.spec (GF := GF) (hG := hG))
    (r : Loc) (eps : List GoString) (hpl : plainEndpoints eps) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.resolver ∗
      etcdResolverOwn r eps ⊢ grpcResolverAt (resolverIface r) etcdScheme eps := by
  iintro ⟨#Hpkg, Hown⟩
  iunfold grpcResolverAt
  iexists (etcdResolverSt r eps), ⟨go.GoType.PointerType EtcdManualResolver.ty, #r⟩
  isplitr
  · ipureintro; rfl
  isplitl [Hown]
  · iapply etcdResolverSt_of_own $$ Hown
  isplitr
  · ipureintro
    show go.typeSetContains (go.GoType.PointerType EtcdManualResolver.ty)
      google_golang_org.grpc.resolver.AuthorityOverrider.ty = false
    go_type_set
  isplitr
  · ipureintro
    unfold grpcSchemeOk etcdScheme
    decide
  isplitr
  · iintro !> %Φ HS HΦ
    dsimp only
    iunfold etcdResolverSt at HS
    icases HS with ⟨%mr, %sl, %sc, %cc, %ls, %Hrnn, HR, Hend, #Hsl, Hsc, #Hsco, #Hfix, Hcc, Hls⟩
    wp_mcall (go.GoType.PointerType EtcdManualResolver.ty) go!"Scheme"
    wp_auto
    wp_mcall (go.GoType.PointerType Resolver.ty) go!"Scheme"
    iunfold manualResolverFix at Hfix
    icases Hfix with ⟨#Hmu, #Hsch, #HB, #HU, #HN, #HC⟩
    wp_auto
    iapply HΦ
    iunfold etcdResolverSt
    iexists mr, sl, sc, cc, ls
    iframe HR Hend Hsc Hcc Hls Hsl Hsco
    isplitr
    · ipureintro; exact Hrnn
    iunfold manualResolverFix
    iframe #
  · iintro !> %tgt %ccv %opts !> %Φ ⟨HS, #Hcc⟩ HΦ
    dsimp only
    wp_apply wp_Build $$ [HS] as %res %err ⟨%Herr, Hb⟩
    · iframe HS Hcc
      ipureintro; exact hpl
    iapply HΦ
    ileft
    iframe Hb
    ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
