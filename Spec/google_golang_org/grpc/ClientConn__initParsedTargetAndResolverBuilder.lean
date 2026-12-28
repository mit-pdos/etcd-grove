/-
`(*ClientConn).initParsedTargetAndResolverBuilder()` (the grpc model's `clientconn.go:698-735`, grpc-go
v1.84.0's): the dial target's parse and resolver builder, which `NewClient` stores. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.net.url.ParseDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`cc.initParsedTargetAndResolverBuilder()`** (#81 nc, 2026-12-03): logs the target
(`logger.Infof`: a no-op in the grpc model, a known limitation, `models/README.md`), parses it
(`parseTarget`) and looks its scheme up (`getResolver`); when that finds no builder, it falls back to the
dial's default scheme (`defaultScheme + ":///" + target`). It stores the parsed target and the builder in
`cc.parsedTarget` and `cc.resolverBuilder` and returns `nil`, or returns an error.
(1) The dial's resolvers one builder `rb` (one or more times) of the lower-case scheme `scheme`
(`builderSchemeOk`, given its state `S`, given back; the parsed target `url.Parse`'s of the target), a target `scheme://h/p` (`grpcTargetHostOk`) and a
lower-case default scheme (`grpcSchemeOk`): `rb`, or an error (the target does not parse, and then neither
does the fallback).
(2) No dial resolvers, a target `passthrough:///a` (`dialPassthrough`'s) or, with the default scheme
`passthrough`, a target of passthrough bytes whose first byte is a digit (`dialDefaultPassthrough`'s):
grpc's `passthrough` builder (from the registry grpc's initializer froze, grpc's fact), a parsed target of
endpoint `ep` (`a`, or the target), and no error. -/
abbrev grpc.ClientConn.initParsedTargetAndResolverBuilder.spec : Prop :=
  (∀ (cc : Loc) (t : GoString) (tq : DFrac) (d : google_golang_org.grpc.dialOptions) (dq : DFrac)
    (rbs : List GoInterface) (pt0 : google_golang_org.grpc.resolver.Target) (rb0 : GoInterface)
    (rb : GoInterface) (ii : GoInterfaceOk) (scheme : GoString) (S : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"target" cc ↦{tq} t ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗ d.resolvers' ↦*{dq} rbs ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦ pt0 ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦ rb0 ∗
      ⌜rbs ≠ [] ∧ (∀ r ∈ rbs, r = rb) ∧ rb = GoInterface.ok ii ∧ grpcSchemeOk scheme ∧
        grpcTargetHostOk scheme t ∧ grpcSchemeOk d.defaultScheme'⌝ ∗
      S ∗ builderSchemeOk ii scheme S }}
    (App (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"initParsedTargetAndResolverBuilder")) (Val #()))
  {{ (err : GoInterface), RET #err;
      structFieldRef google_golang_org.grpc.ClientConn go!"target" cc ↦{tq} t ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗ d.resolvers' ↦*{dq} rbs ∗ S ∗
      (∃ pt : google_golang_org.grpc.resolver.Target,
        structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦ pt ∗
        ⌜err = GoInterface.nil → ∃ (r : net.url.URLRec) (ul : Loc), net.url.parseURL t = .ok r ∧
          pt = google_golang_org.grpc.resolver.Target.mk (r.val ul)⌝) ∗
      ((⌜err = GoInterface.nil⌝ ∗ structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦ rb) ∨
        (⌜err ≠ GoInterface.nil ∧ net.url.parseURL t = .err⌝ ∗ ∃ rb' : GoInterface,
          structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦ rb')) }}) ∧
  (∀ (cc : Loc) (t : GoString) (tq : DFrac) (d : google_golang_org.grpc.dialOptions) (dq : DFrac)
    (pt0 : google_golang_org.grpc.resolver.Target) (rb0 : GoInterface) (ep : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"target" cc ↦{tq} t ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      d.resolvers' ↦*{dq} ([] : List GoInterface) ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦ pt0 ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦ rb0 ∗
      ⌜(∃ a : GoString, a ≠ [] ∧ (∀ b ∈ a, passthroughByteOk b) ∧ t = go!"passthrough:///" ++ a ∧ ep = a) ∨
        (d.defaultScheme' = go!"passthrough" ∧ (∀ b ∈ t, passthroughByteOk b) ∧
          (∃ (b : w8) (rest : GoString), t = b :: rest ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧ ep = t)⌝ }}
    (App (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"initParsedTargetAndResolverBuilder")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"target" cc ↦{tq} t ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      d.resolvers' ↦*{dq} ([] : List GoInterface) ∗
      ∃ (p : Loc) (pt : google_golang_org.grpc.resolver.Target),
        structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦ pt ∗
        structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦
          interface.mkOk (go.GoType.PointerType
            google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder.ty) #p ∗
        ⌜targetEndpoint pt = ep⌝ }})

end spec

end EtcdGrove
end Perennial
