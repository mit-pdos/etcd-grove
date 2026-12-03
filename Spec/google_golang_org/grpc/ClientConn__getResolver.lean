/-
`(*ClientConn).getResolver(scheme)` (the grpc model's `clientconn.go:670-677`): the dial's resolver for a
scheme, else the global registry's. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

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

/-- **`cc.getResolver(scheme)`**. (1) When the dial's resolvers are one builder `rb` (one or more times),
whose `Scheme()` returns `scheme` (given its state `S`, given back): `rb`, found at the first, without
reading the global registry. (2) (#81 grpc registry, 2026-12-03) When the dial has no resolvers: the global
registry's builder at `scheme`, or `nil` (`resolver.Get`, over the registry `M` grpc's initializer froze,
`resolverRegistry M`, grpc's fact). -/
abbrev grpc.ClientConn.getResolver.spec : Prop :=
  (∀ (cc : Loc) (d : google_golang_org.grpc.dialOptions) (dq : DFrac) (rbs : List GoInterface)
    (rb : GoInterface) (ii : GoInterfaceOk) (sch : GoString) (S : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗ d.resolvers' ↦*{dq} rbs ∗
      ⌜rbs ≠ [] ∧ (∀ r ∈ rbs, r = rb) ∧ rb = GoInterface.ok ii⌝ ∗ S ∗
      builderSchemeOk ii sch S }}
    (App (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"getResolver"))
      (Val #sch))
  {{ RET #rb; structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      d.resolvers' ↦*{dq} rbs ∗ S }}) ∧
  (∀ (cc : Loc) (d : google_golang_org.grpc.dialOptions) (dq : DFrac) (sch : GoString)
    (M : GMap GoString GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      d.resolvers' ↦*{dq} ([] : List GoInterface) ∗
      _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.resolver.resolverRegistry M }}
    (App (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"getResolver"))
      (Val #sch))
  {{ RET #((M !! sch).getD GoInterface.nil); structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
      d.resolvers' ↦*{dq} ([] : List GoInterface) }})

end spec

end EtcdGrove
end Perennial
