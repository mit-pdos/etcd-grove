/-
`proto.Size` of an owned message (#37 S4.0, 2026-12-03): the owned variant of `proto.SizePbFresh.spec`,
over a type whose generated methods meet `PbCodecOk` and whose owned predicates meet `PbOwnedOk`
(`Proof/.../proto/PbOwned.lean`, proved per type, never asserted). A theorem, proved generically
(`Proof/.../proto/SizePbOwned.lean`). For grpc's `codecV2.Marshal` of a request the client owns (#81 K-a:
`proto.Size`, then a cached marshal, `proto.MarshalCachedPbOwned` / `proto.MarshalAppendCachedPbOwned`).
Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbOwned

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`proto.Size(m)` of an owned `*T` holding the wire content `c`** (`ownC`, its owned levels' caches
holding anything), with `c`'s size below `2^48`: returns the size, and the message comes back with every
cache fresh (`ownCFresh`: each owned level's cache its size, each frozen sub-message `pbCacheFresh`).

As `proto.SizePbFresh.spec`, with `roC` (shared, frozen) replaced by `ownC` (owned) and the persistent
`pbCacheFresh` by the owned `ownCFresh`: a message one thread owns needs no freshness argument across
threads; its fresh caches are a state of the owned predicate, which a later write of a field (outside
these specs) gives up. Against protobuf-go v1.36.12: `Size` is `MarshalOptions{}.size`
(`proto/size.go:19-21`, `:30-45`), no `UseCachedSize`: every level is recomputed (`internal/impl/
encode.go:52`, `:63-129`) and stores its size + 1 (`cacheStore`); the model's `PbModelSize(false)`
(`models/protobuf-go/proto/size.go`), whose contract on an owned message is `PbOwnedOk`'s.

**Premises**: `PbCodecOk I` (only its first conjunct is used: `*T` has the generated methods, the
model's `modelOf`), not the registration `pbModelOf GF I.data.ty = some I`: these specs are theorems
over premises proved per type, so they take no axiom (not `pbRegistryOk`) and apply to a type before its
registration (S5); at a registered type `pbRegistryOk` gives `PbCodecOk`. `PbOwnedOk I O`: the owned
predicates' laws and contracts (never asserted; raft's types have none). The size bound is
`proto.SizePbFresh.spec`'s. -/
abbrev proto.SizePbOwned.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O →
  ∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ O.ownC l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ ∗ O.ownCFresh l c }}

end spec

end EtcdGrove
end Perennial
