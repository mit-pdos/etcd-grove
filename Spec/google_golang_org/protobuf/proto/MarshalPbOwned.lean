/-
`proto.Marshal` of an owned message (2026-12-12, pbfrac; ledger 2026-12-12, "`wal.WAL.SaveSnapshot.spec` ... route O"):
`proto.MarshalPb.spec` with the frozen `roC` replaced by the owned `ownC` (`PbOwned.lean`), taken and given
back fresh. Proved over `PbOwnedOk` (`Proof/google_golang_org/protobuf/proto/MarshalPbOwned.lean`). Lean-first.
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

/-- **`proto.Marshal(m)` of an owned `*T` holding the wire content `c`** (`ownC`, its owned levels' caches
holding anything), which marshals, with its size below `2^48`: a fresh slice of its encoding `pbEncC I c`,
and `nil`; not `nil` for a non-nil `*T`. The message comes back with every cache fresh (`ownCFresh`, which
gives `ownC` back by `PbOwnedOk`'s law), still owned: the caller may write it afterwards.

As `proto.MarshalPb.spec` (its docstring: protobuf-go's code), with `roC` (frozen, shared) replaced by `ownC`.
**The size caches**: `Marshal` sizes every level (`PbModelSize(false)`, storing each cache), then appends with
`UseCachedSize`, reading the nested caches back as length prefixes (`proto/encode.go:184-193`). On a frozen
message the argument that no stale cache is read between the passes is global (`PbCacheFresh.lean`'s
header); on an owned one it is local: the calling thread holds every owned level whole (its fields and its
`sizeCache`, `PbOwnedOk`'s contracts), so no other thread writes a field or a cache between the passes, and
a frozen sub-message an instance's `ownC` points to is read only after the size pass refreshed it (the
owned case of that header). **Premises**: `PbCodecOk I` (the dispatch: `*T` has the generated methods) and
`PbOwnedOk I O` (proved per type, never asserted). -/
abbrev proto.MarshalPbOwned.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O →
  ∀ (l : Loc) (c : I.data.C), I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ O.ownC l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      O.ownCFresh l c ∗
      d ↦* pbEncC I c ∗ ownSliceCap w8 d (DFrac.own 1) ∗ ⌜l ≠ null → d ≠ slice.nil⌝ }}

end spec

end EtcdGrove
end Perennial
