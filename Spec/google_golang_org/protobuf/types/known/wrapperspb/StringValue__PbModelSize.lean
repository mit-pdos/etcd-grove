/-
`(*wrapperspb.StringValue).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `StringValue` holding exactly `c` (`strValRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`strValSize`, the length of `strValEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`strValFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `strValFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `StringValue` holding `c` with the cache `sc` (`strValOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValue

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known EtcdPb WrappersPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev StringValue.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : StrValC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ strValRoC (GF := GF) l c ∗
      (if fr then strValFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType wrapperspb.StringValue.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → strValSize c < 2 ^ 63 →
        sint.Z n = strValSize c⌝ ∗
      (⌜cached = false ∧ strValSize c < 2 ^ 63⌝ -∗ strValFresh l c) }}

/-- See the file header. -/
abbrev StringValue.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : StrValC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (strValSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ strValOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType wrapperspb.StringValue.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, strValOwnAt l c sc' ∗
      ⌜strValSize c < 2 ^ 63 → sint.Z n = strValSize c ∧ sc' = cacheStore (strValSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
