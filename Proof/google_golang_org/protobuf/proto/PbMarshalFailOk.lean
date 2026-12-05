/-
**A content that does not marshal makes the generated marshal refuse** (#37, for #81's attack F,
2026-12-04: the non-author review `grpc/rvw/CODECATW-REVIEW.md` §2.6, §3(b); the text approved by
coordinator-E on #81, 7425570899).

`PbCodecOk` (`PbCodecOk.lean`) states the generated methods' append and init clauses only for a content
that marshals (`I.data.marshals` is their premise). So an instance's `marshals` is only ever a premise,
and a stricter-than-Go `marshals` (one that refuses a content Go marshals: `fun _ => False`, or a check
Go does not make) passes every contract stated over `PbCodecOk`: harmless while nothing relies on "does
not marshal", but grpc's codec models state the send's failure as `¬ marshals`. `PbMarshalFailOk I O`
is the converse: "doesn't marshal" means Go's marshal refuses.

protobuf's marshal (`modelMarshal`, `models/protobuf-go/proto/model.go`: protobuf-go's
`MarshalOptions.marshal`) is the size pass, `PbModelAppend(b, true)`, then, without `AllowPartial`,
`PbModelIsInit()`; it returns `nil` only if the append returns `nil` and the check holds. The contract
(amended 2026-12-04, coordinator-E OK'd on #81, `pb37/lead6/post-81-failok3.md`) states:

- the append's `nil` only for an `appendOk` content, and `appendOk` implies `marshals`; the buffer comes
  back on every path (`∃ bs', b' ↦* bs' ∗ ownSliceCap w8 b'`; amended 2026-12-04, coordinator-E OK'd,
  `pb37/lead6/post-81-depth.md`: grpc's `codecV2.Marshal` returns its pooled buffer on error), and with
  it `b`'s array (`sliceKeep w8 b b'`, as the success clauses: `b'` is `b[0:N]`, or `b`'s array is owned
  again; amended 2026-12-05, coordinator-E OK'd on #81, 7428661352, `pb37/lead6/post-81-keep.md`:
  `codecV2.Marshal` puts the original `*[]byte` back in its pool on error);
- the append on a fresh message only (`fresh`, the contract's own witness, from its `PbModelSize(false)`
  clause, as `PbCodecOk`'s; for an owned message `O.ownCFresh`): at a type with a message-holding level
  below the root, an append at stale caches recomputes and stores a level's size from its children's
  stale caches, which `pbMsg`'s freshness flag forbids (protobuf-go's D-A race, `PbCacheFresh.lean`), so
  an "any caches" clause is false there;
- `PbModelIsInit()` returning `true`: on `false`, `modelMarshal` loads `errRequiredNotSet`, whose trusted
  initializer allocates nothing (the path is not modelled). pbgen accepts proto2 `required` fields, but
  no translated type reaches one: every translated `PbModelIsInit` (158, 2026-12-04) is the constant
  `true`, so each instance proves the clause from its method's spec.

Opt-in per type; proved from the generated methods, never assumed: generic, no instance and no axiom
here. Each instance proves it (`X_marshalFailOk`) from its methods' proved specs.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbOwned

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A content that does not marshal makes the generated marshal refuse** (see the file header): the
converse of `PbCodecOk`'s append clause, which takes `marshals` as a premise. A fresh `PbModelAppend(b,
true)` returns `nil` only for a content meeting `appendOk`, frozen or owned, and `appendOk` implies
`marshals`; it gives the buffer back on every path, and `b`'s array (`sliceKeep`). `PbModelIsInit()` returns `true`. `fresh` is the
contract's own size-cache witness, from its `PbModelSize(false)` clause (as `PbCodecOk`'s). -/
def PbMarshalFailOk (I : PbTypeC GF) (O : PbOwned I) : Prop :=
  ∃ (appendOk : I.data.C → Prop) (fresh : Loc → I.data.C → IProp GF),
  (∀ c, appendOk c → I.data.marshals (I.data.modelOf c)) ∧
  (∀ (l : Loc) (c : I.data.C), Persistent (fresh l c)) ∧
  -- PbModelSize(false), frozen: the size, and this contract's witness (as PbCodecOk's clause)
  (∀ (l : Loc) (c : I.data.C),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; ⌜I.data.size c < 2 ^ 63 → sint.Z n = I.data.size c⌝ ∗
        (⌜I.data.size c < 2 ^ 63⌝ -∗ fresh l c) }}) ∧
  -- PbModelSize(true), frozen and fresh
  (∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ fresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #true))
    {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ }}) ∧
  -- PbModelAppend(b, true), frozen and fresh, any content: `nil` only if `appendOk`
  (∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    bs.length + I.data.size c < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ fresh l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
        ⌜err = GoInterface.nil → appendOk c⌝ }}) ∧
  -- the same, owned and fresh (given back)
  (∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    bs.length + I.data.size c < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownCFresh l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        O.ownCFresh l c ∗ (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗
        sliceKeep w8 b b' ∗ ⌜err = GoInterface.nil → appendOk c⌝ }}) ∧
  -- PbModelIsInit() returns true, frozen and owned
  (∀ (l : Loc) (c : I.data.C),
    {{ I.data.roC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsInit")) (Val #()))
    {{ RET #true; True }}) ∧
  (∀ (l : Loc) (c : I.data.C),
    {{ O.ownCFresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsInit")) (Val #()))
    {{ RET #true; O.ownCFresh l c }})

end defs

end EtcdGrove
end Perennial
