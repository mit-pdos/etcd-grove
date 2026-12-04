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
`PbModelIsInit()`; it returns `nil` only if the append returns `nil` and the check holds. `appendOk` and
`initOk` split `marshals` between the two (for a proto3 type: `appendOk` = its strings are valid UTF-8,
`initOk` = `True`). The append clause holds at any size caches (a stale cache can only add a
size-mismatch error), so it needs no freshness witness; it is stated for both holds of `PbHeld.lean`,
frozen (`roC`) and owned (`ownC`, given back: `ownC` holds any size cache).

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
converse of `PbCodecOk`'s append and init clauses, which take `marshals` as a premise. `PbModelAppend`
returns `nil` only for a content meeting `appendOk`, at any caches, frozen or owned; `PbModelIsInit()`
returns `true` only for one meeting `initOk`; and the two together are `marshals`. -/
def PbMarshalFailOk (I : PbTypeC GF) (O : PbOwned I) : Prop :=
  ∃ (appendOk initOk : I.data.C → Prop),
  (∀ c, appendOk c → initOk c → I.data.marshals (I.data.modelOf c)) ∧
  -- PbModelAppend(b, cached), frozen, any caches: `nil` only if `appendOk`
  (∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8) (cached : Bool),
    bs.length + I.data.size c < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #cached))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        ⌜err = GoInterface.nil → appendOk c⌝ }}) ∧
  -- the same, owned (the owned message given back; `ownC` holds any size cache)
  (∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8) (cached : Bool),
    bs.length + I.data.size c < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownC l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #cached))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        O.ownC l c ∗ ⌜err = GoInterface.nil → appendOk c⌝ }}) ∧
  -- PbModelIsInit(): `true` only if `initOk`, frozen and owned
  (∀ (l : Loc) (c : I.data.C),
    {{ I.data.roC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsInit")) (Val #()))
    {{ (r : Bool), RET #r; ⌜r = true → initOk c⌝ }}) ∧
  (∀ (l : Loc) (c : I.data.C),
    {{ O.ownC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsInit")) (Val #()))
    {{ (r : Bool), RET #r; O.ownC l c ∗ ⌜r = true → initOk c⌝ }})

end defs

end EtcdGrove
end Perennial
