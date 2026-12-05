/-
**The size-cache witness of the failing cached marshal** (#37, `PbMarshalFailOk`, 2026-12-04): the analogue
of `pbCacheFresh` (`PbCacheFresh.lean`) for a content that may not marshal.

`PbMarshalFailOk I O` (`PbMarshalFailOk.lean`) names its own witness `fresh`, which its `PbModelSize(false)`
clause produces and its cached `PbModelSize(true)` and frozen `PbModelAppend(b, true)` clauses consume.
`PbFailFreshOk I fresh` is what a cached failing marshal needs of it (persistent; the size; the append's
`nil` only for an `appendOk` content, which marshals), and `pbFailFresh I l c` is "some witness meeting
`PbFailFreshOk` holds", as `pbCacheFresh` is of `PbFreshOk`: introduced by `proto.SizePbFail` (an uncached
`proto.Size`, as `proto.SizePbFresh` introduces `pbCacheFresh`), consumed by `proto.MarshalCachedPbFail`
and `proto.MarshalAppendCachedPbFail`. grpc's codec splits on the pure `marshals c` before its
`proto.Size`: `SizePbFresh` on the success branch, `SizePbFail` on the failing one.

**Freshness**: the witness comes only from a `PbModelSize(false)` (the contract's clause, the same uncached
size pass as `PbCodecOk`'s), so `PbCacheFresh.lean`'s global argument is unchanged: the failing cached
calls read only levels a size pass refreshed (`etc/cachedsize-allow.txt`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk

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

/-- **What a cached failing marshal needs of a witness `fresh`** (see the file header): persistent, a
cached `PbModelSize(true)` holding it returns the size, a cached `PbModelAppend(b, true)` holding it
returns `nil` only for an `appendOk` content, and `appendOk` implies `marshals`: `PbMarshalFailOk`'s
clauses on its witness. -/
def PbFailFreshOk (I : PbTypeC GF) (fresh : Loc → I.data.C → IProp GF) : Prop :=
  ∃ appendOk : I.data.C → Prop,
  (∀ c, appendOk c → I.data.marshals (I.data.modelOf c)) ∧
  (∀ (l : Loc) (c : I.data.C), Persistent (fresh l c)) ∧
  (∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ fresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #true))
    {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ }}) ∧
  (∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    bs.length + I.data.size c < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ fresh l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
        ⌜err = GoInterface.nil → appendOk c⌝ }})

/-- **Some witness meeting `PbFailFreshOk I` holds of the message at `l` holding `c`** (see the file
header): introduced by `proto.SizePbFail`, consumed by `proto.MarshalCachedPbFail` and
`proto.MarshalAppendCachedPbFail`. -/
def pbFailFresh (I : PbTypeC GF) (l : Loc) (c : I.data.C) : IProp GF :=
  iprop(<pers> ∃ fresh : Loc → I.data.C → IProp GF, ⌜PbFailFreshOk I fresh⌝ ∗ fresh l c)

instance pbFailFresh_persistent (I : PbTypeC GF) (l : Loc) (c : I.data.C) :
    Persistent (pbFailFresh I l c) := by
  unfold pbFailFresh; infer_instance

/-- A witness meeting `PbFailFreshOk` makes `pbFailFresh`. -/
theorem pbFailFresh_intro (I : PbTypeC GF) (fresh : Loc → I.data.C → IProp GF)
    (hf : PbFailFreshOk I fresh) (l : Loc) (c : I.data.C) :
    fresh l c ⊢ pbFailFresh I l c := by
  haveI := hf.choose_spec.2.1 l c
  iintro #H
  unfold pbFailFresh
  imodintro
  iexists fresh
  iframe H
  ipureintro; exact hf

/-- **`PbMarshalFailOk`'s witness meets `PbFailFreshOk`**, and its `PbModelSize(false)` clause produces
it. -/
theorem pbMarshalFailOk_fresh (I : PbTypeC GF) (O : PbOwned I) (h : PbMarshalFailOk I O) :
    ∃ fresh : Loc → I.data.C → IProp GF, PbFailFreshOk I fresh ∧
    (∀ (l : Loc) (c : I.data.C),
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c }}
        (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; ⌜I.data.size c < 2 ^ 63 → sint.Z n = I.data.size c⌝ ∗
          (⌜I.data.size c < 2 ^ 63⌝ -∗ fresh l c) }}) := by
  obtain ⟨appendOk, fresh, hok, hpers, hsz0, hsz1, hap, -, -, -⟩ := h
  exact ⟨fresh, ⟨appendOk, hok, hpers, hsz1, hap⟩, hsz0⟩

end defs

end EtcdGrove
end Perennial
