/-
**Owned messages: the contract of a type's generated methods on a message one thread owns** (#37
stage S4.0, 2026-12-03; `notes/decisions.md`, "stage S4.0: owned messages, `PbOwned`/`PbOwnedOk`").

`PbCodecOk` (`PbCodecOk.lean`) states the generated `PbModel*` methods on a frozen message (`roC`): a
message every thread may read for good. grpc's client (#81 K-a, `codecV2`) also marshals a request it
owns (a struct literal `&pb.PutRequest{…}`, sized and marshalled by `codecV2.Marshal`) and decodes a
reply into a message it reuses (`codecV2.Unmarshal` into the `*T` the caller passed, which may already
hold a decoded reply). Neither is frozen, so `PbCodecOk` says nothing of them. This file adds, per
type, a separate structure of three predicates and a Prop of their laws and contracts, **not** new
fields of `PbModelC` (whose text, with `PbCodecOk`'s and `pbRegistryOk`'s, stays as approved):

- `PbOwned I`: the instance's predicates on an owned `*T`:
  - `ownC l c`: an owned `*T` holding the wire content `c`, whose owned levels' size caches may hold
    anything (a request literal once built; a decoded message). Its owned levels are held at 1; a
    sub-message it points to may instead be frozen (`roC` of the sub-type, amendment 1 of
    `s4-design.md`): the request literal's sub-messages are shared read-only pointers;
  - `ownCFresh l c`: `ownC` with every owned level's cache equal to its size, and every frozen
    sub-message fresh (`pbCacheFresh` of the sub-type): what `PbModelSize(false)` leaves;
  - `anyC l`: an owned `*T` in any state `PbModelReset` and `PbModelUnmarshal` accept (`*m = T{}` is
    their first store), what a failed decode leaves.
- `PbOwnedOk I O`: the laws `decC ⊢ |={E}=> ownC` (any mask: a decoded object may hold more than `ownC`, e.g.
  a sub-message owned that `ownC` holds frozen, frozen in the update; 2026-12-04, coordinator-E), `blank ⊢ anyC`, `ownC ⊢ anyC`, `ownCFresh ⊢ ownC`,
  `ownC ⊢ ⌜ufValid c⌝` (as `PbModelC.roC_ufValid`: so that the encoding's length is the size, from the
  encoder's `enc_ok`, which the cached marshal's buffer sizing needs), and
  the method contracts on owned levels: `PbModelSize(false)` on `ownC` (the size, and `ownCFresh`),
  `PbModelSize(true)` on `ownCFresh` (the size), `PbModelAppend(b, true)` on `ownCFresh` (the
  encoding, in `b`'s array when it fits: `sliceKeep`), `PbModelIsInit()` and `PbModelIsNil()` on
  `ownCFresh` (as `PbCodecOk`'s on `roC`: the cached marshal's last steps), `PbModelUnmarshal(b)` on
  `anyC` (`PbCodecOk`'s post on success, `anyC` back on failure), `PbModelReset()` on `anyC`
  (`blank`). Each is `PbCodecOk`'s conjunct (or `PbFreshOk`'s) with `roC`/`fresh` replaced by the
  owned predicate taken and given back.

**Never asserted.** `PbOwnedOk I O` is proved per type (S4.1 on), from the type's generated methods'
proofs, as `PbCodecOk` at `walpb.Record` (`pbRecordC_codecOk`); no axiom or registry claims it. So
the specs over it (`proto.SizePbOwned`, `MarshalAppendCachedPbOwned`, `MarshalCachedPbOwned`,
`UnmarshalPbReuse`), proved here generically, add nothing to the trust base, and a type without a
proof (raft's `Entry`, `Message`, `HardState`: coordinator-E's `pbMsg` condition) has none of them.

**What each instance provides beyond these laws** (the generic part cannot state it, since it names the
type's struct): an **introduction law** from the owned struct's points-to, its sub-message pointers
frozen (`roC` of the sub-type) or nil, to `ownC` at the content the fields make (grpc lead's
requirement 1, #37 7376210918: a request built as a struct literal). `PbOwned` is shaped so that it
can be: `ownC` is the instance's own predicate, free to be the struct's points-to with a hidden-field
invariant whose cache is unconstrained.

**The size-cache argument** (`PbCacheFresh.lean`, "Why freshness, once reached, is forever") covers
these contracts: an owned level is a level of no frozen root (a stale store into it reaches no frozen
level), and the cached append on `ownCFresh` reads a frozen sub-message's cache only under its
`pbCacheFresh`, i.e. only levels already refreshed.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk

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

/-- **A type's predicates on an owned `*T`** (see the file header): `ownC l c` (owned, holding `c`,
caches any), `ownCFresh l c` (owned, holding `c`, every cache fresh), `anyC l` (owned, any state).
Each instance also provides an introduction law from its struct's points-to to `ownC` (the file
header), which the generic part cannot state. -/
structure PbOwned (I : PbTypeC GF) where
  /-- An owned `*T` holding the wire content `c`; its owned levels' caches may hold anything, its
  frozen sub-messages (if any) are `roC` of their types. -/
  ownC : Loc → I.data.C → IProp GF
  /-- `ownC` with every owned level's cache equal to its size and every frozen sub-message fresh. -/
  ownCFresh : Loc → I.data.C → IProp GF
  /-- An owned `*T` in any state `PbModelReset` and `PbModelUnmarshal` accept. -/
  anyC : Loc → IProp GF

/-- **The laws of a type's owned predicates and the contracts of its generated methods on them** (see
the file header). Proved per type, never asserted. -/
def PbOwnedOk (I : PbTypeC GF) (O : PbOwned I) : Prop :=
  -- the laws
  (∀ (l : Loc) (c : I.data.C) (E : CoPset), I.data.decC l c ⊢ |={E}=> O.ownC l c) ∧
  (∀ (l : Loc), I.data.blank l ⊢ O.anyC l) ∧
  (∀ (l : Loc) (c : I.data.C), O.ownC l c ⊢ O.anyC l) ∧
  (∀ (l : Loc) (c : I.data.C), O.ownCFresh l c ⊢ O.ownC l c) ∧
  -- an owned message's unknown fields are valid (as `roC_ufValid`)
  (∀ (l : Loc) (c : I.data.C), O.ownC l c ⊢ ⌜I.data.ufValid c⌝) ∧
  -- `PbModelSize(false)` on an owned message: the size, and every cache fresh
  (∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ ∗ O.ownCFresh l c }}) ∧
  -- `PbModelSize(true)` on a fresh owned message
  (∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownCFresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #true))
    {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ ∗ O.ownCFresh l c }}) ∧
  -- `PbModelAppend(b, true)` on a fresh owned message
  (∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    I.data.marshals (I.data.modelOf c) → bs.length + I.data.size c < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownCFresh l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        O.ownCFresh l c ∗
        b' ↦* (bs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}) ∧
  -- `PbModelIsInit()` on a fresh owned message
  (∀ (l : Loc) (c : I.data.C),
    {{ O.ownCFresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsInit")) (Val #()))
    {{ (r : Bool), RET #r; O.ownCFresh l c ∗ ⌜I.data.marshals (I.data.modelOf c) → r = true⌝ }}) ∧
  -- `PbModelIsNil()` on a fresh owned message
  (∀ (l : Loc) (c : I.data.C),
    {{ O.ownCFresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsNil")) (Val #()))
    {{ (r : Bool), RET #r; O.ownCFresh l c ∗ ⌜r = true → l = null⌝ }}) ∧
  -- `PbModelUnmarshal(b)` into an owned message in any state
  (∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc),
    {{ O.anyC l ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelUnmarshal")) (Val #b))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
        ⌜(∃ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) ∧ I.data.ufValid c₀ ∧
            bs = pbEncC I c₀) → err = GoInterface.nil⌝ ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ c : I.data.C, I.data.decC l c ∗
          ⌜I.data.wire (I.data.modelOf c) bs ∧ I.data.size c ≤ 2 * bs.length ∧ I.data.ufValid c ∧
            ∀ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) → I.data.ufValid c₀ →
              bs = pbEncC I c₀ → c = c₀⌝) ∗
        (⌜err ≠ GoInterface.nil⌝ -∗ O.anyC l) }}) ∧
  -- `PbModelReset()` of an owned message in any state
  (∀ (l : Loc),
    {{ O.anyC l }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelReset")) (Val #()))
    {{ RET #(); I.data.blank l }})

/-- **What marshalling an owned message needs** (2026-12-12, pinsnap; ledger 2026-12-12, "`wal.WAL.SaveSnapshot.specOwned`
... G8"): the five conjuncts of `PbOwnedOk` that `proto.Marshal`'s default path uses (`wp_modelMarshal_owned`,
`proto.MarshalPbOwnedM`): the unknown fields valid, `PbModelSize(false)`, `PbModelAppend(b, true)`,
`PbModelIsInit()`, `PbModelIsNil()`, each as in `PbOwnedOk`. Not the decoded-object law: an instance whose
`ownC` fixes something a decoded message leaves arbitrary (a sub-message's pointer, `walpb`'s `pbSnapOAt`)
meets this and not `PbOwnedOk`. Implied by `PbOwnedOk` (`PbOwnedOk.marshalOk`); proved per type, never
asserted. -/
structure PbOwnedMarshalOk (I : PbTypeC GF) (O : PbOwned I) : Prop where
  ufValid : ∀ (l : Loc) (c : I.data.C), O.ownC l c ⊢ ⌜I.data.ufValid c⌝
  size : ∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ ∗ O.ownCFresh l c }}
  append : ∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    I.data.marshals (I.data.modelOf c) → bs.length + I.data.size c < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownCFresh l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        O.ownCFresh l c ∗
        b' ↦* (bs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}
  isInit : ∀ (l : Loc) (c : I.data.C),
    {{ O.ownCFresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsInit")) (Val #()))
    {{ (r : Bool), RET #r; O.ownCFresh l c ∗ ⌜I.data.marshals (I.data.modelOf c) → r = true⌝ }}
  isNil : ∀ (l : Loc) (c : I.data.C),
    {{ O.ownCFresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsNil")) (Val #()))
    {{ (r : Bool), RET #r; O.ownCFresh l c ∗ ⌜r = true → l = null⌝ }}

/-- **`PbOwnedOk` gives `PbOwnedMarshalOk`.** -/
theorem PbOwnedOk.marshalOk {I : PbTypeC GF} {O : PbOwned I} (h : PbOwnedOk I O) : PbOwnedMarshalOk I O :=
  let ⟨_, _, _, _, huf, hs, _, ha, hi, hn, _, _⟩ := h
  ⟨huf, hs, ha, hi, hn⟩

open Iris.ProofMode in
/-- **The first law from an entailment** (an instance whose `decC` entails its `ownC` outright). -/
theorem pbOwned_dec_of_ent {P Q : IProp GF} (h : P ⊢ Q) (E : CoPset) : P ⊢ |={E}=> Q := by
  iintro H
  imodintro
  iapply h
  iexact H

end defs

end EtcdGrove
end Perennial
