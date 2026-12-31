-- The copy for the part `RaftNoAx/` of `Proof/google_golang_org/protobuf/proto/PbCodecOk.lean` (etc/copy-part.py; rerun it, do not edit).
/-
**The generated codec methods of a registered message type agree with its model** (#37 stage
S3c-generic, 2026-12-03; `notes/decisions.md`, "stage S3c-generic: PbCodecOk and pbRegistryOk").

The protobuf model (`models/protobuf-go/proto/model.go`) composes the entry points `proto.Marshal`,
`MarshalOptions.MarshalAppend`, `Size`, `Unmarshal` and `Clone` from the methods
`models/protobuf/pbgen.py --pbmodel` generates into each message type's package (`pbmodel_gen.go`:
`PbModelSize`, `PbModelAppend`, `PbModelUnmarshal`, `PbModelClone`, `PbModelIsInit`, `PbModelIsNil`,
...), reached through `modelOf`'s type assertion to `pbModelMessage`. `PbCodecOk I` is the contract
of `I.data.ty`'s methods those entry points' proofs need, stated in `PbModelC`'s vocabulary
(`InvProto.lean`), and nothing more:

- `*T` implements `pbModelMessage` (`modelOf`'s assertion) and `proto.Message` (`Clone`'s);
- `PbModelSize(false)` on a frozen `roC l c`: `c`'s size (when it fits an `int`), and then a witness
  `fresh l c` that the size pass left every level's size cache fresh, for good;
- the witness meets `PbFreshOk` (since 2026-12-03, branch `pb37-cacheghost`): it is persistent; a cached
  `PbModelSize(true)` of a frozen `roC l c` holding it returns the size (the model's `UseCachedSize`
  marshal sizes its buffer so); `PbModelAppend(b, true)` on a frozen `roC l c` with it, for a message
  that marshals and a result below `2^48`, appends `pbEncC I c` and returns `nil`, the result's array
  `b`'s when it fits (Perennial's `sliceKeep`);
- `PbModelIsInit()`: `true` for a message that marshals (no required field missing);
- `PbModelIsNil()`: `true` only at the nil pointer;
- `PbModelUnmarshal(b)` into a `blank l`: what `proto.UnmarshalPb.spec` says of `proto.Unmarshal`;
- `PbModelClone()`: what `proto.ClonePb.spec` says of `proto.Clone`.

**`fresh`** is the instance's own (an existential): the predicate a size pass leaves and a cached
append needs. `PbModelAppend(b, true)` reads each nested level's size cache as its length prefix
(protobuf-go's `MarshalUseCachedSize`, `internal/impl/codec_field.go:163-172`), so on `roC` alone it is
false at a type with message fields (a level frozen after it was sized and written holds a stale
cache: the cached marshal fails); after a `PbModelSize(false)` of the same message, every level holds
its size (`PbCacheFresh.lean`, "Why freshness, once reached, is forever"). A cached `PbModelSize(true)`
reads the top level's cache too, so even at a type without message fields (`walpb.Record`) `fresh` is
the level's own ghost state (`recFresh`: its hidden-field invariant's flag set to the size). `pbCacheFresh`
(`PbCacheFresh.lean`) is "some witness meeting `PbFreshOk` holds": the vocabulary of the cached specs.

Generic: no instance and no axiom here. `proto.MarshalPb`, `UnmarshalPb`, `SizePb`, `MarshalAppendPb`,
`ClonePb` and the cached `SizePbFresh`, `MarshalAppendCachedPb`, `MarshalCachedPb` are proved from it (their
proofs, over `PbCodecOkWp.lean`), their premise `PbCodecOk I` since #37 S5
(2026-12-03; until then a registration, through the interim axiom `pbRegistryOk`, deleted); every instance
proves it from its methods' proved specs (`X_codecOk`: `wal/walpb/PbRecordCodecOk.lean`, raft's
`PbEntryCodecOk.lean`, ...).
-/
module

public import RaftNoAx.Proof.google_golang_org.protobuf.proto.InvProto
public import Perennial.Golang.Theory.Slice
public import GeneratedProof.google_golang_org.protobuf.proto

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

/-- **The contract of a size-cache freshness witness `fresh` at a registered type** (see the file
header): persistent; a cached `PbModelSize(true)` of a frozen `roC l c` holding it returns `c`'s size
(below `2^63`); a cached `PbModelAppend(b, true)` holding it appends `pbEncC I c` and returns `nil`, for a
message that marshals and a result below `2^48`, the result's array `b`'s when it fits (`sliceKeep`).
What `PbCodecOk` says of its witness, and what `pbCacheFresh` (`PbCacheFresh.lean`) quantifies over. -/
def PbFreshOk (I : PbTypeC GF) (fresh : Loc → I.data.C → IProp GF) : Prop :=
  (∀ (l : Loc) (c : I.data.C), Persistent (fresh l c)) ∧
  -- `PbModelSize(true)` on a fresh message
  (∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ fresh l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #true))
    {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ }}) ∧
  -- `PbModelAppend(b, true)`
  (∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    I.data.marshals (I.data.modelOf c) → bs.length + I.data.size c < 2 ^ 48 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ fresh l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }})

/-- **The contract of a registered type's generated `PbModel*` methods** (see the file header). The decode's clause that the
decoded content is every marshaling content with those bytes must have no premise on sizes: grpc's class of message models
(`ProtoMsg.CodecOk`) rests on it for a receiver to be reachable (`examples/axiomcx/grpccodecok/DupExcluded.lean` stops
compiling if it is weakened, for one construction). -/
def PbCodecOk (I : PbTypeC GF) : Prop :=
  go.typeSetContains (go.GoType.PointerType I.data.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true ∧
  go.typeSetContains (go.GoType.PointerType I.data.ty)
      google_golang_org.protobuf.proto.Message.ty = true ∧
  ∃ fresh : Loc → I.data.C → IProp GF,
  PbFreshOk I fresh ∧
  -- `PbModelSize(false)`: the size, and the witness (below `2^63`)
  (∀ (l : Loc) (c : I.data.C),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; ⌜I.data.size c < 2 ^ 63 → sint.Z n = I.data.size c⌝ ∗
        (⌜I.data.size c < 2 ^ 63⌝ -∗ fresh l c) }}) ∧
  -- `PbModelIsInit()`
  (∀ (l : Loc) (c : I.data.C),
    {{ I.data.roC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsInit")) (Val #()))
    {{ (r : Bool), RET #r; ⌜I.data.marshals (I.data.modelOf c) → r = true⌝ }}) ∧
  -- `PbModelIsNil()`
  (∀ (l : Loc) (c : I.data.C),
    {{ I.data.roC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelIsNil")) (Val #()))
    {{ (r : Bool), RET #r; ⌜r = true → l = null⌝ }}) ∧
  -- `PbModelUnmarshal(b)`
  (∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc),
    {{ I.data.blank l ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelUnmarshal")) (Val #b))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
        ⌜(∃ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) ∧ I.data.ufValid c₀ ∧
            bs = pbEncC I c₀) → err = GoInterface.nil⌝ ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ c : I.data.C, I.data.decC l c ∗
          ⌜I.data.wire (I.data.modelOf c) bs ∧ I.data.size c ≤ 2 * bs.length ∧ I.data.ufValid c ∧
            ∀ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) → I.data.ufValid c₀ →
              bs = pbEncC I c₀ → c = c₀⌝) }}) ∧
  -- `PbModelClone()`
  (∀ (l : Loc) (c : I.data.C),
    {{ I.data.roC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelClone")) (Val #()))
    {{ (l' : Loc), RET #(interface.mkOk (go.GoType.PointerType I.data.ty) #l');
        ∃ c' : I.data.C, I.data.decC l' c' ∗
          ⌜I.data.eqv (I.data.modelOf c) (I.data.modelOf c') ∧ I.data.ufValid c' ∧
            (I.data.marshals (I.data.modelOf c) → c' = c)⌝ }})

end defs

end EtcdGrove
end Perennial
