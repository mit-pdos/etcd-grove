/-
`proto.Unmarshal` into an owned message in any state (#37 S4.0, 2026-12-03): the reuse variant of
`proto.UnmarshalPb.spec`, over a type whose generated methods meet `PbCodecOk` and whose owned
predicates meet `PbOwnedOk` (`Proof/.../proto/PbOwned.lean`, proved per type, never asserted). A
theorem, proved generically. For grpc's client unary `recvMsg` (#81 K-a: `codecV2.Unmarshal` into the
reply `*T` the caller passed, which a retry reuses; its input bytes a fraction of a pooled buffer's,
`ReadOnlyData`). Not at raft's `Entry`, `Message`, `HardState` (no `PbOwnedOk` there: coordinator-E's
`pbMsg` condition). Lean-first.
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

/-- **`proto.Unmarshal(b, m)` into an owned `*T` in any state** (`anyC`: a blank one, a decoded one, one a
failed decode left): as `proto.UnmarshalPb.spec` (its docstring: D1 and D2 and their evidence), from
`anyC` instead of `blank`, and on failure the message comes back `anyC` (so the caller may decode into
it again). Go resets first (`proto/decode.go:93-95`, `Merge` false; the model's `PbModelUnmarshal`
stores `*m = T{}` before decoding), so a successful decode is the same `decC l c` as from a blank
message. `b` is read at any fraction, not kept. **Premises**: `proto.SizePbOwned.spec`'s (`PbCodecOk I`
for the dispatch, `PbOwnedOk I O`). -/
abbrev proto.UnmarshalPbReuse.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O →
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ b ↦*{dq} bs ∗
      O.anyC l }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      ⌜(∃ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) ∧ I.data.ufValid c₀ ∧
          bs = pbEncC I c₀) → err = GoInterface.nil⌝ ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ c : I.data.C, I.data.decC l c ∗
        ⌜I.data.wire (I.data.modelOf c) bs ∧ I.data.size c ≤ 2 * bs.length ∧ I.data.ufValid c ∧
          ∀ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) → I.data.ufValid c₀ →
            bs = pbEncC I c₀ → c = c₀⌝) ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ O.anyC l) }}

end spec

end EtcdGrove
end Perennial
