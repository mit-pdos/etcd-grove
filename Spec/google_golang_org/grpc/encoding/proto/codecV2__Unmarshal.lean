/-
grpc's `(*encoding/proto.codecV2).Unmarshal(data, v)` (#81 K-a1, 2026-12-04): the default codec's
decoder, into an owned `*T` of a type with proved codec contracts (`PbCodecOk`, `PbOwnedOk`).
-/
module

public import GeneratedProof.google_golang_org.grpc.encoding.proto
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.grpc.mem.BufDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`(*codecV2).Unmarshal(data, m)` into an owned `*T` in any state** (`anyC`): `data`'s bytes
materialized into one buffer from the default pool (freed after), then `proto.UnmarshalPbReuse`'s post at
their concatenation `cs.flatten`: on a valid encoding `nil` and the decoded content, the unique one of that
encoding; on an error the message back in some state. One credit of each of `data`'s buffers is spent (a
one-buffer slice is materialized by a `Ref`). Against grpc-go v1.84.0 `encoding/proto/proto.go:85-96`:
`messageV2Of` never returns `nil` here, so the `fmt.Errorf` branch is not taken. Why `2^63 - 4096`:
`MaterializeToBuffer`'s pool `Get` of the total length. -/
abbrev grpc.encoding.proto.codecV2__Unmarshal.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O →
  ∀ (cv : Loc) (s : GoSlice) (k : Nat) (cs : List (List w8)) (l : Loc),
  cs.flatten.length ≤ 2 ^ 63 - 4096 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.encoding.proto ∗
      grpc.mem.memSlice s (k + 1) cs ∗ O.anyC l }}
    (App (App (Val (cv @!! go.GoType.PointerType google_golang_org.grpc.encoding.proto.codecV2.ty
        @!! go!"Unmarshal")) (Val #s))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l : GoInterface)))
  {{ (err : GoInterface), RET #err; grpc.mem.memSlice s k cs ∗
      ⌜(∃ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) ∧ I.data.ufValid c₀ ∧
          cs.flatten = pbEncC I c₀) → err = GoInterface.nil⌝ ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ c : I.data.C, I.data.decC l c ∗
        ⌜I.data.wire (I.data.modelOf c) cs.flatten ∧ I.data.size c ≤ 2 * cs.flatten.length ∧
          I.data.ufValid c ∧
          ∀ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) → I.data.ufValid c₀ →
            cs.flatten = pbEncC I c₀ → c = c₀⌝) ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ O.anyC l) }}

end spec

end EtcdGrove
end Perennial
