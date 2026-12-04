/-
`(*raxos.replica.src.DecideResponse_ClientBatch_SingleMessage).PbModelDecode(b, depth)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe): `b` decoded into a `DecideResponse_ClientBatch_SingleMessage` being
decoded (`qpDrSingleDecSt`), merging (`qpDrSingleDecodeInto`); `false` at depth 0 or where it errs. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch_SingleMessage

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev QpxDecideResponse_ClientBatch_SingleMessage.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : QpDrSingleC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ qpDrSingleDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', qpDrSingleDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match qpDrSingleDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
