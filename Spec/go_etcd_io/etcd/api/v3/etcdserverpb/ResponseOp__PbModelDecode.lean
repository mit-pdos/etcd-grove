/-
`(*etcdserverpb.ResponseOp).PbModelDecode(b, depth)` (#37 S4.3 batch E): `b` decoded into a `ResponseOp` being decoded
(`respOpDecSt`), merging, its nested messages at `depth - 1` (`respOpDecodeD`): `false` at depth 0 or where it
errs. Mutually recursive with `TxnResponse.PbModelDecode` and both types' `PbModelDecodeField` (proved together,
`ResponseOp__PbModelDecode.lean`, by induction on the depth). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev ResponseOp.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : RespOpC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ respOpDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', respOpDecSt l c' ∗
      ⌜match respOpDecodeD (uint.nat depth) c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
