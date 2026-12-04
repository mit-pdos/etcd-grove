/-
`(*etcdserverpb.TxnResponse).PbModelDecode(b, depth)` (#37 S4.3 batch E): `b` decoded into a `TxnResponse` being decoded
(`txnRespDecSt`), merging, its nested messages at `depth - 1` (`txnRespDecodeD`): `false` at depth 0 or where it
errs. Mutually recursive with `ResponseOp.PbModelDecode` and both types' `PbModelDecodeField` (proved together,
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
abbrev TxnResponse.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (t : TxnRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ txnRespDecSt (GF := GF) l t ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ t', txnRespDecSt l t' ∗
      ⌜match txnRespDecodeD (uint.nat depth) t bs with
        | none => ok = false
        | some t'' => ok = true ∧ t' = t''⌝ }}

end spec

end EtcdGrove
end Perennial
