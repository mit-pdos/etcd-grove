/-
`(*etcdserverpb.RequestOp).PbModelDecodeField(b, num, typ, depth)` (#37 S4.3 batch E): one record's value decoded
into a `RequestOp` being decoded (`reqOpDecSt`), at a non-zero depth, its nested message at `depth - 1`
(`reqOpStep`). Part of `RequestOp.PbModelDecode`'s recursive group. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn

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
abbrev RequestOp.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : ReqOpC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 1 ≤ uint.nat depth →
  {{ reqOpDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match reqOpStep (uint.nat depth - 1) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', reqOpDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ reqOpDecSt l c' }}

end spec

end EtcdGrove
end Perennial
