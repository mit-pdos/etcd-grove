/-
`(*etcdserverpb.PutResponse).PbModelDecodeField(b, num, typ, depth)` (#37 S4.3): one record's value decoded into a
`PutResponse` being decoded, at a non-zero depth (`putRespStepD (depth - 1)`: a sub-message's bytes decoded into it,
allocated empty if nil, by its `PbModelDecode` at `depth - 1`, which fails at 0). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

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
abbrev PutResponse.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : PutRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 1 ≤ uint.nat depth →
  {{ putRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutResponse.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match putRespStepD (uint.nat depth - 1) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', putRespDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ putRespDecSt l c' }}

end spec

end EtcdGrove
end Perennial
