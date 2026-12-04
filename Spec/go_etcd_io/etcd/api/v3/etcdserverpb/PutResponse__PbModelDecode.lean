/-
`(*etcdserverpb.PutResponse).PbModelDecode(b, depth)` (#37 S4.3): `b` decoded into a `PutResponse` being decoded
(`putRespDecSt`), merging, at every depth (`putRespDecodeD`: `false` at depth 0, a sub-message's record failing at
depth 1, `putRespDecodeInto` from 2 on). Lean-first.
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
abbrev PutResponse.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : PutRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ putRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', putRespDecSt l c' ∗
      ⌜match putRespDecodeD (uint.nat depth) c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
