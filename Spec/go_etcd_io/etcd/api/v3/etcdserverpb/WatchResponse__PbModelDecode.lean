/-
`(*etcdserverpb.WatchResponse).PbModelDecode(b, depth)` (#37 S4.3 batch G): `b` decoded into a `WatchResponse` being
decoded (`watchRespDecSt`), merging (`watchRespDecodeInto`), at `depth ≥ 3` (an event is decoded at `depth - 1`, and
`Event`'s decoder takes `2 ≤ depth`; `proto.Unmarshal`'s 10000 meets it). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponse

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
abbrev WatchResponse.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : WatchRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  3 ≤ uint.nat depth →
  {{ watchRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', watchRespDecSt l c' ∗
      ⌜match watchRespDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
