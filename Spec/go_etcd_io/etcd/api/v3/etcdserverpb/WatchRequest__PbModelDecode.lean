/-
`(*etcdserverpb.WatchRequest).PbModelDecode(b, depth)` (#37 S4.3 batch G): `b` decoded into a `WatchRequest`
being decoded (`watchReqDecSt`), merging, its member at `depth - 1` (`watchReqDecodeD`): `false` at depth 0 or where it
errs. For the create member's filters and the input together shorter than `2^63` (`watchReqFLen`,
`WatchCreateRequest.PbModelDecode`'s premise). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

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
abbrev WatchRequest.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  watchReqFLen c + bs.length < 2 ^ 63 →
  {{ watchReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', watchReqDecSt l c' ∗
      ⌜match watchReqDecodeD (uint.nat depth) c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
