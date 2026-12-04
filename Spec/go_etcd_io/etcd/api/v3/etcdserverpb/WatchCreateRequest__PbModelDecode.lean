/-
`(*etcdserverpb.WatchCreateRequest).PbModelDecode(b, depth)` (#37 S4.3 batch G, by the S4.1 recipe): `b` decoded into a `WatchCreateRequest` being
decoded (`watchCreateReqDecSt`), merging (`watchCreateReqDecodeInto`); `false` at depth 0 or where it errs. Lean-first. For filters and input together shorter than `2^63` (`PbModelDecodeField`'s premise).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCreateRequest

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
abbrev WatchCreateRequest.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : WatchCreateReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  watchCreateReqFLen c + bs.length < 2 ^ 63 →
  {{ watchCreateReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchCreateRequest.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', watchCreateReqDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match watchCreateReqDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
