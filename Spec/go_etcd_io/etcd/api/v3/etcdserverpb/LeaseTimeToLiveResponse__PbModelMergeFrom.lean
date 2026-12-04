/-
`(*etcdserverpb.LeaseTimeToLiveResponse).PbModelMergeFrom(src)` (#37 S4.3 batch F, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`LeaseTimeToLiveResponse` being decoded (`leaseTTLRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`; each key copied, frozen and appended). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse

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
abbrev LeaseTimeToLiveResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseTTLRespC) (src : Loc) (cs : LeaseTTLRespC),
  {{ leaseTTLRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseTTLRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseTimeToLiveResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseTTLRespDecSt l (if src = null then c else leaseTTLRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
