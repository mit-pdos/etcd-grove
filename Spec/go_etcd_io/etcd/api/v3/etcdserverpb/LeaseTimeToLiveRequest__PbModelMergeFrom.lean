/-
`(*etcdserverpb.LeaseTimeToLiveRequest).PbModelMergeFrom(src)` (#37 S4.3 batch B, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `LeaseTimeToLiveRequest` being decoded (`leaseTTLReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`leaseTTLReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequest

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
abbrev LeaseTimeToLiveRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseTTLReqC) (src : Loc) (cs : LeaseTTLReqC),
  {{ leaseTTLReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseTTLReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseTimeToLiveRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseTTLReqDecSt l (if src = null then c else leaseTTLReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
