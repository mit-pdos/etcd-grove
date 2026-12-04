/-
`(*etcdserverpb.LeaseCheckpoint).PbModelMergeFrom(src)` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `LeaseCheckpoint` being decoded (`leaseCheckpointDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`leaseCheckpointMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpoint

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
abbrev LeaseCheckpoint.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseCheckpointC) (src : Loc) (cs : LeaseCheckpointC),
  {{ leaseCheckpointDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseCheckpointRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseCheckpoint.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseCheckpointDecSt l (if src = null then c else leaseCheckpointMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
