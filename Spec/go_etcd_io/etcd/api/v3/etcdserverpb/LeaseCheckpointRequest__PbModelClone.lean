/-
`(*etcdserverpb.LeaseCheckpointRequest).PbModelClone()` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Clone`): a frozen receiver merged into a new
`LeaseCheckpointRequest{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointRequest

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
abbrev LeaseCheckpointRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : LeaseCheckpointReqC),
  {{ (⌜l = null⌝ ∨ leaseCheckpointReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseCheckpointRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseCheckpointRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseCheckpointRequest.ty) #l'⌝ ∗
        leaseCheckpointReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
