/-
`(*leasepb.LeaseInternalResponse).PbModelClone()` (#37 S4.3 batch F, by the S4.1 recipe; `proto.Clone`): a frozen receiver merged into a new
`LeaseInternalResponse{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file ttlResp. -/
abbrev LeaseInternalResponse.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : LeaseIntRespC),
  {{ (⌜l = null⌝ ∨ leaseIntRespRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalResponse.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType leasepb.LeaseInternalResponse.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType leasepb.LeaseInternalResponse.ty) #l'⌝ ∗
        leaseIntRespOwnC l' c }}

end spec

end EtcdGrove
end Perennial
