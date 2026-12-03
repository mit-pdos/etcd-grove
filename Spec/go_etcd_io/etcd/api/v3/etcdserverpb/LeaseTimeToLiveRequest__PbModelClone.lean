/-
`(*etcdserverpb.LeaseTimeToLiveRequest).PbModelClone()` (#37 S4.3 batch B, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`leaseTTLReqRoC`) merged into a new `LeaseTimeToLiveRequest{}`, which then holds exactly its content, owned
(`leaseTTLReqOwnC`). Lean-first.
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
abbrev LeaseTimeToLiveRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : LeaseTTLReqC),
  {{ (⌜l = null⌝ ∨ leaseTTLReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseTimeToLiveRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseTimeToLiveRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseTimeToLiveRequest.ty) #l'⌝ ∗
        leaseTTLReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
