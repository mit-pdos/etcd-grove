/-
`(*membershippb.ClusterMemberAttrSetRequest).PbModelClone()` (#37 IRR step 1, as `AuthRoleGrantPermissionRequest`; `proto.Clone`): a frozen receiver merged into a new
`ClusterMemberAttrSetRequest{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterMemberAttrSetRequest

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
abbrev ClusterMemberAttrSetRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : ClusterMemberAttrSetReqC),
  {{ (⌜l = null⌝ ∨ clusterMemberAttrSetReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty) #l'⌝ ∗
        clusterMemberAttrSetReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
