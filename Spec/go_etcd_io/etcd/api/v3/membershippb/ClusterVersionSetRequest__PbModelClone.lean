/-
`(*membershippb.ClusterVersionSetRequest).PbModelClone()` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`clusterVersionSetReqRoC`) merged into a new `ClusterVersionSetRequest{}`, which then holds exactly its content, owned
(`clusterVersionSetReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterVersionSetRequest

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
abbrev ClusterVersionSetRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : ClusterVersionSetReqC),
  {{ (⌜l = null⌝ ∨ clusterVersionSetReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterVersionSetRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType membershippb.ClusterVersionSetRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType membershippb.ClusterVersionSetRequest.ty) #l'⌝ ∗
        clusterVersionSetReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
