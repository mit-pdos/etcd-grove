/-
`(*etcdserverpb.DowngradeRequest).PbModelClone()` (#37 S4.3 batch I, `AuthenticateRequest`'s with an enum; `proto.Clone`): a nil receiver returned as is;
a frozen one (`downgradeReqRoC`) merged into a new `DowngradeRequest{}`, which then holds exactly its content, owned
(`downgradeReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequest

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
abbrev DowngradeRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeReqC),
  {{ (⌜l = null⌝ ∨ downgradeReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.DowngradeRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.DowngradeRequest.ty) #l'⌝ ∗
        downgradeReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
