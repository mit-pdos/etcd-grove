/-
`(*etcdserverpb.DowngradeInfo).PbModelClone()` (#37 S4.3 batch I, `DowngradeRequest`'s with a `bool` for its enum; `proto.Clone`): a nil receiver returned as is;
a frozen one (`downgradeInfoRoC`) merged into a new `DowngradeInfo{}`, which then holds exactly its content, owned
(`downgradeInfoOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfo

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
abbrev DowngradeInfo.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeInfoC),
  {{ (⌜l = null⌝ ∨ downgradeInfoRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeInfo.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.DowngradeInfo.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.DowngradeInfo.ty) #l'⌝ ∗
        downgradeInfoOwnC l' c }}

end spec

end EtcdGrove
end Perennial
