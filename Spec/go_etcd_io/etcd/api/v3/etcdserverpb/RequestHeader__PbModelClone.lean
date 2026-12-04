/-
`(*etcdserverpb.RequestHeader).PbModelClone()` (#37 IRR step 1, `DowngradeRequest`'s with its enum a `uint64` and a `uint64` field 3; `proto.Clone`): a nil receiver returned as is;
a frozen one (`reqHeaderRoC`) merged into a new `RequestHeader{}`, which then holds exactly its content, owned
(`reqHeaderOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeader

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
abbrev RequestHeader.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : ReqHeaderC),
  {{ (⌜l = null⌝ ∨ reqHeaderRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestHeader.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestHeader.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestHeader.ty) #l'⌝ ∗
        reqHeaderOwnC l' c }}

end spec

end EtcdGrove
end Perennial
