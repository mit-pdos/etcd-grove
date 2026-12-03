/-
`(*etcdserverpb.PutRequest).PbModelClone()` (#37 S4.1; `proto.Clone`): a nil receiver returned as is;
a frozen one (`putReqRoC`) merged into a new `PutRequest{}`, which then holds exactly its content, owned
(`putReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestDec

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
abbrev PutRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : PutReqC),
  {{ (⌜l = null⌝ ∨ putReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #l'⌝ ∗
        putReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
