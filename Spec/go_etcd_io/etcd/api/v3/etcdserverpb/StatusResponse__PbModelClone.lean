/-
`(*etcdserverpb.StatusResponse).PbModelClone()` (#37 S4.3 batch I, 2026-12-04, pb37-h-s43r, `MemberAddResponse`'s spec with its second sub-message a `DowngradeInfo` and its repeated `Member` replaced by value fields, `PbStatusResponse.lean`; `proto.Clone`): a frozen receiver merged into a new
`StatusResponse{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse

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
abbrev StatusResponse.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : StatusRespC),
  {{ (⌜l = null⌝ ∨ statusRespRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.StatusResponse.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.StatusResponse.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.StatusResponse.ty) #l'⌝ ∗
        statusRespOwnC l' c }}

end spec

end EtcdGrove
end Perennial
