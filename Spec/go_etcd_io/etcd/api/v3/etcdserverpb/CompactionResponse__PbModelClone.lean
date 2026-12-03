/-
`(*etcdserverpb.CompactionResponse).PbModelClone()` (#37 S4.3, by the S4.1 recipe; `proto.Clone`): a frozen receiver merged into a new
`CompactionResponse{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse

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
abbrev CompactionResponse.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : CompactRespC),
  {{ (⌜l = null⌝ ∨ compactRespRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.CompactionResponse.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.CompactionResponse.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.CompactionResponse.ty) #l'⌝ ∗
        compactRespOwnC l' c }}

end spec

end EtcdGrove
end Perennial
