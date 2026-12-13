/-
(Lease timing S5, 2026-12-06, #90: written from `MemberRemoveRequest`'s file by renaming: the fork's new `LeasePrimaryRequest` has the same Go code, one `uint64` field numbered 1.)
`(*etcdserverpb.LeasePrimaryRequest).PbModelClone()` (#37 S4.3, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`leasePrimaryReqRoC`) merged into a new `LeasePrimaryRequest{}`, which then holds exactly its content, owned
(`leasePrimaryReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeasePrimaryRequest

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
abbrev LeasePrimaryRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : LeasePrimaryReqC),
  {{ (⌜l = null⌝ ∨ leasePrimaryReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeasePrimaryRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.LeasePrimaryRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.LeasePrimaryRequest.ty) #l'⌝ ∗
        leasePrimaryReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
