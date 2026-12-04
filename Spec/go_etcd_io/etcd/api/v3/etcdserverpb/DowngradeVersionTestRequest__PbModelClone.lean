/-
`(*etcdserverpb.DowngradeVersionTestRequest).PbModelClone()` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`downgradeVersionTestReqRoC`) merged into a new `DowngradeVersionTestRequest{}`, which then holds exactly its content, owned
(`downgradeVersionTestReqOwnC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeVersionTestRequest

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
abbrev DowngradeVersionTestRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeVersionTestReqC),
  {{ (⌜l = null⌝ ∨ downgradeVersionTestReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty) #l'⌝ ∗
        downgradeVersionTestReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
