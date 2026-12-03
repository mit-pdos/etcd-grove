/-
`(*mvccpb.KeyValue).PbModelSize(cached)` (#37 S4.1): as `PutRequest`'s frozen spec
(`PutRequest__PbModelSize.lean`), on a frozen `KeyValue` (`kvRoC`), with the witness `kvFresh`.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValue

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
abbrev mvccpb.KeyValue.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : KvC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ kvRoC (GF := GF) l c ∗
      (if fr then kvFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType mvccpb.KeyValue.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → kvSize c < 2 ^ 63 →
        sint.Z n = kvSize c⌝ ∗
      (⌜cached = false ∧ kvSize c < 2 ^ 63⌝ -∗ kvFresh l c) }}

end spec

end EtcdGrove
end Perennial
