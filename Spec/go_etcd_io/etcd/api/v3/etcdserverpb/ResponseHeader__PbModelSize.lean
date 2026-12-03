/-
`(*etcdserverpb.ResponseHeader).PbModelSize(cached)` (#37 S4.1): as `PutRequest`'s frozen spec
(`PutRequest__PbModelSize.lean`), on a frozen `ResponseHeader` (`hdrRoC`), with the witness `hdrFresh`.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader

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
abbrev ResponseHeader.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : HdrC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hdrRoC (GF := GF) l c ∗
      (if fr then hdrFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseHeader.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → hdrSize c < 2 ^ 63 →
        sint.Z n = hdrSize c⌝ ∗
      (⌜cached = false ∧ hdrSize c < 2 ^ 63⌝ -∗ hdrFresh l c) }}

end spec

end EtcdGrove
end Perennial
