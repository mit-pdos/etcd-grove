/-
`(*etcdserverpb.ResponseHeader).PbModelSize(cached)` (#37 S4.1): as `PutRequest`'s frozen spec
(`PutRequest__PbModelSize.lean`), on a frozen `ResponseHeader` (`hdrRoC`), with the witness `hdrFresh`.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderLent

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

/-- **On a lent header** (`hdrLent`: the ids at `dqI`, `Revision` at `dqR`, not frozen; #81 s8r, W-b,
coordinator-E #81 7430111726): the uncached call (`proto.Size`'s) returns the size when it fits an
`int`, the header given back. It stores the size cache without setting its flag
(`pbCacheSt_store_lent`), so it gives no `hdrFresh`. -/
abbrev ResponseHeader.PbModelSize.specLent : Prop :=
  ∀ (l : Loc) (c : HdrC) (dqI dqR : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hdrLent (GF := GF) l dqI dqR c }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseHeader.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ (n : w64), RET #n; ⌜hdrSize c < 2 ^ 63 → sint.Z n = hdrSize c⌝ ∗ hdrLent l dqI dqR c }}

end spec

end EtcdGrove
end Perennial
