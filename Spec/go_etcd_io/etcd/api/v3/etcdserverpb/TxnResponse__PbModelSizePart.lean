/-
Specifications of the generated `PbModelSize` (uncached, `proto.Size`'s call) on a partly filled read-only
`*TxnResponse` (`EtcdPb.txnRespPart`, `PbTxnResponsePart.lean`): it returns some number, the reply given back. The
value is a content of no codec type, so its size is not stated; a caller compares it (the server's warning of an
expensive read-only transaction logs it).

- `ResponseOp.PbModelSize.specPart`: on an element of it, answered or not.
- `RangeResponse.PbModelSize.specNil`: on a nil `*RangeResponse`, `0` (pbmodel_gen.go: `if m == nil { return 0 }`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponsePart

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
abbrev RangeResponse.PbModelSize.specNil : Prop :=
  {{ (True : IProp GF) }}
    (App (Val ((null : Loc) @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ RET #(W64 0); True }}

/-- See the file header. -/
abbrev ResponseOp.PbModelSize.specPart : Prop :=
  ∀ (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ respOpPart (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ (n : w64), RET #n; True }}

/-- See the file header. -/
abbrev TxnResponse.PbModelSize.specPart : Prop :=
  ∀ (l : Loc) (h : HdrC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnRespPart (GF := GF) l h }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ (n : w64), RET #n; txnRespPart l h }}

end spec

end EtcdGrove
end Perennial
