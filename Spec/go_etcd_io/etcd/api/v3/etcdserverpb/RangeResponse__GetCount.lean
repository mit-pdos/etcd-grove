/-
`etcdserverpb.RangeResponse.GetCount()` (`api/etcdserverpb/rpc.pb.go`; etcd#21401, pr-nocrash follow-up 3: the log
interceptor's `logUnaryResponseStats`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `p.GetCount()` on a `*RangeResponse` that is nil (`0`) or whose `Count` field is read-only: some
`int64`. -/
abbrev RangeResponse.GetCount.spec : Prop :=
  ∀ (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (⌜p = null⌝ ∨ ∃ v : w64, structFieldRef etcdserverpb.RangeResponse go!"Count" p ↦□ v) }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"GetCount")) (Val #()))
  {{ (n : w64), RET #n; True }}

end spec

end EtcdGrove
end Perennial
