/-
`etcdserverpb.DeleteRangeResponse.GetDeleted()` (`api/etcdserverpb/rpc.pb.go`; etcd#21401, pr-nocrash follow-up 3: the log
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

/-- `p.GetDeleted()` on a `*DeleteRangeResponse` that is nil (`0`) or whose `Deleted` field is read-only: some
`int64`. -/
abbrev DeleteRangeResponse.GetDeleted.spec : Prop :=
  ∀ (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (⌜p = null⌝ ∨ ∃ v : w64, structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" p ↦□ v) }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"GetDeleted")) (Val #()))
  {{ (n : w64), RET #n; True }}

end spec

end EtcdGrove
end Perennial
