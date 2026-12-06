/-
`Cache.serverRevision(ctx)` (`cache/cache.go`). Lean-first (no Rocq counterpart); see
`InvCache.lean` and `InvEtcd.lean`.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.InvCache

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.cache.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- `c.serverRevision(ctx)`: a count-only, limit-1 `Get` of the prefix (`"/"` for the root cache)
through `c.kv` (`isEtcdKV`): etcd's revision `r` at the response, a revision at which etcd had a
state, at least any revision `r1` etcd was known to have reached at the call (`etcdReached r1`;
`0` is free: the get is linearizable), or `0` and the client's (non-nil) error. -/
abbrev Cache.serverRevision.spec : Prop :=
  ∀ (c : Loc) (cf : CacheFields) (γr : ReadyNames) (γd : DemuxNames) (cap : Nat)
    (ctx : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) (r1 : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.cache.v3 ∗ levelTok 0 ∗ (isCacheFields c cf γr γd cap ∗ context.isContext ctx s ∗
      metadata.outgoingCtxOkC ctx ∗ etcdReached r1) }}
    (App (Val (c @!! go.GoType.PointerType Cache.ty @!! go!"serverRevision")) (Val #(GoInterface.ok ctx)))
  {{ (r : w64) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ etcdHasState r cf.pfx ∗ ⌜sint.Z r1 ≤ sint.Z r⌝) ∨
      ⌜err ≠ GoInterface.nil ∧ r = W64 0⌝) }}

end spec

end EtcdGrove
end Perennial
