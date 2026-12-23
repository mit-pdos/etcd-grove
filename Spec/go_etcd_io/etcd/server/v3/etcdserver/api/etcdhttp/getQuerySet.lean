/-
`getQuerySet(r, query)` (`server/etcdserver/api/etcdhttp/health.go`): the set of the request's values of the
query parameter `query`, of a request with no query.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.net.http.Boundary
public import GooseLang.Ext.Fs.Specs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- Of a request the server handed a handler (`http.reqAt`: its URL has no query): a fresh empty set. -/
abbrev etcdhttp.getQuerySet.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (r : Loc) (R : http.HReq) (rd : GoInterface) (query : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ http.reqAt r R rd }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.getQuerySet)) (Val #r)) (Val #query))
  {{ (mp : Loc), RET #mp; mp ↦$ (∅ : GMap GoString Unit) }}

end spec

end EtcdGrove
end Perennial
