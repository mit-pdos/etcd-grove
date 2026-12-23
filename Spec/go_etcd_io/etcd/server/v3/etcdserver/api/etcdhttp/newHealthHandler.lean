/-
`newHealthHandler(path, lg, hfunc)` (`server/etcdserver/api/etcdhttp/health.go`): the handler of a `/livez` or
`/readyz` endpoint.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthDefs
public import GooseLang.Ext.Fs.Specs
public import Spec.go_uber_org.zap.Defs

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

/-- Of a health function `hf` (`healthFnOk`, of the outcome facts `G γk` of a request's ticket `γk`), a non-nil function that handles any request
the mux routes to the exact pattern `pat`, on an address whose protocol admits the answers there (`healthProtoOk`),
each request borrowing `Rs`: `405` to another method than `GET`, else `200` with `G γk true` or `503` with `G γk false`,
as `hf` says. The function may read the store, which relies on the backend never being closed while requests are
served: the resource that says so is in `Rs` (`healthFnOk`). `path` is only logged. -/
abbrev etcdhttp.newHealthHandler.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (G : GName → Bool → IProp GF) (path pat : GoString) (lg : Loc)
    (hf : GoFunc),
  pat.getLast? ≠ some (W8 47) → etcdhttp.healthProtoOk (H.proto a) pat G →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ etcdhttp.healthFnOk Rs G hf }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newHealthHandler)) (Val #path)) (Val #lg)) (Val #hf))
  {{ (f : GoFunc), RET #f; ⌜f ≠ func.nil⌝ ∗
      □ ∀ pats : List GoString, http.handlerFnFor H a Rs pats pat f }}

end spec

end EtcdGrove
end Perennial
