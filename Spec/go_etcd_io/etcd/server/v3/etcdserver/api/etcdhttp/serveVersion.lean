/-
`serveVersion(w, r, clusterV, storageV)` (`server/etcdserver/api/etcdhttp/version.go:49-65`; #85,
2026-12-04): the `/version` handler's body, on a request to `/version` of an address whose protocol
admits its answers (`verProtoOk`). Not a `GET`: `405` (`allowMethod`). Else `Content-Type:
application/json`, and a `200` of (a prefix of, as `Write` may write less) the JSON of
`Versions{version.Version, clusterV, storageV}` (`json.Marshal(&vs)` does not fail: its `panic` branch
is unreachable). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.VersionDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- See the file header. -/
abbrev etcdhttp.serveVersion.spec : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName)
    (rd : GoInterface) (cv sv : GoString),
  etcdhttp.verProtoOk (H.proto a) → R.path = etcdhttp.verPath →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      http.reqAt r R rd ∗ http.respWriter H (GoInterface.ok wi) a R γk none [] ∗
      http.respHdrs (GoInterface.ok wi) [] }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion))
      (Val #(GoInterface.ok wi))) (Val #r)) (Val #cv)) (Val #sv))
  {{ RET #();
      (⌜R.meth ≠ go!"GET"⌝ ∗ ∃ w, http.respWriter H (GoInterface.ok wi) a R γk (some (W64 405)) w) ∨
      (⌜R.meth = go!"GET"⌝ ∗ ∃ k : Nat, http.respWriter H (GoInterface.ok wi) a R γk (some (W64 200))
        ((version.versionsJson (etcdhttp.versionsOf cv sv)).take k)) }}

end spec

end EtcdGrove
end Perennial
