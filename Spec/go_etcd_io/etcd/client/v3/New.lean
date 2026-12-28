/-
`clientv3.New(cfg)` (`client/v3/client.go`; item 5, client construction): a client connected to
the configured endpoint. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.NewTotal
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Perennial.ProgramLogic.Bounds
public import Spec.go_etcd_io.etcd.client.v3.ClientLogLevel
public import Proof.go_etcd_io.etcd.client.v3.InvMaintenance

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`clientv3.New(cfg)`** of a configuration of plain endpoints `eps` (at least one; one until
2026-10-21, `notes/decisions.md` D27) with no TLS, no
token, no dial options (but `grpc.WithNoProxy()`'s, `noProxyOptsAt`), keepalive, auto-sync or version check of the caller's, a logger
of the caller's (`clientCfgOk`), given the package's variables (`clientNewVars`, from its facts):
the client (`isNewClient`: connected to `eps` with the retry interceptor installed, `clientKVAt`;
its `KV` a `kvObjAt`, what `client_*_end_to_end` take; its `Watcher` a watcher over the
connection, at the caller's watch environment `V`) whose KV calls carry no credentials' token or
one meeting `P` (`clientTokAt`; the auth plan's C1, 2026-10-28: with a user name and a password,
`Authenticate`'s reply to them meets `P`, `clientAuthPre`), or an error (the dial's) and `nil`. No fact
about the watch server (D19f): constructing the watcher only allocates it, so a client that never
watches needs none; `isNewClient_watcher` adds `watchAddrFacts V` (with `eps = [V.addr]`: a watch is
a stream, to one address) before the first `Watch`. The client's `cfg` field holds `cfg`, read-only
(2026-11-24: what `clientNoProxy` reads, `notes/putget-dist-plan.md` §12). -/
abbrev clientv3.New.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (clientCfgOk cfg eps ∗
      -- (the auth plan's C1, 2026-10-28) its credentials' tokens
      clientAuthPre cfg eps P) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.New)) (Val #cfg))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl eps V ∗ clientTokAt cl eps P ∗
        clientF cl go!"cfg" ↦□ cfg) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

/-- Also retain the Maintenance client constructed by newClient. -/
abbrev clientv3.New.maintSpec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (clientCfgOk cfg eps ∗
      -- (the auth plan's C1, 2026-10-28) its credentials' tokens
      clientAuthPre cfg eps P) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.New)) (Val #cfg))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl eps V ∗ clientTokAt cl eps P ∗
        clientF cl go!"cfg" ↦□ cfg ∗ clientMaintenance cl eps cfg) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

/-- `New.maintSpec` with the client's `KV` field owned (etcd-grove#100, `kvFieldO`). -/
abbrev clientv3.New.specO : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (clientCfgOk cfg eps ∗
      clientAuthPre cfg eps P) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.New)) (Val #cfg))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗
        kvFieldO cl eps iprop(isNewClient cl eps V ∗ clientTokAt cl eps P ∗ clientMaintenance cl eps cfg) ∗
        clientF cl go!"cfg" ↦□ cfg) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

/-- **`clientv3.New(cfg)` of a user name and a password says what `Authenticate` answered** (#101 item 6, the old-password
check, 2026-12-21): `New.maintSpec`, and on success the fact `F` that `Authenticate` gives for these credentials
(`authTokRegF`: with a token, and with `ErrAuthNotEnabled`, the only error `getToken` turns into success). So a client is
never built on credentials every member refuses. -/
abbrev clientv3.New.specF : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF) (F : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (clientCfgOk cfg eps ∗
      clientAuthPre cfg eps P ∗ ⌜cfg.Username' ≠ [] ∧ cfg.Password' ≠ []⌝ ∗
      authTokRegF eps cfg.Username' cfg.Password' P F) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.New)) (Val #cfg))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl eps V ∗ clientTokAt cl eps P ∗
        clientF cl go!"cfg" ↦□ cfg ∗ clientMaintenance cl eps cfg ∗ □ F) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

/-- **`clientv3.New(cfg)` of a configuration with no logger** (`clientCfgOkN`: `Logger` and `LogConfig` nil, what
`NewClientConfig` returns; #102 item 3, 2026-12-28): `New.spec`'s client. It makes its own logger, at the level that
`ETCD_CLIENT_DEBUG` gives (`clientDebugOff`: unset, empty or `true`). It does not fail without credentials at
endpoints that `url.Parse` takes (`clientNewTotal`). -/
abbrev clientv3.New.specN : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    [ThreadBoundLe GF (2 ^ 30)] (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF), clientDebugOff (hG := hG) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (clientCfgOkN cfg eps ∗
      clientAuthPre cfg eps P) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.New)) (Val #cfg))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl eps V ∗ clientTokAt cl eps P ∗
        clientF cl go!"cfg" ↦□ cfg) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null ∧ ¬ clientNewTotal cfg eps⌝) }}

end spec

end EtcdGrove
end Perennial
