/-
`newClient(cfg)` (`client/v3/client.go`; item 5): the client's construction. Lean-first (no Rocq
counterpart).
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

/-- `newClient(&cfg)` of a configuration `New` accepts (`clientCfgOk`: plain endpoints `eps`,
...), given the package's variables (no watch-server facts, D19f): the client (`isNewClient`:
connected to `eps`, the retry interceptor installed, its `KV` and `Watcher` over the connection)
with its configuration `cfg` (the `cfg` field, read-only; 2026-11-24, for `clientNoProxy`), or an
error (the dial's) and `nil`. -/
abbrev newClient.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (p : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (p ↦□ cfg ∗ clientCfgOk cfg eps ∗
      -- (the auth plan's C1, 2026-10-28) its credentials' tokens
      clientAuthPre cfg eps P) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.newClient)) (Val #p))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl eps V ∗ clientTokAt cl eps P ∗
        clientF cl go!"cfg" ↦□ cfg ∗ clientMaintenance cl eps cfg) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

/-- `newClient.spec` with the client's `KV` field owned (etcd-grove#100, `kvFieldO`): the same client once the
field is made read-only (`newClient.spec` follows, `kvFieldO_persist`). -/
abbrev newClient.specO : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (p : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (p ↦□ cfg ∗ clientCfgOk cfg eps ∗
      clientAuthPre cfg eps P) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.newClient)) (Val #p))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗
        kvFieldO cl eps iprop(isNewClient cl eps V ∗ clientTokAt cl eps P ∗ clientMaintenance cl eps cfg) ∗
        clientF cl go!"cfg" ↦□ cfg) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

/-- `newClient.specO` for a caller that asks for the fact `Authenticate` gives (#101 item 6, 2026-12-21; `newAuthFact`):
with `some F`, the client comes with `F`. -/
abbrev newClient.specF : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (p : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF) (Fo : _root_.Option (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (p ↦□ cfg ∗ clientCfgOk cfg eps ∗
      clientAuthPre cfg eps P ∗ newAuthFact cfg eps P Fo) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.newClient)) (Val #p))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗
        kvFieldO cl eps iprop(isNewClient cl eps V ∗ clientTokAt cl eps P ∗ clientMaintenance cl eps cfg) ∗
        clientF cl go!"cfg" ↦□ cfg ∗ tokFact Fo) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

/-- `newClient.specO` of a configuration with no logger (`clientCfgOkN`; #102 item 3, 2026-12-28): it makes its own. -/
abbrev newClient.specN : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    [ThreadBoundLe GF (2 ^ 30)] (p : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF), clientDebugOff (hG := hG) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (p ↦□ cfg ∗ clientCfgOkN cfg eps ∗
      clientAuthPre cfg eps P) }}
    (App (Val (@! go_etcd_io.etcd.client.v3.newClient)) (Val #p))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗
        kvFieldO cl eps iprop(isNewClient cl eps V ∗ clientTokAt cl eps P ∗ clientMaintenance cl eps cfg) ∗
        clientF cl go!"cfg" ↦□ cfg) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null ∧ ¬ clientNewTotal cfg eps⌝) }}

end spec

end EtcdGrove
end Perennial
