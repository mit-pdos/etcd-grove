/-
What `clientv3.NewClientConfig` (`client/v3/config.go`) reads and returns (#102 item 3, discovery, 2026-12-28), and why
the configuration it returns is one `clientv3.New` takes (`clientConfigOf_ok`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `SecureConfig` that asks for no TLS**: nil, or no certificate, key, CA or server name, `InsecureTransport` set and
`InsecureSkipVerify` not. For any other one `newTLSConfig` returns a `*tls.Config`, whose type is not translated. -/
def noTLSAt (s : Loc) (dq : DFrac) : IProp GF :=
  iprop(⌜s = null⌝ ∨ ∃ v : go_etcd_io.etcd.client.v3.SecureConfig, s ↦{dq} v ∗
    ⌜v.Cert' = go!"" ∧ v.Key' = go!"" ∧ v.Cacert' = go!"" ∧ v.ServerName' = go!"" ∧
      v.InsecureTransport' = true ∧ v.InsecureSkipVerify' = false⌝)

/-- The credentials `au` of a `*AuthConfig`: a nil one has none. -/
def authConfigAt (a : Loc) (dq : DFrac) (au : go_etcd_io.etcd.client.v3.AuthConfig) : IProp GF :=
  iprop((⌜a = null ∧ au = ⟨go!"", go!"", go!""⟩⌝) ∨ a ↦{dq} au)

/-- The `Config` that `NewClientConfig` makes of a specification without TLS: its endpoints, timeouts, message sizes and
credentials; every other field is zero. In particular its logger is nil. `RequestTimeout` is not used. -/
def clientConfigOf (cs : go_etcd_io.etcd.client.v3.ConfigSpec) (au : go_etcd_io.etcd.client.v3.AuthConfig) :
    go_etcd_io.etcd.client.v3.Config :=
  { (zeroValDef : go_etcd_io.etcd.client.v3.Config) with
    Endpoints' := cs.Endpoints', DialTimeout' := cs.DialTimeout', DialKeepAliveTime' := cs.KeepAliveTime',
    DialKeepAliveTimeout' := cs.KeepAliveTimeout', MaxCallSendMsgSize' := cs.MaxCallSendMsgSize',
    MaxCallRecvMsgSize' := cs.MaxCallRecvMsgSize', Username' := au.Username', Password' := au.Password',
    Token' := au.Token' }

/-- `clientCfgOk` but what it says of the logger. -/
def clientCfgOkRest (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) : IProp GF :=
  iprop(cfg.Endpoints' ↦*□ eps ∗ (∃ n : Nat, noProxyOptsAt cfg.DialOptions' n ∗ clientDirect n eps) ∗
    ⌜plainEndpoints eps ∧ cfg.TLS' = null ∧
      cfg.Token' = [] ∧ cfg.Context' = GoInterface.nil ∧
      sint.Z cfg.MaxCallSendMsgSize' ≤ 0 ∧ sint.Z cfg.MaxCallRecvMsgSize' ≤ 0 ∧
      cfg.RejectOldCluster' = false ∧
      cfg.AutoSyncInterval' = W64 0⌝ ∗ tracingOff)

instance clientCfgOkRest_persistent (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) :
    Persistent (clientCfgOkRest (GF := GF) cfg eps) := by
  unfold clientCfgOkRest; infer_instance

theorem clientCfgOk_rest (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) :
    clientCfgOk (GF := GF) cfg eps ⊢ clientCfgOkRest cfg eps ∗ zapLoggerOrNil cfg.Logger' ∗ ⌜cfg.Logger' ≠ null⌝ := by
  unfold clientCfgOk clientCfgOkRest
  iintro ⟨#H1, #H2, %H3, #H4, #H5⟩
  ihave %Hn := zapLoggerOk_ne_null _ $$ H4
  iframe H1 H2 H5
  isplitr
  · ipureintro; exact H3
  isplitl []
  · iapply zapLoggerOk_orNil; iexact H4
  · ipureintro; exact Hn

/-- **`New`'s configuration premise when the caller gives no logger** (persistent): `clientCfgOk`, with `Logger` and
`LogConfig` nil. `newClient` then makes its own logger. -/
def clientCfgOkN (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) : IProp GF :=
  iprop(clientCfgOkRest cfg eps ∗ ⌜cfg.Logger' = null ∧ cfg.LogConfig' = null⌝)

instance clientCfgOkN_persistent (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) :
    Persistent (clientCfgOkN (GF := GF) cfg eps) := by
  unfold clientCfgOkN; infer_instance

/-- **`New` takes what `NewClientConfig` returns** for plain endpoints, no token and the default message sizes, if the
client does not go through a proxy (`clientDirect` at no `WithNoProxy()`: a loopback endpoint, or no proxy in the
environment) and grpc's tracing is off. -/
theorem clientConfigOf_ok (cs : go_etcd_io.etcd.client.v3.ConfigSpec) (au : go_etcd_io.etcd.client.v3.AuthConfig)
    (eps : List GoString) (hp : plainEndpoints eps) (ht : au.Token' = [])
    (hs : sint.Z cs.MaxCallSendMsgSize' ≤ 0) (hr : sint.Z cs.MaxCallRecvMsgSize' ≤ 0) :
    cs.Endpoints' ↦*□ eps ∗ clientDirect 0 eps ∗ tracingOff ⊢ clientCfgOkN (GF := GF) (clientConfigOf cs au) eps := by
  unfold clientCfgOkN clientCfgOkRest clientConfigOf
  iintro ⟨#He, #Hd, #Ht⟩
  simp only
  iframe He Ht
  isplitl []
  · isplitl []
    · iexists 0
      iframe Hd
      iapply noProxyOptsAt_nil
    · ipureintro
      exact ⟨hp, rfl, ht, rfl, hs, hr, rfl, rfl⟩
  · ipureintro; exact ⟨rfl, rfl⟩

/-- With no user name, the configuration needs nothing of `Authenticate`. -/
theorem clientConfigOf_anon [package_sem : go_etcd_io.etcd.client.v3.Assumptions] (cs : go_etcd_io.etcd.client.v3.ConfigSpec) (au : go_etcd_io.etcd.client.v3.AuthConfig)
    (eps : List GoString) (P : GoString → IProp GF) (h : au.Username' = go!"") :
    ⊢ clientAuthPre (GF := GF) (clientConfigOf cs au) eps P :=
  clientAuthPre_anon _ _ _ h

end defs

end EtcdGrove
end Perennial
