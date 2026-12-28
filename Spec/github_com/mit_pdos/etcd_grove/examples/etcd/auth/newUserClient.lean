/-
`newUserClient(addr, name, pw, lg)` (`examples/lib/authwork/authkv.go`; `notes/authkv-main-plan.md`, S3):
a client of the address `addr` (authkv's client address, or auth3's first member's: `Run`'s, since
the auth3 Scope's Q6) that authenticates as `name` with the password `pw`. Lean-first (no Rocq counterpart).

**The triple:** `clientv3.New.spec`'s at the configuration `newUserClient` builds (etcdctl's
timeouts, as `etcdstart.NewClient`'s, and the user name and password): given `Authenticate`
registered at the address with a reply to `(name, pw)` meeting `P` (`authTokReg`; with auth on,
`P` is `auth.tokIssued γa · name`), a new client (`isNewClient`) whose KV calls carry a token
meeting `P` or the context's own (`clientTokAt`; `clientTokAt_user` gives `userClientAt`), or an
error and `nil`. The address is a plain `host:port` (`plainEndpoint`, `New`'s) and a numeric
loopback literal, which grpc never proxies (`netAddrLit`; #102, 2026-12-25); the name and password fit in a gRPC message (`strsSizeOk`, `New`'s premise for the
`Authenticate` it sends; invoke-size).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.New
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_auth

open Iris Iris.BI client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.auth.Assumptions]

/-- See the file header. -/
abbrev newUserClient.spec : Prop :=
  ∀ (addr name pw : GoString) (lg : Loc) (V : WEnv GF) (P : GoString → IProp GF),
  plainEndpoint addr ∧ netAddrLit addr = true → threadBound GF ≤ 2 ^ 30 → strsSizeOk [name, pw] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.auth ∗ levelTok 0 ∗ (-- (sweep repairs 1, R1-2) the logger a zap logger (until then `lg ≠ null`)
      zapLoggerOk lg ∗
      client.ctxErrClientAll ∗ authTokReg [addr] name pw P) }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.auth.newUserClient))
      (Val #addr)) (Val #name)) (Val #pw)) (Val #lg))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl [addr] V ∗
        clientTokAt cl [addr] P) ∨
      ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

end spec

end etcd_auth
end EtcdGrove
end Perennial
