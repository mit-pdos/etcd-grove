/-
`s.Authenticate(ctx, r)` (`v3_server.go`): the read index (`s.read.LinearizableReadNotify`), then,
until the auth store's revision is the one the password was checked at, `CheckPassword(r.Name,
r.Password)`, `GenTokenPrefix()` and `raftRequest` on `&pb.InternalRaftRequest{Authenticate:
&pb.InternalAuthenticateRequest{Name: r.Name, SimpleToken: st}}`. Prefix generation can return
`ErrAuthFailed` before the proposal. The deferred password reset also runs on this path.
Lean-first (no Rocq counterpart); C1's A4 (2026-10-31, `notes/c1-plan.md`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqSize
public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthnStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LoginFloor
public import Proof.context.LibKeys
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponse

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.Authenticate(ctx, r)` with auth on at the names `γa`**, for the request `r` (not nil) with
the user name `name` (read-only) and its password owned (the `defer` writes it), the server's auth
store `ast` (its `authStore` field, read-only) whose `Authenticate` side meets `authnStoreOk` at
the server's reader resource `E.RD`; with the server's views in the mode `on` (`isServerReqM`,
`isServerReadM`), an id per round of the retry loop (`□ |==> idCred`), a certificate of the index
log, and the run's reader slots (of `s.leadTimeMu`, `s.lgMu`, the read loop's lock, and `E.RD`),
which come back. The password field owned, cleared on success; the error one the gRPC layer can
take (`applyErrIs`); on `nil` an `*AuthenticateResponse`, frozen (`EtcdPb.authenticateRespRoC`: its
`Header`, the header's fields and its `Token` read-only, both levels' hidden cells in protobuf's
invariant; no unknown fields: the backend wrote its last field, and the handler sends it as it is),
whose token was issued to `name` (`auth.tokIssued`) at a positive index (`auth.tokIdxPos`: `<prefix>.<index>`, index ≥ 1;
#84 part 2 authnPos A′, 2026-12-08). The premise `E.authMode = .on γa` is a scope restriction, not one the code
needs (with auth off `CheckPassword` returns `ErrAuthNotEnabled`): the store's contract
`authnStoreOk` is had only with auth on (`notes/decisions.md`, "C1's A4"). (#84 part 2 (a2), 2026-12-06)
On success, the password was checked by the store with auth on (`auth.passwordChecked … nil`, the last
round's `CheckPassword`); on an error, `ErrAuthNotEnabled` only with auth off at some recorded state
(`auth.notEnabled`: `CheckPassword`'s, the apply's; the read index's and the proposal's are never it);
(S2) and which error (`authnErrIs`: the read index's, an auth error variable's, the proposal's).
(#101 item 6, 2026-12-21) For a caller's read-index bound `c`, on success and on `ErrAuthNotEnabled` the login was
good (`auth.loginOk`) at a state no older than the committed log through `c` left (`loginFloorIf`): the read
index comes before the check.
(Landing B1 of #91, 2026-12-23) The request's encoding is below `EtcdPb.reqSizeMax`, a real restriction on in-process
callers, whose docstring says what it excludes (no request that arrives through gRPC). -/
abbrev EtcdServer.Authenticate.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γa : auth.AuthNames)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ast : GoInterfaceOk)
    (r : Loc) (name pw : GoString) (F : mvcc.Log) (c : w64),
  E.authMode = .on γa →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM true s E ρ ∗ isServerReadM true s E γr ∗
      structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗
      authnStoreOk E.authMode (GoInterface.ok ast) E.RD ∗
      □ (|==> idCred ρ.ids 1) ∗ committedAtLeast γr c ∗ srvApi.kvLogLb E.γs F ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗ trace.spanCtxOk ctx ∗
      context.startTimeOk ctx ∗
      ⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthenticateRequest go!"Name" r ↦□ name ∗
      structFieldRef etcdserverpb.AuthenticateRequest go!"Password" r ↦ pw ∗
      srvLeadTimeReader s ∗ srvLgReader s ∗ srvReadReader s γr ∗ E.RD ∗
      ⌜EtcdPb.authenticateReqSize ⟨name, pw, []⟩ < EtcdPb.reqSizeMax⌝ }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Authenticate"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      srvLeadTimeReader s ∗ srvLgReader s ∗ srvReadReader s γr ∗ E.RD ∗
      (∃ pw' : GoString, structFieldRef etcdserverpb.AuthenticateRequest go!"Password" r ↦ pw' ∗
        ⌜err = GoInterface.nil → pw' = []⌝) ∗
      applyErrIs err ∗ loginFloorIf (.on γa) γr c name pw err ∗
      ((⌜err = GoInterface.nil⌝ ∗ (∃ c : EtcdPb.AuthenticateRespC,
          EtcdPb.authenticateRespRoC resp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name ∗
          ⌜auth.tokIdxPos c.token⌝) ∗
          ∃ rev : w64, auth.passwordChecked (.on γa) name rev GoInterface.nil) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ auth.notEnabled (.on γa) err ∗ authnErrIs err)) }}

end spec

end EtcdGrove
end Perennial
