/-
`s.doSerialize(ctx, chk, get)` (`v3_server.go`): the auth check, then the read, then the stale-token check.
Lean-first (no Rocq counterpart); the request path's unit 3b (2026-10-12).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthClass
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthWhy
public import Proof.context.LibKeys

@[expose] public section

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

/-- **`s.doSerialize(ctx, chk, get)`** at a context, with the permission check `chk` (a triple:
on any auth info, an error the gRPC layer can take) and the read `get` (`{G} get() {Q gerr}`, its error `gerr`): the
request's auth info (`AuthInfoFromCtx`, or an empty one), `chk` of it, `get()`, then the
token's revision against the auth store's (`ErrAuthOldRevision`). Success: `get` ran (`Q`);
failure: an error the gRPC layer can take, and `get` ran or not (`G ∨ Q`). (k8s etcd3 7c-2 part 2,
S3a: `chk`'s and `doSerialize`'s errors are `authApplyErrIs`, `nil` or one of the auth package's
error variables, so that the gRPC layer's description of them is known.) 2026-10-14 (unit A2):
the auth store's reader resource `E.RD`, which `AuthInfoFromCtx` and `chk` take and give back.
2026-10-23 (auth plan A1): `C info`, what a passed `chk` establishes of the auth info it saw (the
permission class of the request's keys, `apply.rangeClass`, `apply.txnClass`); success gives it
of some auth info (the context's, or the empty one).

**In the environment's auth mode** (the auth-mode merge's step 5, 2026-10-29: one spec,
the mode `E.authOn`; the mode-off form, `specOff`, is a
corollary in `ModeSpecs.lean`). The mode views (the auth plan's E3s, 2026-10-27): over the request and read
views in the mode (`isServerReqM on`, `isServerReadM on`; `spec` at `on = false`, by definition).
`doSerialize` reads only fields both modes share. With auth on (E3zb, 2026-10-28) the auth info
`chk` passed on is the caller's (`infoBoundM`: the empty one, or bound to the context's token),
given `AuthInfoFromCtx`'s binding with auth on (`AuthInfoFromCtx.spec`).

(auth-guard-completeness G4, 2026-11-14; `notes/auth-guard-scope.md`, §2.5) **Why it refused.** At a
lower bound `n` of the auth store's published index (`auth.authPubLbM`) with the store's checks at
such bounds (`srvAuthLb`, as `Range`'s), and with `chk`'s refusal `R info err` of the auth info it
was passed: on an error, with auth on, the request side's reasons (`AuthInfoFromCtx`'s, `reqSideWhy`),
`chk`'s refusal of the auth info the request side gave (`infoWhy`: the anonymous one, or one bound to
the request), or the revision re-check's (`oldRevWhy`: a state no older than `n` whose revision is
not the info's); `serialWhy`. `R := fun _ _ => True` and `n = 0` give back the reason-free triple, with the premises `srvAuthLb s E`
and `□ auth.authPubLbM E.authMode 0` added (`specOff` discharges both with auth off).

(auth-mediation M3, 2026-11-21; decided by etcd-grove-03: a stronger proved spec) **`get` runs after
the check passed**: `get` is given what the passed `chk` established, `C info` of the auth info it saw
with `infoBoundM` (`C` persistent, a Lean premise: every caller's is), so that a `get` that sends
(`RangeStream`'s pages) can show each send passed the check; and `chk` may read the caller's frame `G`
(given back), so that it can read a request `get` later rewrites.

(etcd-io/etcd#21595, 2026-11-28) **`get` returns an error**, which `doSerialize` returns: `get`'s
post is `Q gerr` of the error `gerr` it returned. `doSerialize` returns `get`'s error after the
check passed (`Q err`: `err` is `get`'s, `nil` when the revision re-check passed too), or its own
refusal (the check's, the request side's, or the revision re-check's, after `get` returned `nil`:
`Q nil`). -/
abbrev EtcdServer.doSerialize.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (chk get : GoFunc) (G : IProp GF) (Q : GoInterface → IProp GF)
    (C : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF)
    [∀ info, Persistent (C info)]
    (R : go_etcd_io.etcd.server.v3.auth.AuthInfo → GoInterface → IProp GF) (t : Loc) (e : Bool) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM E.authOn s E ρ ∗ isServerReadM E.authOn s E γr ∗ srvAuthLb s E ∗
      □ auth.authPubLbM E.authMode n ∗ mvcc.txnCtx ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      traceutil.ctxTraceIs ctx (some t) ∗
      (∀ (a : Loc) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (dq : DFrac),
        {{ a ↦{dq} info ∗ E.RD ∗ G }} (App (Val #chk) (Val #a))
        {{ (err : GoInterface), RET #err; a ↦{dq} info ∗ E.RD ∗ G ∗ authApplyErrIs err ∗
            (∀ _ : err = GoInterface.nil, C info) ∗ (∀ _ : err ≠ GoInterface.nil, R info err) }}) ∗
      {{ G ∗ traceutil.ownTrace t e ∗ (∃ info, C info ∗ infoBoundM E.authOn s E tok info) }}
        (App (Val #get) (Val #())) {{ (gerr : GoInterface), RET #gerr; Q gerr }} ∗ G ∗
      traceutil.ownTrace t e ∗ E.RD }}
    (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"doSerialize"))
      (Val #(GoInterface.ok ctx))) (Val #chk)) (Val #get))
  {{ (err : GoInterface), RET #err; E.RD ∗
      (((∃ info, C info ∗ infoBoundM E.authOn s E tok info) ∗ Q err) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ authApplyErrIs err ∗
        serialWhy s E.authMode n tok err R ∗ ((G ∗ traceutil.ownTrace t e) ∨ Q GoInterface.nil))) }}

end spec

end EtcdGrove
end Perennial
