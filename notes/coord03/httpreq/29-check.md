# zp3-httpreq: the 29 "other" fingerprint changes (lean 788518c6dec -> be378aff636)

Read-only check, 2026-12-30. Worktree /shared/etcd-grove-land03 at be378aff636 (complete build).
Script: chk29-Check.lean (output chk29-out.txt), beside this file.

## Method (mechanical)

For each axiom, a breadth-first walk from its type, using the deep-fingerprint rule of `etc/tcb-report.lean`
(`opaqueDeps`/`meaningDepsArr`: a type; a definition's type and body; an opaque's type only; a theorem
contributes nothing; an inductive's constructor types; it stops at non-repository modules). Two changes to that rule:
- every application of `HttpPreds.mk` (that is, `httpPredsLit`, `httpTransportErrLit`) has its arguments that are the
  `reqSaysRaw`/`reqSendRaw` opaques replaced by a dummy constant before walking. The walk records that those
  arguments were there, but does not count them as a use;
- a use counts only if it is (a) a projection `HttpPreds.reqSaysRaw`/`.reqSendRaw`, a raw `Expr.proj HttpPreds 10|11`,
  or `HttpPreds.casesOn/rec/recOn`, or (b) any of `reqRestRaw reqRestOf reqShape reqCtx reqCtxP reqCtxBg(P) reqStream
  reqStreamOf reqStreamP reqRestP reqOwn(P) reqRest cancelFromDone reqCtxRaw reqStreamRaw`, or any name containing
  `WithContext`.

Controls: `http.NewRequest_implOk` and `http.ClientGet_implOk` hit the whole chain, e.g. `NewRequest_implOk ->
NewRequest_implSpecP -> reqOwnP -> reqRestP -> reqRestOf -> {reqShape, cancelFromDone, HttpPreds.reqSaysRaw}` and
`-> reqStreamP -> reqStreamOf, HttpPreds.reqSendRaw`. So the walk does find real uses.

## Result: why the 29 changed

Only two changes in the diff reach them (the diff's changed Lean files: Code/net/http/chunk0, TrustedCode/net/http,
Proof/net/http/{AxiomsCore,Boundary,Interp,InterpAll,Preds,TransportErrPreds,WitCli,WitErr,WithContextCancel}, leasehttp
ClientDo, etcdserver Link, HealthLinked):

- **(P) `HttpPreds`/`httpPredsLit`.** The structure's fields changed (`reqRestRaw reqCtxRaw reqStreamRaw` became
  `reqSaysRaw reqSendRaw`, Preds.lean:46-48). The literal notation (Preds.lean:59-64) now passes the new opaques.
  An axiom stated at `httpPredsLit` (or at `httpTransportErrLit`, TransportErrPreds.lean:16) reaches the changed
  inductive and the new opaques as arguments. None of the 29 projects fields 10/11, pattern-matches on `HttpPreds`,
  or reaches any request definition.
- **(W) `Request.WithContext.impl`.** It was an `opaque` in TrustedCode/net/http.lean (deleted at old :111-113) and is now
  goose's translation of the Go body (Code/net/http/chunk0.lean:1929-1963; Code/net/http.toml moves `Request.WithContext`
  from `trusted` to `translate`). Every axiom with an instance argument `[net.http.Assumptions]`, directly or through
  another package's `Assumptions`, reaches it this way: `net.http.Assumptions -> Request.TypeAssumptions ->` the field
  `ptr_WithContext_unfold : MethodUnfold (ptr Request) "WithContext" Request.WithContext.impl`
  (Code/net/http/chunk1.lean, class at :1056, field at about :1114). The class text did not change; the constant it names
  went from opaque to definition, so its node hash changed.

| axiom | reaches a changed request definition? | via (only) | position | verdict |
|---|---|---|---|---|
| http.CloseIdleConnections_implOk | no | P, W | instance premise (W) | unchanged in meaning |
| http.Error_implOk | no | P, W | instance premise | unchanged |
| http.Flush_implOk | no | P, W | instance premise | unchanged |
| http.HandleFunc_implOk | no | P, W | instance premise | unchanged |
| http.Handle_implOk | no | P, W | instance premise | unchanged |
| http.NewServeMux_implOk | no | P, W | instance premise | unchanged |
| http.ReadAll_any_okP | no | P only (`[io.Assumptions]`) | none | unchanged |
| http.ReadAll_resp_okP | no | P only | none | unchanged |
| http.ReqBodyClose_implOk | no | P, W | instance premise | unchanged |
| http.ReqContext_implOk | no | P, W | instance premise | unchanged |
| http.RespCloseAny_implOk | no | P, W | instance premise | unchanged |
| http.RespClose_implOk | no | P, W | instance premise | unchanged |
| http.RespHeader_implOk | no | P, W | instance premise | unchanged |
| http.ServerServe_implOk | no | P, W | instance premise | unchanged |
| http.ServerServe_noConn_implOk | no | W only (no HttpPreds) | instance premise | unchanged |
| http.bodyRead_implOk | no | P, W | instance premise | unchanged |
| http.bodyStreamRead_implOk | no | P, W | instance premise | unchanged |
| http.mux_handlerOk_okP | no | P, W | instance premise | unchanged |
| http.requestTooLarge_implOk | no | P, W | instance premise | unchanged |
| http.respRead_implOk | no | P, W | instance premise | unchanged |
| http.respWriteHeader_implOk | no | P, W | instance premise | unchanged |
| http.respWrite_implOk | no | P, W | instance premise | unchanged |
| leasehttp.transportErr_notLeaseNotFoundP | no | P only | none | unchanged |
| probing.NewHandler.implOk | no | P, W | instance premise | unchanged |
| rafthttp.addPeerToProber.implOk | no | P, W | instance premise | unchanged |
| rafthttp.netErrNotRemoved_okP | no | P only | none | unchanged |
| storagefeature.defaultFeatureSupportChecker.CheckClient.implOk | no | W only, via `feature -> storage -> apimachinery errors -> net.http.Assumptions` | instance premise | unchanged |
| transportErrEtcdTree_okP | no | P only | none | unchanged |
| v3rpc.logUnaryRequestStats.implOk | no | W only, via `v3rpc -> etcdserver -> net.http.Assumptions` | instance premise | unchanged |

(The walk also flagged grpc's `WithContextDialer` and k8s's `*RESTMapperWithContext`, matched only because their names
contain "WithContext". They are unrelated and outside the diff.)

## Findings

- **P is a fingerprint artifact.** These axioms name `httpPredsLit` and use other fields of it (`respReadAnyRaw`,
  `netErrRaw`, `transportErrRaw`, `srvHandedRaw`, ...). They never use the request fields, before or after. Their own
  texts and their spec definitions are outside the diff: AxiomsCore.lean's changed hunks are the WithContext,
  NewRequest and ClientGet parts and the new `req_*_field` lemmas only.
- **W changes a premise the 29 consume, not a claim they make, and it makes the premise more faithful.** Before, the
  `Assumptions` instance said `(*Request).WithContext` unfolds to an unknown opaque constant, which the axiom
  `WithContext_implOk` was about. Now it unfolds to the translated Go body, the same shape goose gives every
  translated method, trusted with the translator. None of the 29 says anything about WithContext. The one property
  of WithContext that the proofs rely on is now the theorem `Request.WithContext.wp_proof` (AxiomsCore.lean:744),
  proved over that body. So no axiom among the 29 has a precondition that became easier to meet or a postcondition
  that gives more. No Go program is provable from the new 29 that was not provable from the old 29.
- **Guard check (Q2), done for completeness although none of the 29 reach it.** A grep over every `.lean` file
  outside `.lake` finds `reqSaysRaw`, `reqSendRaw`, `reqOwnP` and `reqStreamP` only in Proof/net/http/* and leasehttp
  ClientDo.lean:
  - The only axiom whose post produces `□ Q.reqSaysRaw …` (through `reqOwnP -> reqRestP -> reqRestOf`) and
    `Q.reqSendRaw …` (through `reqStreamP -> reqStreamOf`) is `http.NewRequest_implOk` (AxiomsCore.lean:957, spec
    :289-298).
  - `WithContext` is now a theorem that passes both through.
  - `ClientGet_implOk`/`roundTripperOkP`, `leasehttp.ClientDo.implOk` (ClientDo.lean:43) and NewTimeoutTransport
    consume them in premises.

  So a caller still cannot build `reqOwnP`/`reqStreamP` from scratch. One part is now constructible from a plain
  points-to: `reqCtx` (Boundary.lean, `reqF "ctx" r ↦□ ok ctx`). Every consumer pairs it with `reqOwnP` and
  `reqStreamP`, but this belongs to the intended four (ClientDo, ClientGet), not to the 29.

## Overall

The 29 are **not** a weakening of the trust base. All 29 changed for one or both of two reasons:
- they name the restructured `httpPredsLit`/`HttpPreds` without using its request fields (26 of them);
- they take `[net.http.Assumptions]`, whose `ptr_WithContext_unfold` field now names the translated
  `Request.WithContext.impl` instead of a TrustedCode opaque (24 of them).

The walk finds no path from any of them to `reqRestRaw`, `reqRestOf`, `reqShape`, `reqCtx`, `reqStream`,
`reqStreamOf`, `reqSaysRaw`, `reqSendRaw`, `cancelFromDone`, or to a projection or match on those fields.
Approving their new fingerprints with `--check --update` is a bookkeeping step, with no review of their content
needed.

Limit: the walk ran on the new build only. "Before" comes from reading the source: the 29 axioms' texts and spec
definitions are unchanged in the diff, and the old field projections `Q.reqRestRaw/reqCtxRaw/reqStreamRaw` occurred
only in Preds.lean's `reqRestP/reqCtxP/reqStreamP` and in the NewRequest, WithContext and ClientGet specs.
