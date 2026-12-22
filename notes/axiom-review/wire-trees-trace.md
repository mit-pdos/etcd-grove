# Trace: the axioms that reach the wire trees which leave fields out (#102, 2026-12-22)

`etc/pbtree-check.py` compares the hand-written wire trees (`VTree`, `Proof/google_golang_org/protobuf/proto/Store.lean`)
with the generated Go structs. Nine tree definitions leave fields out (`etc/pbtree-known.txt`, 18 rows). Does an axiom
that reaches one of them claim something false? Traced on lean `0a93fbe78e4`; line numbers are of that commit. Below,
**run** means executed, **read** means read in the source and argued from it. No Lean proof was written.

## Verdict: no axiom found false

For all nine, no axiom's claim depends on a field left out. There is a hazard for a later codec law (last section).

| tree | registration axioms reaching it | verdict |
|---|---|---|
| `emptyRepTree` (`client/v3/InvAuthConn.lean:132`; no `Header`) | `pbAuth{Enable,UserAdd,UserGrantRole,RoleAdd,RoleGrantPermission}ResponseT_reg` | true |
| `authenticateRepTree` (`client/v3/InvClientAuth.lean:75`; no `Header`) | `pbAuthenticateResponseT_reg` | true |
| `userAddReqTree` (`InvAuthConn.lean:96`; no `HashedPassword`) | `pbAuthUserAddRequestT_reg` | true |
| `userOptsTree` (`InvAuthConn.lean:91`; no `NoPassword`) | the same, through `userAddReqTree` | true |
| v3rpc `watchReqTree`, case `.other` (`InvWatchStream.lean:480`; no `RequestUnion`) | `v3rpc.pbWatchRequestT_reg` | true |
| `EtcdPb.cmpTree`, `reqOpTree`, `respOpTree`, `watchReqTree` (the oneof unset) | none | true (vacuous) |

"True" means: what the axioms claim does not say anything of the omitted field that real grpc breaks. It is not a
review of the models' other claims (their `send`, for one, is reviewed separately). A registration
axiom alone is an equation about an opaque registry; the content is what `ClientConn.Invoke`, `ClientConn.NewStream`
and `Server.Serve` claim at the registered model.

## What reads a tree

- Run: in the axioms' hash graph (`.lake/tcb.json`), no axiom reaches `protoEncodes`, `storeInto`, `treeWp`, `ReqSat`,
  `RepSat`, `PbCodecOk`, `PbModelC.tree`, `grpcCliP` or `grpcSrvP`. The same walk does find `VTree` (78 axioms),
  `ProtoMsg.recv` (3) and `PbTypeC` (4). `ProtoMsg.tree` is reached by `Invoke`, `Serve` and `pbTxnRequestT_reg`,
  `StreamMsg.tree` by `NewStream` and `Serve`. Structural recursion hides a name behind `X._f`; listing every node named
  like the four `EtcdPb` trees finds none.
- Run (grep): `protoEncodes` is an opaque with no law (`Store.lean:653`); the theorems naming it carry it inside
  `grpcCliP`/`grpcSrvP`. The axioms name the opaques `grpcCliPI`/`grpcSrvPI`, whose one law (`grpcCliPI_preface`) says
  nothing of messages.
- Read: `Invoke`, `NewStream` and `Serve` use `tree` through `ProtoMsg.wire`/`StreamMsg.wire`, to say that a service
  table's entry has the registered model's wire part (`InvGrpc.lean:39`, `InvGrpcRun.lean:161,171`). What they say of a
  decoded message is `recv`/`recvOwn` (`InvGrpc.lean:975`), never the tree.

## The attacks

Run: `examples/axiomcx/pbtrees/pbtrees_test.go`, against grpc v1.84.0 and protobuf v1.36.12. All six replies arrive with
`Header` set, so their trees do differ from the decoded messages, and a client that panics on a non-nil `Header` panics.

- Read, the six replies: that client does not verify. `Invoke` consumes `own out` and gives back `recv`: `True` for the
  five (`InvAuthConn.lean:222,234,246,258,270`), not-null and the `Token` cell for Authenticate
  (`InvClientAuth.lean:106-107`). Nothing gives the points-to that loading `Header` needs.
- Read, the user addition: `send` (`InvAuthConn.lean:139-142`) requires `HashedPassword = []` and `userOptsFalse`
  (`auth/Buckets.lean:145,160`: nil, or `NoPassword` false), so a sender that sets either cannot use the axiom, and
  `recv`'s claims hold of what arrives. A nil `Options` is allowed and arrives nil (run), while the tree always allocates
  one: a difference `pbtree-check.py` cannot see, and no axiom reads either.
- Read, the watch request: `send` at `.other` requires `RequestUnion = nil` (`InvWatchStream.lean:347`); it arrives nil
  (run), a case `recv` allows (`:246`).
- Read, the four `EtcdPb` trees: only `PbModelC` instances use them, and no axiom reaches those trees.

Not tried: the trees outside `Proof/` and `Spec/` (QuePaxa has its own).

## Hazard, not false today

The docstrings of `protoEncodes` ("`Unmarshal(bs)` ... writes what `storeInto ty l t` writes") and `ProtoMsg.tree` are not
true of the six replies' real bytes. If `protoEncodes` gets that as a law, or `grpcSrvPI`/`grpcCliPI` are replaced by
`grpcSrvP`/`grpcCliP` under that reading, the trees make a false statement.
[txnrequest-reg-keeplease](txnrequest-reg-keeplease.md), section 4, records the same for `TxnRequest`. `RepSat` at the six
is proved on a store that never occurs: it shows that `recv` is satisfiable, not that it holds of a real reply.
