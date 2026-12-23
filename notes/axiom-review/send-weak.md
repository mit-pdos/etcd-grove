# `grpc.Server.Serve` at the five empty auth replies: `send` holds nothing of the reply (2026-12-22)

Reviewed: `grpc.Server.Serve.wp_proof` with the registrations `pbAuthEnableResponseT_reg`, `pbAuthUserAddResponseT_reg`,
`pbAuthUserGrantRoleResponseT_reg`, `pbAuthRoleAddResponseT_reg` and `pbAuthRoleGrantPermissionResponseT_reg`, on lean
`14234ac57ad`. Branch `d4-send-weak/2026-12-22` (off that commit, `d8f105d1876`) has the counterexample's Goose translation
and Lean proof, and is kept for them. **Repaired on `d4-send-fix/2026-12-22`** (section "The repair"); the sections before it describe the
statements as they were.

## Verdict: FALSE as it was; repaired

The five models' `send l _` was `l ≠ null` (`Proof/go_etcd_io/etcd/client/v3/InvAuthConn.lean:221,233,245,257,269`), and
`Serve` asks a handler for no more than `Rep.send l m'` of the reply it returns (`grpcRunOkMd`, `InvGrpcBase.lean:1309`).
So a handler may give the reply's cells to a goroutine that keeps writing them, and still meet its contract. grpc
marshals the reply after the handler returns. In Go the server panics; from the axiom it does not.

etcd itself is not affected: its handlers fill a fresh reply and keep no reference after returning it (read). But its
results rest on this axiom.

## Go (run): the server panics

`examples/axiomcx/sendweak` (grpc v1.84.0, protobuf v1.36.12, the pinned toolchain): an `AuthServer` whose `AuthEnable` is

    resp := &pb.AuthEnableResponse{}
    go Whole(resp)      // for { *resp = pb.AuthEnableResponse{} }
    return resp, nil

The assignment zeroes the reply's hidden `state`, which `ProtoReflect` has just set, and protobuf panics by itself:
"invalid nil message info; this suggests memory corruption due to a race or shallow copy on the message struct"
(`internal/impl/pointer_unsafe.go:200`), under grpc's `encode` in the server's goroutine. grpc does not recover, so the
process dies. The generated `Reset` begins with the same assignment.

Each run is a server process of its own that gets 40 calls. `whole` is the handler above; the others write the reply's
`Header` instead: nil and not nil; an empty and a long header; one header whose field changes.

Without -race, 30 runs of each kind:
    none: 0 of 30 servers died
      30 x RESULT ok=40 errs=map[]
    whole: 11 of 30 servers died
      11 x panic: invalid nil message info; this suggests memory corruption due to a race or shallow copy on the message struct
      13 x RESULT ok=40 errs=map[]
      6 x RESULT ok=39 errs=map[DeadlineExceeded: context deadline exceeded:1]
    nilheader: 0 of 30 servers died
      29 x RESULT ok=40 errs=map[]
      1 x RESULT ok=39 errs=map[Internal: grpc: error while marshaling: marshaling etcdserverpb.AuthEnableResponse: size mismatch: calculated=, measured=:1]
    sizedheader: 0 of 30 servers died
      30 x RESULT ok=40 errs=map[]
    sizedfield: 0 of 30 servers died
      30 x RESULT ok=40 errs=map[]
    ok  	github.com/mit-pdos/etcd-grove/examples/axiomcx/sendweak	384.955s

With -race, 10 runs of each kind:
    none: 0 of 10 servers died
      10 x RESULT ok=40 errs=map[]
    whole: 10 of 10 servers died
      10 x [race reported] panic: invalid nil message info; this suggests memory corruption due to a race or shallow copy on the message struct
    nilheader: 0 of 10 servers died
      2 x [race reported] RESULT ok=38 errs=map[Internal: grpc: error while marshaling: marshaling etcdserverpb.AuthEnableResponse: size mismatch: calculated=, measured=:2]
      3 x [race reported] RESULT ok=40 errs=map[]
      5 x [race reported] RESULT ok=39 errs=map[Internal: grpc: error while marshaling: marshaling etcdserverpb.AuthEnableResponse: size mismatch: calculated=, measured=:1]
    sizedheader: 0 of 10 servers died
      3 x [race reported] RESULT ok=40 errs=map[]
      6 x [race reported] RESULT ok=39 errs=map[Internal: grpc: error while marshaling: marshaling etcdserverpb.AuthEnableResponse: size mismatch: calculated=, measured=:1]
      1 x [race reported] RESULT ok=38 errs=map[Internal: grpc: error while marshaling: marshaling etcdserverpb.AuthEnableResponse: size mismatch: calculated=, measured=:2]
    sizedfield: 0 of 10 servers died
      1 x [race reported] RESULT ok=36 errs=map[Internal: grpc: error while marshaling: marshaling etcdserverpb.AuthEnableResponse: size mismatch: calculated=, measured=:4]
      3 x [race reported] RESULT ok=40 errs=map[]
      4 x [race reported] RESULT ok=38 errs=map[Internal: grpc: error while marshaling: marshaling etcdserverpb.AuthEnableResponse: size mismatch: calculated=, measured=:2]
      2 x [race reported] RESULT ok=39 errs=map[Internal: grpc: error while marshaling: marshaling etcdserverpb.AuthEnableResponse: size mismatch: calculated=, measured=:1]
    ok  	github.com/mit-pdos/etcd-grove/examples/axiomcx/sendweak	69.503s

So the attack first proposed, on the `Header`, gave no panic. It gave failed calls: protobuf finds that the size it
computed and the size it wrote differ, and grpc returns `Internal`. No nil dereference was seen: the codec skips a nil
`Header`, and reads one that became nil since as empty (`encode.go`, `codec_field.go:159-173`). That no panic was seen is
not a proof that none can happen. The frequency of the panic depends on the machine and its load.

## Lean: what is proved, and what is argued

Proved, no `sorry`, over the Goose translation of that Go file
(`Proof/github_com/mit_pdos/etcd_grove/examples/axiomcx/sendweak/Serves.lean` of `d4-send-weak`; built on the VM):

1. `wp_AuthEnable`: the method returns a non-nil reply and `nil`, its goroutine owning all the reply's cells.
2. `authEnable_handlerOk`, `authEnable_runOk`: it meets the service method's contract and, through the generated handler
   `_Auth_AuthEnable_Handler`, the run contract `grpcRunOkMd`. Axioms: Lean's three only.
3. `serves`: `grpcServes`, all that `Serve` asks about handlers, for a table with this one entry. Axioms: those and the
   registrations of the request and of the reply.
4. `serve_no_panic`: the triple of `gs.Serve(lis)`, with post `True`, so no panic. Axioms: those and
   `grpc.Server.Serve.wp_proof`.

`serve_no_panic` keeps as hypotheses what is not about the handler: `gs` configured with this registration
(`grpcSrvNew`), the open listener, the address's table, thread bound `2 ^ 30`, and the workload premise `grpcRepliesFit`.
Argued, not proved: that a Go `Main` can supply them. etcd's own closed theorems and the gRPC driver's supply the same
premises for their servers. `grpcRepliesFit` is an opaque premise that the replies' encodings are not too long; this reply is
empty, so its stated meaning holds here. There is no closed `Main` for this example, and the
panicking run of `Serve` is matched with the triple by reading.

A race is excluded only where the handler's proof must own the cell and grpc's read needs it too. Here grpc's side asks
for nothing, so nothing in the proof stops the goroutine.

## The same shape in the other models

Method. A script (`sendscan.py`) took every registration axiom `...ModelOf GF X.ty = some M` of `Proof/`, `QuePaxa/` and
`Net/` on `d4-authq-p1` (lean's 68 and the ten new ones of #102 item 5: 78, the number `model-param-check.py` requires),
found `M`'s `send`, followed the definitions it calls, and listed the pointer, slice and oneof fields of every reachable
message that this text never names. I read every definition it could not follow, and those of the hidden cells.

It can miss: a field that the text names without holding its cell; a scalar field; a field named only for another message;
a definition it resolved by name to the wrong file. The hidden cells and the nested messages were checked by reading
only, and QuePaxa's messages, which are not in the descriptor dump, too.

### Nothing held (5): used by `Serve`

| registration axiom | missing |
|---|---|
| `pbAuthEnableResponseT_reg` | every cell: `Header`, the header's cells, `state`, `sizeCache`, `unknownFields` |
| `pbAuthUserAddResponseT_reg` | the same |
| `pbAuthUserGrantRoleResponseT_reg` | the same |
| `pbAuthRoleAddResponseT_reg` | the same |
| `pbAuthRoleGrantPermissionResponseT_reg` | the same |

The Go run and the Lean proof are for `AuthEnable`. The other four have the same `send` and the same Go struct shape;
that they fall too is argued.

### Only hidden cells missing (4)

| registration axiom | taken by | missing |
|---|---|---|
| `v3rpc.pbWatchResponseT_reg` | `Serve` (the stream's `SendMsg`) | `WatchResponse`'s `state`, `sizeCache` (its header and events are whole) |
| `v3rpc.pbWatchRequestT_reg` | `NewStream` (`SendMsg`) | `state`, `sizeCache` of `WatchRequest` and of the create, cancel or progress request |
| `pbAuthUserAddRequestT_reg` | `Invoke` | `UserAddOptions.state` |
| `pbAuthRoleGrantPermissionRequestT_reg` | `Invoke` | `Permission.state` |

Not refuted. These cells are unexported, so another package writes them only by assigning the whole struct, and that needs
the struct's other cells, which these `send`s freeze for good. Code inside the message's own package could write them; the
translated packages have none that does (argued from the generated code's shape, not searched).

### The rest (69)

Every declared field of every nested message is held, by the whole struct or read-only. For the replies frozen with
`EtcdPb.pbMsg`, `state` is in an invariant that says nothing of its value (`InvPbCore.lean`, `pbMsg`): grpc's read is
covered, but not that `state` stays set. The same argument about unexported cells applies. QuePaxa's do constrain it.

No model of a request misses a declared field, so nothing here refutes `Invoke` or `NewStream`.

## The repair (2026-12-22, `d4-send-fix`)

**The five replies.** `send` is now `∃ c, <msg>RespRoC l c ∗ ⌜c.uf = []⌝`, the frozen reply without unknown fields, as
`pbAuthenticateResponse`'s (`InvAuthConn.lean`). `Serve` asks more of a handler, so its axiom claims less. etcd's five
handlers are re-proved (`v3rpc/Results.lean`): the backend already froze every admin reply
(`apply.adminRespRo`), which now also says that the reply has no unknown fields at its top level (`apply.topUfNil`,
`apply/Chain.lean`), and the handlers pass it on (`authWrapOut_admin_ro`, `authWrapOut_userAdd_ro`). No premise was added.

**The watch messages.** `send` of `WatchResponse`, and of `WatchRequest` with its create, cancel or progress request, now
holds each level's `state`, `sizeCache` and `unknownFields` as protobuf's `pbMsg` (`InvWatchStream.lean`). The laws the
send loop and the client use keep their statements (`WatchIface.lean`: `pbWatchResponse_send_intro`,
`pbWatchRequest_send_intro`).

**Not refuted, hidden fields not held** (left as they are): `pbAuthUserAddRequestT_reg` (`UserAddOptions.state`) and
`pbAuthRoleGrantPermissionRequestT_reg` (`Permission.state`). Their predicates (`auth.userOptsIs`, `auth.ownPermW`,
`auth/Buckets.lean`) are also what `proto.MarshalIRR` and `proto.MarshalUser` are stated with, so holding the cell
there changes those contracts too. `Buckets.lean` says that the parent's `Marshal` never touches a nested message's `state`.

**The gate.** `etc/send-check.py` (in `etc/gates.sh`) unfolds every registered model's `send l m` in Lean
(`etc/SendCheck.lean`) and fails unless it holds a cell of `l` itself, in every arm. A shape it cannot read fails; there
is no list of exceptions to this. On `14234ac57ad` it fails on exactly these five of the 68 registrations; after
the repair it passes. It says that one cell is held, not that all are: the four hidden-cell cases above were not
failures of it. So it has a second check, asked for by coordinator-E: a message that `send` holds field by field must also
name its `state`, `sizeCache` and `unknownFields`. The two requests left as they are, `pbAuthUserAddRequestT_reg` and
`pbAuthRoleGrantPermissionRequestT_reg`, are its known list (`etc/send-hidden-known.txt`), which only shrinks. The
script's header says what this check does not see.

**The counterexample no longer proves.** Checked by compiling `Serves.lean` of `d4-send-weak` against the repaired
models, with its translation, in a scratch copy that is not committed (its `dec` hypothesis made one-shot, for
`grpcDecOk`'s change of the same day). It fails at one place, the end of `authEnable_handlerOk`, which
`authEnable_runOk`, `serves` and `serve_no_panic` rest on. What is left to prove is
`∃ c, EtcdPb.authEnableRespRoC l c ∗ ⌜c.uf = []⌝`, and the context has `l ≠ null` and no cell of `l`: the goroutine
`Whole` took them all. Another proof of the handler cannot get around it while `Whole` owns the reply, as it must to assign it:
`l ↦ v ∗ pbAuthEnableResponse.send l () ⊢ False` is proved in the same scratch copy.
