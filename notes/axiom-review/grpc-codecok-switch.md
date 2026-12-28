# grpc's four axioms over models proved `CodecOk` (`zp3-ax-reg/2026-12-28` @ `d8b79778c95`)

Independent review, 2026-12-28, by the `axiom` skill. Under review: `git diff 10215b753d3 d8b79778c95`. It changes what
`grpc.ClientConn.Invoke.wp_proof`, `grpc.ClientConn.NewStream.wp_proof`, `grpc.Server.Serve.wp_proof` and
`grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` are stated over: a message model `T` had to be the
registered one, and now any `T` with `T.CodecOk` will do.

## Verdict: UNSOUND for replies

There is a `T` with a closed Lean proof of `T.CodecOk` for which the axioms are false of real grpc-go: `badPutRep`, at
`PutResponse`. With it `ClientConn.Invoke`'s axiom proves that a `Put` never returns `nil`. Go's returns `nil` whenever it
succeeds, so `if err == nil { panic(…) }` is provably unreachable and is reached. The same construction applies to a
server stream's messages.

Requests are not affected: the axioms ask `Req.wireLen m < grpcMsgMax` before a send, and that closes the hole. The
converted `pbPutRequestT` and `pbPutResponseT` are themselves honest models; what is wrong is the class that admits them.

Files: Lean `Proof/github_com/mit_pdos/etcd_grove/examples/axiomcx/grpccodecok/{SizeLie,PutLinked,AttackF}.lean` (built on the
VM, no `sorry`, no axiom added), Go `examples/axiomcx/grpccodecok/` (passes, also under `-race`; go1.27.3, grpc v1.84.0,
protobuf v1.36.12).

## The counterexample: a false size (attack G)

An instance `I` chooses its own `C`, `size`, `enc` and `marshals`. Every clause that ties `size` and `enc` to the generated
Go methods has a size premise:

- `PbModelSize` returns `size c` only if `size c < 2^63`;
- `PbModelAppend` writes `pbEncC I c` only if `bs.length + size c < 2^48` (`PbFreshOk`, `PbOwnedOk`, `PbMarshalFailOk`);
- `enc_ok` holds only if `size c < 2^63`; `Unmarshal`'s clauses say nothing of `2^63` bytes, which no Go slice has.

So a content whose declared size is `2^63` may have any encoding. `lieI I` has the contents `C × Option Bool`: `(c, none)` is
`I`'s own `c`, and `(c, some b)` is a copy that owns the same Go message but declares size `2^63` and the encoding `2^63` zero
bytes. `lieMsg T` is `T` with the same Go type, `send`, `blank` and `own`, no size bound, the copies' encodings as its `enc`,
and `recv := False`.

`CodecAtW`'s `recv` clause should reject `recv := False`. It does not apply: its premise that the content is the only one with
its encoding fails, because the two copies share theirs.

| theorem | says | axioms |
|---|---|---|
| `lieMsg_codecOk`, `lieMsg_codecOk_marshals` | `lieMsg T` is `CodecOk` whenever `T` is, through `PbMarshalFailOk` and through `SendMarshalsW` | Lean's |
| `s_lieMsg_codecOk`, `s_lieMsg_codecOk_marshals` | the same for `StreamMsg` | Lean's |
| `badPutRep_ok` | `grpcRepOk badPutRep`, at the real `PutResponse` | Lean's three |
| `serves_bad` | a server whose handlers meet the entry with the honest `pbPutResponseT` serves the entry at `badPutRep`'s wire part (`grpcRunOkMd` reads only `Rep.send`) | Lean's three |
| `invoke_put_never_nil` | on a connection with no interceptor, `Invoke` of a `Put` at that entry returns `err ≠ nil` | Lean's three and `grpc.ClientConn.Invoke.wp_proof` |

`TestPutNeverNilPanics` is the program: a real server answers a `PutResponse`, the client panics on `err == nil`, and it does.

`Serve`'s token needs `grpcRepliesFit` or `grpcRepliesBounded`. `grpcRepliesFit` is true of this program (its replies are a few
bytes) and does not help: it is an opaque statement about Go's encoding, linked to no `I.data.size`.

Not done: the two halves are not composed into one closed triple of a whole program (server start, table, dial). Each half
is about the axiom's own statement, and nothing else in the token reads the reply model.

## What would repair it

**R1.** Add `I.data.size c < 2 ^ 63` as an unconditional conjunct of the send clause, in **both** `CodecAtW` and
`SendMarshalsW` (their contents are separate existentials), for **both** `ProtoMsg` and `StreamMsg`. Then `PbModelSize` makes
`size c` Go's own value, `grpcRepliesFit` puts it below `2^48`, and the append clause fixes the bytes. `lie_fixed` (Lean) proves
that with this conjunct, at any instance, no message of the lying model can be sent.
Cost: `pbPutResponse` does not meet it today. `putRespSend` bounds nothing, and Perennial bounds each slice by `2^63`, not
their sum. The bound has to go into `putRespSend` and be proved by the handlers that build the reply.

**R2**, which can land now: allow the `CodecOk` arm of `grpcRepOk`/`streamRepOk` only with `∀ l m, T.send l m ⊢ ⌜T.wireLen m <
grpcMsgMax⌝`. The existing clause then gives `size c ≤ wireLen m < 2^32`. `PutResponse` stays registered
(`pbPutResponseT_reg` comes back) until its `send` carries a bound; `PutRequest`'s registration still goes.

Not a repair: making `PbModelSize` return `W64 (size c)` always. A copy may declare the true size plus `2^64`.

## pin-check's 28 findings

They are seven methods, each at the four axioms, all `*?.PbModel…` of the instance's own type. "Fixes" means that `CodecOk`
contains a triple about the method that a wrong table entry would falsify.

| method | conjunct that fixes it | enough? |
|---|---|---|
| `PbModelSize` | `PbCodecOk` (read-only), `PbFreshOk`, `PbOwnedOk`, `PbMarshalFailOk` size clauses | **No: blocker.** Only at contents with `size c < 2^63`, and no send clause says so for a reply. With R1 or R2, yes |
| `PbModelAppend` | the append clause of `PbFreshOk` and `PbOwnedOk`; `PbMarshalFailOk`'s for a content that does not marshal | **No: blocker.** Only at `size c < 2^48`; same repair |
| `PbModelIsInit` | `PbCodecOk`, `PbOwnedOk`: `marshals → true`; `PbMarshalFailOk`: `true` always. Through `SendMarshalsW` the content marshals | Yes |
| `PbModelIsNil` | `PbCodecOk`, `PbOwnedOk`: `true` only of a nil pointer | Yes: a wrong `false` at nil claims nothing the send uses |
| `PbModelUnmarshal` | `PbCodecOk` (into `blank`), `PbOwnedOk` (into `anyC`): `nil` on an encoding, and on `nil` a decoded content that is the only one with those bytes | Yes: below `2^63` bytes, which every Go slice is |
| `PbModelReset` | `PbOwnedOk`'s last conjunct | Yes |
| `PbModelClone` | `PbCodecOk`'s last conjunct | Yes, and grpc's codec never calls it |

So "a wrong method makes `CodecOk` unprovable" is right for five methods, and wrong for `PbModelSize` and `PbModelAppend` at
contents of large declared size. Those 8 of the 28 findings block; the other 20 are harmless. After the repair all 28 are.

One thing no conjunct fixes: that these methods are what real protobuf does for the Go type (C1 below).

## `SendMarshalsW`

- **Range.** It is stated `∀ l m, T.send l m ⊢ …`, over the same `send` the axioms take: `Invoke`'s and `cliStreamIs`'s request,
  the handler's reply (`grpcRunOkMd`, `grpcRunNRMd`), `srvRawStreamIs`'s `SendMsg`. It is not about one caller's values.
- **The failing path.** No post of the four axioms says that an error means the message did not marshal, or that a message that
  does not marshal gives an error. The error arms are the same for every cause. Nothing assumes the failing path.
- **The hole** is attack G, which passes through this disjunct too (`lieMsg_codecOk_marshals`).

## `PbMarshalFailOk` at `TxnRequest` and `TxnResponse`

It is false for them, and the reason is the recursion limit: their `marshals` includes nesting ≤ 10000 levels, because beyond
it the encoding does not decode, while Go's `Marshal` checks no depth. `TestTxnDepth`: at 10001 levels `Marshal` returns `nil` and
`Unmarshal` returns "exceeded maximum recursion depth"; at 9999 and 10000 both succeed, which is `pbRecursionLimit`. Over grpc
the 10001-level request and reply both end in an `Internal` error at the client.

This leaves no hole of its own in the `SendMarshalsW` route: `marshals` there is a duty of the sender, so a message that is too
deep has no `send`. The cost is on the user: a program that sends one cannot be verified. (These two types are not converted in
this change.)

## The other attacks

1. **A model that reads more than `wire m`: excluded.** `WireOnly` covers `send`, `recv`, `recvOwn`, `wireLen` and `tree`, on requests,
   replies and streams. Ghost data carried by position on a stream is allowed and true: `recv` must follow from the bytes at
   every `m` with that wire content. (By reading.)
2. **Attack F, `StringValue` whose "secret" does not marshal: fails, except through G.** `AttackF.lean`: the strict instance
   still meets `PbCodecOk` (`strict_codecOk`). `PbMarshalFailOk` of it would prove that the generated append of "secret" returns an
   error (`strict_fail_refuses`); Go returns `nil` (`TestSecretMarshals`), so it is not provable honestly. Through `SendMarshalsW` a sender
   cannot hold "secret" (`strict_marshals_send`), so what the receiver learns is true.
3. **The prometheus interceptor: no new claim of its own.** Its contract is the stream's contract in and out, at the same models.
   Go wraps `SendMsg`/`RecvMsg`, passes the message through and returns the handler's error unchanged (go-grpc-middleware
   `interceptors/server.go`). It inherits the hole only through `streamRepOk`.
4. **Degenerate choices.** `enc` false everywhere, an empty `M`, `blank`, `own` or `send` false: harmless, the user must supply them.
   `enc` false forces `send` to hold nothing that marshals. Two contents with one encoding make `Unmarshal`'s clause unprovable, except
   at `2^63` bytes, which is G. (By reading.)
5. **Mixing models.** Registered models have `enc = none` and converted ones `some`, and `enc` is in the wire part both ends share, so
   they never meet. Two converted models with one wire part agree on the bytes, and the receiver's own `Unmarshal` clause does the
   rest. Sound once the bytes are honest. (By reading.)
6. **Lifetimes.** `TestReuse`: 2000 stream messages changed right after `SendMsg` and received into a dirty message, both ways, under
   `-race`. `TestNil`: a typed nil encodes as an empty message; an untyped nil reply succeeds as an empty one, and the axioms do not
   speak of it. `TestInvalidUTF8`: a message that does not marshal gives an error for a request, a reply and both stream directions,
   and none is delivered.

## Other findings

- **`grpcRepliesBounded` is now unusable for a converted reply.** It ranges over every `CodecOk` model at the wire part, among them the
  same model with no size bound. `bounded_send_false` (Lean): at an entry whose reply is converted it implies that no reply can be sent.
  This is lost strength, not unsoundness. Nothing is vacuous today, since its users (the driver's `StringValue`, QuePaxa's three
  replies) are registered. But the plan in `ServeDistCanonical.lean` to replace `grpcRepliesFit` by `grpcRepliesBounded` can no longer
  work for a table with `Put`. It should speak of the model the handler is proved with, inside `grpcServesEnt`. R2 also repairs it.
- **C1, hand-written message types.** `CodecOk` is about the `PbModel*` methods; real protobuf uses `ProtoReflect`. A Go type a user
  writes can have both and make them disagree. `TestHandWrittenType` shows real grpc sends what `ProtoReflect` says. The registry
  used to exclude such types, and now nothing does. True of `models/grpc`, false of real protobuf. (No Lean instance built.)
- **Sizes that wrap.** Go's `Size` wraps at `2^64`, so a request that shares submessages up to `2^64 + k` bytes could be declared of
  size `k`. Go then runs out of memory while marshalling; it never returns a wrong answer. Perennial does not model memory running
  out, so I do not count it, but `wireLen` is no longer a reviewed bound against it. (By reasoning, not built.)

## Required before landing

1. R1 or R2. Without one of them the four axioms must not take `CodecOk` replies.
2. C1: a gate, or a premise, that a `CodecOk` instance's Go type is one `pbgen.py` generated.
3. `grpcRepliesBounded` tied to the handler's own model, or a note at its definition and in `ServeDistCanonical.lean` that it
   cannot be used with a converted reply (R2 makes this unnecessary).
4. pin-check's 28 rows allowed only after 1, each with its conjunct from the table above.

## Checked and not checked

- `pbPutRequestT_ok` and `pbPutResponseT_ok` print `propext`, `Classical.choice`, `Quot.sound` only (built here). Both table models for
  `Put` are therefore present in `etcdTys`, not `none`.
- Not checked: that R1 or R2 builds across the repository; the trust-base collections the authors' `gates1.log` reports as failed;
  the rest of that log's failures (`pbtree-check` failed there, and passes in the later `pinraw.log`); a run against `models/grpc`; a
  compiled whole-program triple; a search for other vacuous statements beyond the users of `grpcRepliesBounded` and `etcdTys`.
