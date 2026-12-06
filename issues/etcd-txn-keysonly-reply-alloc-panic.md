---
upstream: none
checked: 2026-10-31
links:
blocks-proof: yes
---

# etcdserver: a Txn of nested keys-only whole-range reads makes the member that answers it allocate the reply's whole encoding and die (out of memory at the defaults; a makeslice panic above 2^48 with --max-request-bytes of about 10 MiB or more)

A client puts a few long keys and sends one `Txn` whose `Then` is a tree of nested transactions
whose leaves are keys-only reads of every key. The member accepts it (the operation limit is
checked per nesting level, so the leaves are the product of the fan-outs), proposes it through
raft, and every member builds the reply in its apply loop: small in memory, since keys-only results
share the index's key buffers, but over 2^48 bytes encoded. The member serving the request then
panics marshaling the reply (`makeslice: cap out of range`) and exits. With the default timing the
client times out first, and every member still builds and discards the reply, again at every
restart (the entry is in the WAL).

At etcd's defaults (`--max-request-bytes` 1.5 MiB) the encoding stays below 2^48, but not below the
machine's memory: one 1.5 MiB key and one 1.2 MiB nested Txn give a reply of about 144 GiB encoded,
built in a few MB within a second and a half, and the member serving the request dies of memory exhaustion in
`proto.Marshal`, which allocates the whole encoded size before grpc's size check
(`fatal error: out of memory`, measured; or the kernel's OOM killer, depending on overcommit).

**Expected:** a request the server accepts and proposes should be served; a reply too large to
send should fail the call (`ResourceExhausted`, as grpc does for a message over its send limit),
not crash the member.

**Impact:** a client with write access (any client with auth off, the default) crashes the member
serving it. At etcd's defaults: about 2.7 MiB of requests (a put and a Txn), the member dies of
memory exhaustion while marshaling the reply, a second and a half after the Txn arrives (measured,
`TestKeysOnlyReplyDefaults`); the entry is in the WAL, but replay only rebuilds and discards the reply
(nothing marshals it), so the member restarts. With a non-default but ordinary `--max-request-bytes`
of about 10 MiB or more, the encoding passes 2^48 and the member panics instead (`makeslice`); that
crash needs the request timeout (5 s + 2 × the election timeout) to exceed the time to build the
reply (about a minute here): an election timeout of 15 to 30 s, as high-latency deployments use.

**Reproduction:** `TestKeysOnlyReplyPanic` in
[`issues/etcd-txn-keysonly-reply-alloc-panic/keysonly_reply_test.go`](etcd-txn-keysonly-reply-alloc-panic/keysonly_reply_test.go),
copied into a new package directory `tests/integration/zzkeysonlyreply` at
etcd-io/etcd@a2e3642bcd2cca3a802503cdb09f64a3dc15cdf5 (2026-11-02), go1.27.3 (one member in a
subprocess, `--max-request-bytes` 32 MiB, `--max-txn-ops` 128, a 30 s election timeout; 4 keys of
33,553,408 bytes, fan-outs 20·20·20·20·16 = 2,560,000 leaves; opt-in, about 11 GiB of memory):

```
$ (cd tests && KEYSONLY_REPRO=1 go test ./integration/zzkeysonlyreply -run TestKeysOnlyReplyPanic -count=1 -v -timeout 20m)
    keysonly_reply_test.go:277: Txn returned after 1m0.807590637s: resp=false err=rpc error: code = Unavailable desc = error reading from server: EOF
    keysonly_reply_test.go:296: member's peak RSS: 10.42 GiB
    keysonly_reply_test.go:301: member exited: exit status 2
        panic: runtime error: makeslice: cap out of range
        google.golang.org/protobuf/proto.MarshalOptions.marshal(...)
        	google.golang.org/protobuf@v1.36.12/proto/encode.go:190 +0x3cb
        go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc.(*codec).Marshal(...)
        	server/etcdserver/api/v3rpc/codec.go:22 +0x85
        google.golang.org/grpc.encode(...)
        	google.golang.org/grpc@v1.84.0/rpc_util.go:818 +0x4a
    keysonly_reply_test.go:304: the member crashed marshalling the reply (makeslice); it should have refused the request or failed the call
--- FAIL: TestKeysOnlyReplyPanic (115.75s)
```

(With a 15 s election timeout the same run timed out instead: `etcdserver: request timed out`
after 42 s, the member at 9.3 GiB.)

**At the defaults:** `TestKeysOnlyReplyDefaults` in
[`issues/etcd-txn-keysonly-reply-alloc-panic/keysonly_defaults_test.go`](etcd-txn-keysonly-reply-alloc-panic/keysonly_defaults_test.go),
copied into the same directory, same commit and go version (one member in a subprocess, `embed.NewConfig()`'s
defaults but the data directory and the URLs; one key of 1,571,840 bytes, fan-outs 3·8·8·8·8·8 = 98,304 leaves, a
1,239,384-byte request; `KEYSONLY_ASLIMIT` sets the member's address-space limit, standing for a machine with that
much memory, so the run is cheap; measured 2026-12-05 at 24 GiB):

```
$ (cd tests && KEYSONLY_DEFAULTS=1 KEYSONLY_ASLIMIT=$((24<<30)) go test ./integration/zzkeysonlyreply -run TestKeysOnlyReplyDefaults -count=1 -v)
    keysonly_defaults_test.go:168: fan-outs [3 8 8 8 8 8]: 98304 leaves, request 1239384 bytes; 1 keys of 1571840 bytes; reply encodes to >= 154518159360 bytes (2^37.17); memory 25769803776
    keysonly_defaults_test.go:228: Txn returned after 1.328639246s: err=rpc error: code = Unavailable desc = error reading from server: EOF
    keysonly_defaults_test.go:249: member exited: exit status 2
        runtime: out of memory: cannot allocate 154522353664-byte block (359006208 in use)
        fatal error: out of memory
        ...
        runtime.makeslice(...)
        google.golang.org/protobuf/proto.MarshalOptions.marshal(...)
        	google.golang.org/protobuf@v1.36.12/proto/encode.go:190 +0x3cb
        go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc.(*codec).Marshal(...)
        	server/etcdserver/api/v3rpc/codec.go:22 +0x85
        google.golang.org/grpc.encode(...)
        	google.golang.org/grpc@v1.84.0/rpc_util.go:818 +0x4a
    keysonly_defaults_test.go:252: the member died marshalling an accepted request's reply at etcd's defaults; it should have refused the request or failed the call
--- FAIL: TestKeysOnlyReplyDefaults (2.51s)
```

Without the limit the test sizes the reply to twice the machine's memory and swap (more keys, under the quota);
not run that way here.

**Cause:** [`checkTxnRequest`](https://github.com/etcd-io/etcd/blob/a2e3642bcd2cca3a802503cdb09f64a3dc15cdf5/server/etcdserver/api/v3rpc/key.go#L202-L231)
gives each nested transaction the budget its parent leaves, but every sibling gets the same budget,
so a tree whose fan-outs sum to at most `--max-txn-ops` has their product of leaves.
[`IsTxnReadonly`](https://github.com/etcd-io/etcd/blob/a2e3642bcd2cca3a802503cdb09f64a3dc15cdf5/server/etcdserver/txn/txn.go#L352-L364)
looks at the top level only, so the nested reads go through raft and are applied by every member.
A [keys-only range](https://github.com/etcd-io/etcd/blob/a2e3642bcd2cca3a802503cdb09f64a3dc15cdf5/server/storage/mvcc/kvstore_txn.go#L90-L106)
returns the index's own key slices, so every leaf's result references the same key buffers. The
server's [codec](https://github.com/etcd-io/etcd/blob/a2e3642bcd2cca3a802503cdb09f64a3dc15cdf5/server/etcdserver/api/v3rpc/codec.go#L21-L25)
calls `proto.Marshal`, which allocates the encoded size before grpc's send-limit check: the
allocation fails (out of memory) above what the machine can map, and panics above 2^48 bytes; grpc
does not recover the handler's goroutine.

## Proof

yes: it makes the property a top-level adequacy test over this code checks false for a workload such a test may use, and no fix is in the goosed fork yet; the proof sidesteps it: the server's gRPC replies are assumed to fit, the workload premise `grpcRepliesFit` of
`grpc.start` (`Proof/google_golang_org/grpc/InvGrpcServer.lean`, `notes/reply-size.md`), which is
false of etcd under this client. (Out of memory is outside the model, where an allocation never
fails: the defaults' crash is below the premise's 2^48, so the premise does not exclude it; the derived
bound the proof is moving to, replies below 2^32 from the clients' workload shape, `grpcMsgMax`, does.)

## Fix

**Branch**: `fix/etcd-txn-keysonly-reply-alloc-panic` in upamanyus/etcd (pushed 2026-10-31): 511703d7b test, 7a63f2b96 fix
**Base**: etcd-io/etcd@1573d59416efa220421c451f5266b24a5d8374ef

**PR draft**:

Title: etcdserver: count nested txns' operations toward --max-txn-ops

[`checkTxnRequest`](https://github.com/etcd-io/etcd/blob/1573d59416efa220421c451f5266b24a5d8374ef/server/etcdserver/api/v3rpc/key.go#L202-L231)
checks `--max-txn-ops` per nesting level: each nested txn gets the limit minus its parent's
operations, but its siblings each get the same budget, so a txn of 64 nested txns of 64 ranges
passes a limit of 128. This PR counts the operations of every nested txn toward the limit; a
request with at most one nested txn per level is checked as before.

The first commit adds a test of the issue's example, which fails on `main`; the second, the fix,
makes it pass.

**If a reviewer asks**: this bounds the reply by `--max-txn-ops` × the keyspace's keys-only
encoding, which removes the panic but **not** the out-of-memory crash at the defaults (128 × the
2 GiB quota is 2^38 bytes; a flat read-only Txn of 128 keys-only ranges already reaches a machine's
memory once the stored keys pass its memory / 128); only a size check before `proto.Marshal`
allocates (or a reply-size limit while building it) removes both. Copying keys in the keys-only branch removes the aliasing but turns the
panic into memory exhaustion on every member and costs a copy per key; checking the reply's size
before marshaling yields `ResourceExhausted`, but only after every member built the reply, and
leaves the limit bypassed; making `IsTxnReadonly` recursive keeps such requests off raft but bounds
nothing. With the fix, a reply is at most `--max-txn-ops` × the keyspace (2^40 bytes at 128 × 8
GiB), below the panic, though still above most machines' memory.

## Notes

Not a security report (the user's call, 2026-11-02): it needs an authenticated client, and etcd's `THREAT_MODEL.md` ("The Client-to-Server Boundary") counts crashes and memory exhaustion from an authenticated client's requests as robustness defects; it also needs non-default flags ("Non-Default & Test-Only Configuration"). File it as a normal issue.

The fix's tests (`TestCheckTxnRequestNestedOps`,
`TestV3TxnNestedTooManyOps`: 64 nested txns of 64 ranges accepted under 128) fail at the base
(2026-10-31). The fix is the change [`nonissues/etcd-max-txn-ops-nested`](../nonissues/etcd-max-txn-ops-nested.md)
calls documentation only: if this is filed, that one is its root cause. The same allocation in
grpc's own codec: [`grpc-codec-alloc-before-size-check`](grpc-codec-alloc-before-size-check.md).
