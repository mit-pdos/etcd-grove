---
upstream: known
checked: 2026-12-19
links:
  - etcd-io/etcd#22930 issue open: the wrong range end of `prefixInterval` for a prefix ending in 0xff (as a unit-test boundary; it does not mention the panic)
  - etcd-io/etcd#22942 pr open: a fix (truncate the incremented prefix)
  - etcd-io/etcd#22952 pr open: a fix (drop the trailing 0xff bytes, then increment)
blocks-proof: no
---

# client/v3/namespace: a from-key or prefix read in a namespace whose prefix ends in 0xff panics

A `namespace.NewKV` client whose prefix ends in a 0xff byte (but is not all 0xff bytes), such as
`"a\xff"`, panics with `slice bounds out of range` on a `Get` with `WithFromKey()` (or
`WithPrefix()` on the empty key) when the store holds a key just past the namespace, such as `"b"`:
the request reads keys outside the namespace, and stripping the prefix from them slices past their end.

**Expected:** a namespaced client should read and return only the keys under its prefix, as the
package documentation says ("prefix all requests' keys with a given string",
[`doc.go`](https://github.com/etcd-io/etcd/blob/2288f7472b9cc2380ca54c5f57b0aa3635e4bdb1/client/v3/namespace/doc.go)).

**Impact:** any user-chosen prefix ending in 0xff: a program using `namespace.NewKV`, and
`etcd grpc-proxy start --namespace`, whose proxy wraps its client in it
([`grpc_proxy.go`](https://github.com/etcd-io/etcd/blob/2288f7472b9cc2380ca54c5f57b0aa3635e4bdb1/server/etcdmain/grpc_proxy.go#L481-L484)); there a client's from-key range
request panics the proxy. A `DeleteRange` from key returns the keys too (`WithPrevKV` panics the same
way, kv.go:167), and the same range end goes to watches (`watch.go:61`). Textual prefixes (the
usual `"foo/"`) are not affected. Present at the goose fork's pin (`a495219401b0`) and on `main`.

**Reproduction:** `TestNamespaceFromKeyPrefixEndingFF` in
[`issues/etcd-namespace-prefix-ff-fromkey-panic/namespace_ff_test.go`](etcd-namespace-prefix-ff-fromkey-panic/namespace_ff_test.go), copied into `tests/integration/clientv3`
at etcd-io/etcd@2288f7472b9cc2380ca54c5f57b0aa3635e4bdb1 (2026-12-18), go1.27.5 linux/amd64:

```
$ go test ./integration/clientv3/ -run TestNamespaceFromKeyPrefixEndingFF -count=1
panic: runtime error: slice bounds out of range [2:1] [recovered, repanicked]
go.etcd.io/etcd/client/v3/namespace.(*kvPrefix).unprefixGetResponse(...)
	.../client/v3/namespace/kv.go:155
go.etcd.io/etcd/client/v3/namespace.(*kvPrefix).Get(...)
	.../client/v3/namespace/kv.go:66 +0x411
FAIL	go.etcd.io/etcd/tests/v3/integration/clientv3	0.140s
```

**Cause:** for a one-sided range (`end == "\x00"`), `prefixInterval` computes the end as the prefix
plus one, incrementing its last byte with carry, but keeps the carried bytes as 0x00 instead of
dropping them ([`util.go`](https://github.com/etcd-io/etcd/blob/2288f7472b9cc2380ca54c5f57b0aa3635e4bdb1/client/v3/namespace/util.go#L21-L38)): `"a\xff"` gives `"b\x00"`,
not `"b"` (`clientv3.GetPrefixRangeEnd`'s answer). The range `["a\xff", "b\x00")` contains `"b"`,
and `unprefixGetResponse` strips `len(pfx)` bytes from every returned key
([`kv.go`](https://github.com/etcd-io/etcd/blob/2288f7472b9cc2380ca54c5f57b0aa3635e4bdb1/client/v3/namespace/kv.go#L153-L157)).

## Proof

no: etcd_safe's kv workload (#100) uses the prefix `"ns/"`, which has no 0xff byte; the namespace
wrapper's spec (`Proof/go_etcd_io/etcd/client/v3/namespace/KVView.lean`) takes the premise
`nsPfxOk` on the prefix, which records this bug.

## Fix

**Branch**: none; etcd-io/etcd#22942 and #22952 (open) both fix `prefixInterval` and add unit cases.

## Notes

Found 2026-12-19 by code reading while specifying the wrapper (#100, helper H2). Upstream search
(`gh api search/issues`, 2026-12-19): #22930 reports the boundary only, not the panic; the integration
test above is new.
