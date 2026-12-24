# Request: a model of `net.ListenConfig.Listen`

A trusted change to the model of `net` (`models/net/model.go`), offered alone. Nothing here is approved, and no baseline is updated.

**What for.** The deployment is to run etcd's own `etcdmain.Main`. At every start `embed.configurePeerListeners` opens the peer listener with a read and a write timeout, so
`transport.newListener` (`client/pkg/transport/listener.go`) takes its timeout case, whose `newKeepAliveListener(&lnOpts.ListenConfig, addr)` calls
`cfg.Listen(context.TODO(), "tcp", addr)`. The configuration is the zero one: `Control` is set only with `--socket-reuse-port` or `--socket-reuse-address`, which the deployment does not
pass. The client listener has no timeout and calls `net.Listen`.

**Why the existing lemmas are not enough.** `net` translates the type `ListenConfig` and the function `Listen`, not the method: `ListenConfig.TypeAssumptions` has no field that unfolds
`go!"Listen"`, so a program that calls the method has no step the proof rules know. The smallest one:

```go
func main() {
	var lc net.ListenConfig
	l, err := lc.Listen(context.Background(), "tcp", "127.0.0.1:2380")
	...
}
```

`net.Listen` is already modelled, and in Go it *is* this method on the zero configuration (`dial.go`: `var lc ListenConfig; return lc.Listen(context.Background(), network, address)`).

## The change

`models/net/model.go`, new:

```go
// MODEL: ListenConfig.Listen (dial.go) of a configuration with no Control function: Listen's model, of
// which Go's body is this method on the zero ListenConfig. The other fields change nothing the model
// says: KeepAlive and KeepAliveConfig are options set on the accepted connections (D24), mptcpStatus
// chooses the socket's protocol, and the listener is a *TCPListener either way. A Control function would run
// between socket(2) and bind(2): not modelled (stuck). The context is read only to look a host name up
// (lookupIPAddr returns before it for an IP literal), so with a host name Go's result depends on it (a
// cancelled one gives an error, a nil one panics); at such an address, as at every one that is not a
// literal's or an empty host's, the extension's Listen panics (listenOk; the builtin panic, not recoverable), so
// no proof covers the call. A nil lc panics; Go returns a bad address's error first.
func (lc *ListenConfig) Listen(ctx context.Context, network, address string) (Listener, error) {
	if lc.Control != nil {
		stuck()
	}
	return Listen(network, address)
}
```

`Net/Code/net.toml` (and `KvRaft/Code/net.toml`, the same model translated for that part): `ListenConfig.Listen` in `translate` and in `replaces`. In the generated `net`
this adds `ListenConfig.Listen.impl` and two fields of type assumptions: the method of `*ListenConfig`, and the method `*sysListener` gets by embedding it.

`extListen`, the stub that stands for the extension when the model is *run* as Go code, called the method that is now replaced, so it would call itself. It now has the body of Go's method
written out for `"tcp"` and the zero configuration. No proof sees it.

Not trusted: the spec `ListenConfig.Listen.spec` (`Net/Spec/net/ListenConfig__Listen.lean`), `net.Listen`'s with the configuration readable and its `Control` nil, is proved from
`net.Listen.spec`. The proof is in no `Link.lean` yet, so `etc/tcb-report.py` does not count it; it builds with the tree.

## Why it is faithful

| what differs from `net.Listen` | the model | Go |
|---|---|---|
| `Control` set | stuck: no proof covers it | runs between `socket(2)` and `bind(2)` |
| `KeepAlive`, `KeepAliveConfig` | ignored | socket options of accepted connections, which the model already leaves out (decision D24) |
| Multipath TCP | ignored | chooses the socket's protocol; the listener is a `*TCPListener` either way |
| the context, address a literal or an empty host | ignored | not read: `lookupIPAddr` returns before it |
| the context, any other host | the extension's `Listen` panics at the address: no proof covers it | a cancelled context gives an error, a nil one panics |
| a nil `*ListenConfig` | panics | panics, except that a bad address's error is returned first |
| a network other than `tcp`, `tcp4` | stuck, as `net.Listen`'s | an error, or a listener of another kind |

**Evidence.** `lc_test.go` beside this file (go test -race -count 3 passes): three contexts (nil, background, cancelled), seven configurations (extreme keep-alives, Multipath TCP on and off), `tcp` and
`tcp4`, three addresses: always a `*net.TCPListener` that accepts and reads; with the address in use, always the `*net.OpError` of `net.Listen`. A reviewer who did not write the
change measured the rows on nil configurations, host names, bad addresses, other networks and `Control`, and found the model sound with the limits above.

## What a reviewer could attack

1. A field of `ListenConfig` that changes what the listener or a connection *does*, not just its options. We found none by reading `dial.go` and `tcpsock_posix.go` of go1.27.
2. The context being read for a literal address. The test covers nil and cancelled contexts.
3. The error's text and fields: compared with `net.Listen`'s for the address in use only.

## Trust rows

