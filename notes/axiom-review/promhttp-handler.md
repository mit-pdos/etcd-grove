# `promhttp.Handler` (axiom `promhttp.Handler.implOk`) and the trusted `serveVars` (2026-12-26)

**Survives.** Approved by coordinator-E (#102, comments 8088818225 and 8093745918). The reviewer had used `embed.metricsRights` in an earlier audit and wrote neither text.
Go: `examples/axiomcx/promhttphandler` (go1.27.3, client_golang v1.24.1).

## What is claimed

- `promhttp.Handler()` returns a handler that is not nil, for a caller with `embed.metricsRights`, which it uses up.
- Of `serveVars`, the handler of `/debug/vars`: that it is a function. Its body is opaque and has no axiom.

## Can `Handler()` panic?

In Go, yes. Under the precondition, no.

| Panic | In Go | Excluded by |
|---|---|---|
| our name registered with other help, labels or constant labels, or in a collector of several descriptors | run | `metricsRights`: no registered collector has either ID, so by the registry's invariant none has either name |
| an equal descriptor registered by a collector that is not a `*CounterVec` (`http.go:445`) or a `Gauge` (`:458`): the type assertion | run | the same |
| our name registered, then unregistered: the registry keeps the name | run | the same: the registration used the right up, and `Unregister` has no spec. One must not give the right back |
| `DefaultRegisterer` nil, or one that refuses | run | `promInit`: the variable is read-only and holds the default registry |
| `checkLabels`, `MustCurryWith`, `WithLabelValues` | read | constants: the vector has the one label `code` |

A second call does not panic in Go. The axiom does not cover it: the first one used the rights up. It matters for a member with a metrics address (`embed.serveMetrics`).

## Who has the rights

They are two exclusive elements of the registry's ghost map, allocated once in each boot (`Stage1.regKeys_allocPromhttp`), and `promInit` ties the map to the default registry.
The IDs that a running registry gets from `Handler()` are `descId` of the two names, and only those (`TestIDs`).

## What callers use

Only "not nil": `ServeMux.Handle` needs no more. No proof can serve `/metrics` or `/debug/vars`: `mux_handlerOk_spec` asks for `handlerFor` of every registered handler, and
nothing gives it for these two. **No proof may need to run `serveVars`**: `etc/stdlog-check.py` pins its two definitions and fails on a new declaration about it in a module that a result
imports. No result imports the proofs of these two handlers yet (2026-12-26): until the deployment runs etcd's own `main`, `promhttp.Handler.implOk` is in no trust report either.

## Not tried

A proof over the real body of `Handler()`; another version of client_golang; what `/metrics` and `/debug/vars` answer.
