# Does anything serve `http.DefaultServeMux`?

`net/http/pprof`'s initializer, which the model leaves out (`etc/omitted-inits.txt`), registers handlers on `http.DefaultServeMux`.
Coordinator-E asked for a mechanical check that nothing in the deployments' closure serves it, through a nil handler
or otherwise (#102, comments 8028614146 and 8039245368).

`etc/global-readers/run-default-mux.sh member|k8s|etcdmain`, at the pins of `examples/go.mod` (or `examples/k8s/dist/go.mod`),
go1.27.3 (2026-12-24), asks two questions about every function reached from the programs' entry points (goroutines, interface
calls and function values included):

1. Which functions load the variable? Only `net/http.serverHandler.ServeHTTP`, which does so exactly when the server's `Handler` is nil.
   It is excepted by name in the script, and printed.
2. Can an `http.Server` be built and used with its `Handler` unset or nil (`field.go`)? **None**: every one is given a non-nil
   handler where it is built.

| run | entry points | loads elsewhere | servers built, all with a handler |
|---|---|---|---|
| `member` | etcd's members, orchestrators, client machines, the read-launch programs | none | 1 (`http.Serve`) |
| `k8s` | the same members, k8s's orchestrators and nodes | none | 1 |
| `etcdmain` | etcd's own `etcdmain.Main`, all its subcommands included | none | 5 |

The control, `http.ListenAndServe`, which passes its caller's handler on, is reported by both checks. `go test` runs the tool on toy
packages where the field is left unset, set late, reset, or nil through a parameter or a result.

Not seen: loads, stores and calls through reflection, `unsafe`, assembly and `linkname`. Not covered: the single-process programs
(`examples/etcd/all`, `examples/k8s/all`).
