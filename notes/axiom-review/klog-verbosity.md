# klog's verbosity is 0 in the verified programs (2026-12-28)

`klog.Verbose.Infof.spec` and `klog.Verbose.InfoS.spec` are proved over klog's translated bodies for a **disabled** `Verbose`
(`v.enabled = false`), which returns at once and reads neither the format nor the arguments. `klog.V.spec` says that `V(l)` is
disabled for `l > 0`, from klog's init fact (`klogInit`, `Proof/k8s_io/apiserver/pkg/storage/etcd3/Base.lean`: `verbosity` and
`filterLength` are 0, `logger` is `nil`). Until then the two were axioms, over any `Verbose`.

**Not covered**: a program that raises klog's verbosity (`-v`, `-vmodule`), whose `Infof` and `InfoS` format and write.

klog v2.140.0, k8s.io/apiserver from the fork the programs build (`upamanyus/kubernetes`, `ef23adaea1b3`). Line numbers are `klog.go`'s unless another file is named.

## The init fact against Go's `init`

goose's `init.0` (`klog.go:426`) is translated, and its spec (`Spec/k8s_io/klog/v2/init__0.lean`) proved, since 2026-12-28; until
then it was a trusted model that did nothing (called `init.1` here by mistake: that is `klog_file.go:52`, the host's name). On what `V`, `Infof` and `InfoS` read of `logging`, it
agrees with Go:

| Field | Read at | What Go's `init` does |
|---|---|---|
| `verbosity` | 1410 | `setVState(0, nil, false)` (434) stores 0 (589, 602) |
| `filterLength` | 1416 | the same call stores 0 (591, 601: the length of a nil filter) |
| `logger` | 1372 | not written |

`commandLine.Var(&logging.verbosity, "v", ...)` and the one for `vmodule` (444, 451) register the flags and read the default as a
string; they set nothing. A disabled `Infof` (1480) or `InfoS` (1496) reads `v.enabled` only.

## The translated calls

| Call | Level |
|---|---|
| `block_logger.go:71` `InfoS` | 3 |
| `compact.go:60` `Infof` | 4 |
| `compact.go:250` `Infof` | 4 |
| `store.go:478` `Infof` | 4 |
| `store.go:620` `Infof` | 4 |
| `store.go:821` `Infof` | 4 |
| `store.go:1314` `Infof` | 4 |
| `watcher.go:320` `Infof` | 4 |

All are in `k8s.io/apiserver/pkg/storage/etcd3`; `Code/` has no other call of the two. None is at level 0.

The proofs use five of them (`compact.go`'s two, `store.go:478` and `620`, `block_logger.go:71`); the other three are in functions with no proof
that uses these specs.

## Nothing sets the verbosity

After `init`, only `Level.Set` (248) and `moduleSpec.Set` (310), the setters of the flags `v` and `vmodule`, and the restore of a captured state (652) change
these fields. Searched: the files `go list -deps` compiles (go1.27.3), standard library left out.

- **`examples/k8s/dist` and `examples/k8s/all`** (846 packages, 4618 files): no use of `klog.InitFlags`, `SetLogger`, `SetLoggerWithOptions`,
  `SetSlogLogger`, `ClearLogger` or `CaptureState`; no call of `flag.Parse`, of klog's flags or of `flag.Set`; `k8s.io/component-base/logs` is not
  among the packages; klog is never imported under another name, nor is an older klog or glog.
- **The etcd members that run beside them** (`examples/etcd/dist/...`, 392 packages), separate processes: neither klog nor component-base is among
  the packages.

Test files are not part of these programs (`examples/k8s/daemonset/dsmain/dsmain_test.go` calls `klog.SetLogger`).

## `Background` (2026-12-28)

`klog.Background.spec` (some `Logger`, and nothing about its methods) is proved over the translated body (`contextual.go:177-185`), which reads:

- `logging.loggerOptions.contextualLogger`: `false`, the zero value. `init.0` does not write `loggerOptions`; only `SetLoggerWithOptions`
  (`SetLogger` calls it), `ClearLogger` and the restore of a captured state do, and the search above finds no call of them.
- `klogLogger`: its initializer, `logr.New(&klogger{})`, is translated and runs in klog's (until then a skipped variable).
  `logr.New` (logr v1.4.4, `logr.go:213`) stores the sink and calls its `Init` with `runtimeInfo`, `RuntimeInfo{CallDepth: 1}`
  (logr's init fact, `logrInit`); `klogger.Init` (`klogr.go:51`) adds it to the sink's own `callDepth`.
