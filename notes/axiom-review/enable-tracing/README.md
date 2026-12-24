# `grpc.EnableTracing = false` in etcd's main: is it a race?

`startEtcdOrProxyV2` stores `false` in the package variable (`server/etcdmain/etcd.go:44`). grpc (v1.84.0) reads it without synchronization in three functions:
`NewServer` (`server.go:733`), `(*Server).handleStream` (`server.go:1547`), `(*clientStream).newAttemptLocked` (`stream.go:579`).

**Answer: no. In etcd's binary nothing can read the variable concurrently with this store, so upstream's code is not buggy here.** The store is also
redundant: the variable is false already.

**Measured at the store itself** (`measure.sh`; go1.27.3, linux/amd64, etcd at the pin, 3 runs): the process has **one goroutine**, main's.
None of the three functions has run, nor `NewClient`, `Invoke`, `NewStream` or `Serve`. Of grpc's root package only initializers and four functions they
call have run (`WaitForReady`, `MaxCallRecvMsgSize`, `MaxCallSendMsgSize`, `parseServiceConfig`). What runs before the store is the package initializers and `checkSupportArch`, which builds a
logger and looks at `GOARCH`. Every use of grpc therefore comes after the store, in main's goroutine or one it starts later, and `go` orders them.

**What the measurement does not cover.** It is of runs, not of all executions: an initializer that starts a goroutine only under some environment variable
would be missed. The static check (`etc/global-readers -vars google.golang.org/grpc.EnableTracing` from the package initializers) does not settle it. It reports all
three functions, through calls of function values it cannot tell apart (`sync.Once.Do` and the like), and none of those paths was seen to run.
`runtime.NumGoroutine` does not count the runtime's own goroutines.

**The other two stores** are of `true`:

- `embed/config_logging.go:234`, in `SetupGlobalLoggers`: only when `LogLevel == "debug"`. `Args` gives `--log-level=error`. Its one caller is `etcdmain/etcd.go:72`, before
  the server starts.
- `etcdmain/grpc_proxy.go:194`, in `startGRPCProxy`: the `grpc-proxy` subcommand with `--debug`. `Main` takes it only when the first argument is `gateway` or `grpc-proxy`, and `Args`'s is a flag.

Both by reading. A program that embeds etcd and calls `SetupGlobalLoggers` at debug level while it already uses grpc would race; etcd's binary does not.
