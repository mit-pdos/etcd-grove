# Known limitations of this repository's own models

What a model under `TrustedCode/`, `GooseLang/Ext/` or `models/` hides from the proofs, when it is weaker than the real code and that is accepted. A theorem about a program
says nothing about what is listed here. Perennial's own list is its `docs/KNOWN_LIMITATIONS.md` (`log.Printf` and `log.Println`, which do nothing, are there).

## zap

- **A logger that `zap.Config.Build` returns writes nothing (unsound, accepted).** The model (`TrustedCode/go_uber_org/zap.lean`, `Config.Build.impl`) returns
  `zap.NewNop()`'s logger and a nil error. etcd's own `main` builds its loggers with this method (`embed`'s `setupLogging`, `logutil.CreateDefaultZapLogger`). A proof
  does not see:
  1. a panic while an entry is formatted: an `ObjectMarshaler`, or a value logged through reflection, that panics (zap recovers one in an `Error` or `String` method);
  2. a data race between zap's encoder, which reads the logged values, and a goroutine that writes them;
  3. standard error: the text, a write that fails or blocks, the time it takes;
  4. an error of `Build` itself: an unknown encoding, an output that does not open, no level.

  ```go
  type T struct{}
  func (T) MarshalLogObject(zapcore.ObjectEncoder) error { panic("x") }
  func main() { l, _ := zap.NewProductionConfig().Build(); l.Error("m", zap.Object("k", T{})) } // Go: panics; the model: returns
  ```
  `Fatal` still exits and `Panic` still panics.

  **`--log-level=debug` would make the model wrong about the program, not only about its log.** etcd asks a logger whether `DebugLevel` is on
  (`v3rpc/interceptor.go:94`, `auth/jwt.go:118`, `auth/store.go:358`), and `SetupGlobalLoggers` then turns grpc's tracing on. With the model's logger those branches are never
  taken. The deployments' `Args` passes `--log-level=error`, where the real logger answers as the model's does. Do not change it to `debug`.

  Accepted 2026-12-24 (coordinator-E, #102 8046781140), by zeldovich's ruling that weak models of printing and logging are tolerated and get no proof effort for now.
