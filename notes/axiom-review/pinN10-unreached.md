# #94 N10: names-only entries of axioms no headline result reaches (2026-12-15, zeldovich-proving-2)

Same design as N1-N3 (coordinator-E 7742304004, 7742502006; option (a) 7742572960). N10 is the
`unpinned` rows (`etc/pin-baseline.txt`) of axioms that none of `etcd_safe`, `k8s_robust`,
`etcd_safe_nocrash`, `k8s_safe_nocrash` reaches (`/shared/tmp/ps2/pincheck/LIST.md`). Excluded, other
helpers' rows: the whole-initializer axioms (`wp_initialize'` of gob, gogoproto, gogo `proto`, yaml_v2,
`net.http.wp_init_first`/`wp_initialize'` and the `internal/*`, `io/fs`, `runtime`, `sync`, `syscall`,
`log` rows that only those name: the init-pin batch), every k8s package (N9/N9b), grpc's
`ServerStream` rows (G3; grpc_prometheus, N5), `proto.Equal` (N8), and the translated-entry rows of
batch T (raxos, base64, metadata, zerolog, bridge, leasehttp).

## Pinned here (the configuration is this repository's)

Each entry is goose `trusted` in its `.toml`: the package's `Assumptions` pin it to an `opaque X.impl`
(`TrustedCode/<pkg>.lean`, or the part's), `FuncUnfold` for functions, `MethodUnfold (ptr T)` (in
`T.TypeAssumptions`) for methods. Each axiom is restated over the body as `X.implOk : X.implSpec X.impl`
(`ImplOk.lean` beside the old files), `X.implSpec impl` being the old triple with `impl` in place of the
entry and the same instance arguments; the old names are theorems from them. No spec a caller uses
changed (no ledger entry); the old theorems that took no package `Assumptions` now take them
(premise-side: `os.signal.Notify.wp_proof*`, `cmp.Diff.wp_proof_eventRefs`, gogo's three and
`proto.hyps_holds`), which every caller has through its own package's `Assumptions` (`import_*_Assumption`).

| axiom (new) | was | Go | witness |
|---|---|---|---|
| `os.signal.Notify.implOkQuietSigs` | `os.signal.Notify.wp_proofQuietSigs` | `os/signal/signal.go:126` (go1.27.3) `func Notify(c chan<- os.Signal, sig ...os.Signal)` | `Notify.implOk_witness` (`Proof/os/signal/ImplOkWitness.lean`, every list): returns, giving back `sig ↦* sigs` |
| `os.signal.Notify.implOkUsr1Sigs` | `os.signal.Notify.wp_proofUsr1Sigs` | same | same witness |
| `github_com.gogo.protobuf.proto.RegisterEnum.implOkMsgType` | `.wp_proofMsgType` | `proto/properties.go:518` (gogo/protobuf v1.3.2) | `implOk_witness`: returns, giving back `ownGoState σ` (the `MsgType_value` points-to is consumed) |
| `github_com.gogo.protobuf.proto.RegisterFile.implOk` | `.wp_proof` | `proto/properties.go:605` | `implOk_witness`: returns |
| `github_com.gogo.protobuf.proto.RegisterType.implOk` | `.wp_proof` | `proto/properties.go:545` | `implOk_witness`: returns |
| `encoding.gob.Decoder.Decode.implOk` | `encoding.gob.Decoder.Decode.wp_proof` | `encoding/gob/decoder.go:195` (go1.27.3) | `implOk_witness` (`SwiftPaxos/Proof/encoding/gob/ImplOkWitness.lean`): returns a non-nil error having read nothing (the post's error branch, `data = []`) |
| `encoding.gob.NewEncoder.implOk` | `.wp_proof` | `encoding/gob/encoder.go:34` | none: the post is `ownEncoder`, i.e. the opaque `encoderTok` of `Vocab.lean`; needs a shared model of gob's vocabulary (`encoderTok`, `decoderTok`, `wireBytes`/`wireFits`) |
| `encoding.gob.NewDecoder.implOk` | `.wp_proof` | `encoding/gob/decoder.go:45` | none: the post is the opaque `decoderTok` (same shared model) |
| `encoding.gob.Encoder.EncodeW.implOk` | `.wp_proof` | `encoding/gob/encoder.go:175` | none: the post asserts `gobBytes m' bs` (the opaque `wireBytes`) with no error branch; only the axiom `wireBytes_exists` produces one (same shared model) |
| `cmp.Diff.implOk_eventRefs` | `cmp.Diff.wp_proof_eventRefs` | `cmp/compare.go:115` (go-cmp v0.7.0) | none yet: no opaque predicate, but no simple model either: a closed body must type-assert both `[]eventReference` interfaces, compare nil-ness and the elements in a loop over the typed slice points-to, and return `""` exactly when equal. Feasible, not simple; deferred |

The `?[?]` rows of the four gob axioms (an entry the gate could not name) are expected to stay or go
with the gate's run on the branch (measured in the report, not assumed).

## Not pinnable here: the configuration is Perennial's (Perennial-side items, not changed)

The standard-library packages Perennial translates are configured in Perennial
(`Perennial/Code/<pkg>.toml`); a `trusted` entry and its `opaque X.impl` (Perennial's `TrustedCode`)
would have to be added there, by Perennial's workflow (a trusted change: Upamanyu's review), and the pin
bumped. N10's rows of that kind, each with the change that would pin it:

| axiom | entry | Perennial change |
|---|---|---|
| `bytes.NewReader.wp_proof` | `bytes.NewReader` | `Perennial/Code/bytes.toml`: `trusted += ["NewReader"]` (or translate it: `&Reader{b, 0, -1}`, then prove the axiom instead) |
| `fmt.Sscanf.wp_proof` | `fmt.Sscanf` | `Perennial/Code/fmt.toml`: `trusted += ["Sscanf"]` (`SscanfWalName`, reached, is N8's) |
| `raxos.hyp.fmt.Println.wp_proof` | `fmt.Println` | `Perennial/Code/fmt.toml`: `trusted += ["Println"]` |
| `github_com.despreston.go_craq.LogDefault.wp_proof` | `log.Default` | `Perennial/Code/log.toml`: `trusted += ["Default"]` (or translate it: `return std`, `std` already trusted) |
| `github_com.despreston.go_craq.LoggerPrintf.wp_proof`, `LoggerPrintln.wp_proof` | `*log.Logger.Printf`/`Println` | `Perennial/Code/log.toml`: `trusted += ["Logger.Printf", "Logger.Println"]` (`Printf`/`Println`, the package functions, are already trusted) |
| `math.rand.Seed.wp_proof` | `math/rand.Seed` | `Perennial/Code/math/rand.toml`: `trusted += ["Seed"]` |
| `reflect.DeepEqual.wp_proof_k8s` | `reflect.DeepEqual` | `Perennial/Code/reflect.toml`: `trusted += ["DeepEqual"]` (also pins the reached `wp_proof_pgidSet`, N8's) |
| `strings.Fields.wp_proof` | `strings.Fields` | `Perennial/Code/strings.toml`: `trusted += ["Fields"]` (or translate it and prove the axiom) |
| `sync.Map.Delete.wp_proof`, `Load`, `Store` | `*sync.Map.{Delete,Load,Store}` | `Perennial/Code/sync.toml`: `trusted += ["Map.Delete", "Map.Load", "Map.Store"]` (or translate `sync.Map`, whose body is `internal/sync.HashTrieMap`) |
| `time.Time.Format.wp_proofBroken` | `time.Time.Format` | `Perennial/Code/time.toml`: `trusted += ["Time.Format"]` (a value-receiver method: `MethodUnfold Time`) |

One Perennial change can take them all (a batch of `trusted` names with `opaque` bodies in
`Perennial/TrustedCode`, no model), after which each axiom here is restated over the body as above.
