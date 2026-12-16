# #94 pinE, helper prod: producer-side pins of three error rows (2026-12-16, zeldovich-proving-2)

Three `dyn` rows whose axiom claims `Error`/`Is`/`Unwrap` of an error it returns (or passes on), with no
dynamic type the gate can fix. Branch `p2-pinE-prod/2026-12-16`. Measured with
`/shared/tmp/ps2/pinE/pinone.sh` after building each module.

## 1. `snap.Snapshotter.DBFilePath.implOk .Error`: cleared

**Change** (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/snap/ImplOk.lean`): the error arm of
`DBFilePath.implSpec` adds `∃ pe, ⌜err = interface.mkOk (ptr io.fs.PathError.ty) #pe⌝` beside `fmtErrorOk err`.
The axiom takes `[io.fs.Assumptions]` (premise only; `Code/io/fs.toml` translates `PathError.Error` and
`PathError.Unwrap` with their bodies), which pin the `Error` that `fmtErrorOk` names. `DBFilePath.wp_proof`
(the spec callers see, unchanged) drops the type fact; it takes `[io.fs.Assumptions]` too, which the server's
`Link` finds through `etcdserver.Assumptions`.

**Go evidence** (etcd fork `319645612`, go1.27.3):
- `server/etcdserver/api/snap/db.go:103-104`: the error arm returns `fileutil.ReadDir(s.dir)`'s error as it
  is. The other error, `ErrNoDBSnapshot` (`db.go:118`), comes after a successful directory read, so it is not
  this arm (the arm requires `¬ dirReadOk ss`).
- `client/pkg/fileutil/read_dir.go:47-56`: `ReadDir` returns `os.Open(d)`'s or `dir.Readdirnames(-1)`'s error
  unchanged. The deferred `dir.Close()`'s error is dropped.
- `os/file.go:389-390,410-414`: `Open` is `OpenFile(name, O_RDONLY, 0)`, which returns `openFileNolog`'s error.
  `os/file_unix.go:264-265`: that error is only ever `&PathError{Op: "open", …}`.
- `os/dir.go:69-80`: `Readdirnames` returns `ErrInvalid` only for a nil receiver, which cannot happen here
  because `Open` succeeded. Otherwise it returns `f.readdir(n, readdirName)`'s error. `os/dir_unix.go:47-169`:
  in `readdirName` mode with `n = -1`, the only error is `&PathError{Op: "readdirent", …}` (`:89`). The
  `newUnixDirent`/`lstatat` errors belong to the other modes, and `io.EOF` (`:165-166`) needs `n > 0`.

**Rows**: pinone on `snap.Snapshotter.DBFilePath.implOk` gives no finding (before: `dyn .Error` through
`fmtErrorOk > fmt.stringMethodSpec`). Built: the snap modules, `ImplOkWitness`, and the server's `Link`.

## 2. `proto.MarshalIRR.wp_proof .Error .Is .Unwrap`: superseded (pin withdrawn)

This item pinned the error to protobuf-go's `errInvalidUTF8{}`. That was false of the Lean `proto.Marshal`, which is
the translated model `models/protobuf-go` (`proto/encode.go:105-118`), whose invalid-UTF-8 error is a
`*models_lab.pbcodec.Error`. Helper marshal found it before landing; the commit was reverted on the integration branch and
never landed. The rows were then cleared by `notes/axiom-review/pinE-marshal.md` (`MarshalIRR.wp_proof` proved from the
narrower `MarshalIRR.coreOk`).

## 3. `io.MultiReader.wp_proof .Error .Is .Unwrap`: applied by the lead (9bcc8b31a9d; #16's claim closed)

**Proposed change** (tried uncommitted: the patch is `/shared/tmp/ps2/pinE/prod/item3-multireader.patch`).
- `Proof/go_etcd_io/etcd/server/v3/storage/backend/InvSnapshot.lean`: `readerStreams` takes the error predicate
  as a parameter, defaulting to today's `http.errStrOk`:
  `opaque readerStreams (r : GoInterface) (Φ : List w8 → Prop) (E : GoInterface → IProp GF := http.errStrOk) : IProp GF`,
  plus `public import Proof.errors.ErrStr`. Every other maker and taker stays as it is, through the default.
- `Spec/io/MultiReader.lean`: `io.MultiReader.spec` quantifies `(E : GoInterface → IProp GF)` last, takes
  `readerStreams rc Φ E`, and posts `http.streamReads mr _ _ E`. It states of its reader's errors the `E` that
  the caller states of `rc`'s, and nothing of their type.

**Go evidence** (go1.27.3 `io/multi.go:26-38`): `multiReader.Read` returns each reader's `Read` error as it is
(`:32-37`), and replaces `io.EOF` with `nil` while readers remain (`:27-36`). The `*bytes.Buffer` fails only with
`io.EOF`.

**Measured with the patch applied**:
- pinone on `io.MultiReader.wp_proof`: no finding (before: `dyn .Error/.Is/.Unwrap` through
  `http.streamReads > http.streamReaderOk > http.errStrOk`).
- These build with the patch: `Proof.io.MultiReader`, `rafthttp.createSnapBody` (its one caller, unchanged:
  `E` is inferred as `errStrOk` from `readerStreams rc Φ`), `io.Pipe`, `PipeWriter__CloseWithError`, rafthttp's
  `Net`/`Snapshot`/`Stream`, `SnapSendBranch`, `createMergedSnapshotMessage`, and the server's `Link`.

`Proof/net/http/Boundary.lean` needs no edit (`streamReads` already takes `E`).
