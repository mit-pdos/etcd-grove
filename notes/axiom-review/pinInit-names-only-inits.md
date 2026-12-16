# The init-pin batch: names-only packages' whole-initializer axioms (etcd-grove#94, 2026-12-15, branch `p2-pinInit/2026-12-15`)

The pin gate (`etc/pin-check.py`) listed five whole-initializer axioms, hand-written `wp_initialize'`
(and net/http's `wp_init_first`), whose conclusion names `init.«k»` table entries that no class they
take pins (`notes/axiom-review/initpin-opaque-impl.md`, "No witness exists in every instance"). The
route is the binarylog/etcdserver one: each `init.«k»` goose-`trusted`, its `TrustedCode` model an
`opaque init.«k».impl` (pinned by goose's `Assumptions`, `init.«k»_unfold`), an axiom
`init_k_implOk` about that body with a witness `init_k_implOk_witness` (`λ: <>, #()`), and the
initializer proved by `etc/gen-init.py` (`opaque_initfn_cfg`, through the new `initpin_cfg`).

## Converted: gob, gogoproto, gogo proto, yaml.v2

Each package is translated names (and types) only, with `imports = ["!*"]`: its `initialize'`
initializes no import (`pkgImportedPkgs := []`), runs its variables' names-only `X.init`s (goose's
`opaque`s, which `initialize'` calls directly: no table entry, nothing an instance can rebind) and its
`init`s through the function table. So the rest of the initializer translates, and the generated
`Init.lean` proves `wp_initialize'` (now a theorem taking `[<pkg>.Assumptions]`; its callers' packages'
`Assumptions` carry it, `import_<pkg>_Assumption`) over:

- `opaqueInitsOk` (the names-only `X.init`s return; the form every other names-only package of the tree
  has) with `opaqueInitsOk_witness` (each `X.init` read as `λ: <>, #()`; new, opt-in `opaque_witness`);
- `init_k_implOk` per `init`, with its witness.

| package (part) | axiom gone | axioms new | Go (`init`s, gc's numbering) | returns? |
|---|---|---|---|---|
| `encoding/gob` (main tree, for swiftpaxos and quepaxa) | `encoding.gob.wp_initialize'` | `opaqueInitsOk` (41 `X.init`), `init_{0,1,2}_implOk` | go1.27.3 `decode.go:1285` (`decOpTable` by word size: the `panic` arms of `switch intBits`/`uintptrBits` unreachable on amd64), `type.go:280` (`checkId` of the predefined wire types, fixed by the package's own initialization order; `registerBasics`), `type.go:940` (`typeInfoMap.Store` of a non-nil map). `debug.go`'s is `//go:build ignore` | yes, at every start of every program importing gob |
| `github.com/gogo/protobuf/proto` (Rabia) | `…proto.wp_initialize'` | `opaqueInitsOk` (51), `init_{0,1,2}_implOk` | v1.3.2 `duration_gogo.go:47`, `timestamp_gogo.go:47`, `wrappers_gogo.go:103`: `RegisterType` (logs a duplicate name and returns, `properties.go:545`) | yes |
| `github.com/gogo/protobuf/gogoproto` (Rabia) | `…gogoproto.wp_initialize'` | `opaqueInitsOk` (78), `init_{0,1}_implOk` | v1.3.2 `gogo.pb.go:708`: 76 `proto.RegisterExtension` (panics only on a field number already registered for the same extended type, `extensions.go:594`: the numbers 62001-67008 are gogoproto's own, each once); `gogo.pb.go:787`: `RegisterFile` (a map store) | yes. Go initializes `proto` first (an import); the translation (`imports = ["!*"]`) does not model that order, as the hand-written axiom did not |
| `gopkg.in/yaml.v2` (QuePaxa) | `gopkg_in.yaml_v2.wp_initialize'` | `opaqueInitsOk` (15), `init_0_implOk` | v2.4.0 `resolve.go:20`: stores at constant indices < 128 into `resolveTable` (256 bytes), fills `resolveMap` | yes |

The frame (`{True} … {RET #(); True}`): each body writes only its package's own variables (names-only,
not allocated in the model) and, for gogo's, `proto`'s registries, of which no proof owns anything
(Rabia's registration specs, the hypotheses `proto.Hyps`, frame only `ownGoState`). The hand-written
axioms claimed the same of the whole initializer.

Rows: `wp_initialize'` of the four packages leave the trust base (and `etc/axiom-tok-allow.txt`'s four
`trunc` lines); `opaqueInitsOk` and the nine `init_k_implOk` enter it (collections swiftpaxos and quepaxa:
gob's; quepaxa: yaml's; rabia: gogo's). Pin gate: the nine `unpinned … wp_initialize' …init.«k»` rows go.
Files: `Code/encoding/gob.toml`, `QuePaxa/Code/gopkg_in/yaml_v2.toml`, `Rabia/Code/github_com/gogo/
protobuf/{proto,gogoproto}.toml` (`trusted`); `TrustedCode/encoding/gob.lean`, `QuePaxa/TrustedCode/
gopkg_in/yaml_v2.lean`, `Rabia/TrustedCode/github_com/gogo/protobuf/{proto,gogoproto}.lean` (the opaques,
each with its Go); empty `ManualProof` modules; `etc/gen-init.py` (`initpin_cfg`; the four packages out of
the parts' `hyp_inits`, gogo's into rabia's `pkgs`, gob a root and in swiftpaxos's `main_gen`).

## Not converted: net/http (`net.http.wp_init_first`, `net.http.wp_initialize'`, the part `Net/`)

Its unpinned rows are not net/http's own only: besides `net/http.init.0` (`http2.go:37`, names-only) and
`init.1` (trusted, `Net/TrustedCode/net/http.lean`), they are entries of its import closure (`runtime.init.*`,
`syscall.*`, `internal/poll.*`, `os.checkPidfd`, `log.init.0`, ...), reached because the axioms' conclusion
is net/http's whole `initialize'`, which runs its 23 imports' initializers. Pinning `init.0` alone removes
one row of 25; the others go only when net/http's `initialize'` is proved over its imports' proved
`wp_initialize'_lb` (each taking its own `Assumptions`, which pin them). That proof is the planned L2 step 6
(the axioms' own docs), not a pin:

- `wp_init_first`'s post (`initFirstRes`) and the fact `httpEnv` hold points-tos of variables that are
  names-only today, which no per-variable axiom with a `True` post can give: `testHookServerServe` (no
  initializer: no `X.init`, nothing allocates it), `ServerContextKey`/`LocalAddrContextKey`
  (`&contextKey{…}`), `aLongTimeAgo` (`time.Unix(1, 0)`), the pools `bufioWriter2kPool`,
  `bufioWriter4kPool`, `bufioReaderPool` (zero `sync.Pool`s whose `isPool` predicates the axiom chooses),
  `errTooLarge`, `NoBody`. The honest route translates them (goose `translate`, a translation change, no
  trust) so that the proof allocates them and chooses the pools' predicates by `init_Pool`; the remaining
  ~100 names-only `X.init`s go under `opaqueInitsOk`, `init.0` under `init_0_implOk` (trusted opaque),
  `init.1` is stepped through its model.
- `wp_init_first` and `wp_initialize'` both become theorems (the first-init form and the standard one, as
  net/rpc's `InitFirst.lean`/`InitLinked.lean`, issue #61), net/http leaves `NET_AXIOM_INITS`.

Left for that step; no axiom changed here.
