# Changes to Perennial this repository needs

A running list of the Perennial changes (Goose, the standard-library models and specs, the proof
framework) that proofs here are waiting on or working around. Each is a general change, designed
and reviewed on its own on a branch off Perennial's `lean` and landed by Perennial's workflow
(CLAUDE.md, "Changes to Perennial"); never a change shaped by one proof. Add an entry when a
proof hits a limitation (with the local workaround); move it to "Landed" with the Perennial commit
when the pin reaches it, and drop the workaround.

Each entry: what is missing, who needs it, the workaround here, the proposed change, status.

Started 2026-10-22 with the Kubernetes etcd3 store survey (`notes/k8s-etcd3-plan.md`, branch
`k8s-etcd3-goose`, `notes/k8s-etcd3-goose.md` there). Earlier limitations are recorded where
they were found (`notes/STATUS.md`, `notes/decisions.md`) and not yet collected here.

Perennial pin at the start: `a39a3d14c` (Perennial's `lean` head on 2026-10-22).

## Open

### `crypto/x509`'s package initializer has no configuration (2026-12-28, etcd's `AuthInfoFromTLS`)

- **Where.** `Code/crypto/tls.toml` does not import `crypto/x509`, which Go's `crypto/tls` does, so every program here that initializes
  `crypto/tls` leaves out x509's initializer, and nothing says so. For the same reason `tls.ConnectionState` (its fields name `*x509.Certificate`),
  and grpc's `credentials.TLSInfo` over it, are axiomatized types, whose generated points-to is a `sorry`.
- **Who needs it.** etcd's `authStore.AuthInfoFromTLS` declares a `TLSInfo` variable before its checked assertion, even for a peer with no TLS, so
  a proof of its body would rest on that `sorry`. It stays trusted (`authStore.AuthInfoFromTLS.implOk`).
- **What it takes.** `crypto/x509` in the `imports` of `tls.toml`; about 90 `[[skip]]` entries with reasons for x509's variables (literals, `errors.New`,
  `godebug.New`, and `mustNewOIDFromInts`, which panics in general, of a constant); its two `init` functions translated and proved (`constraints.go`
  fills `dnsCompareTable`; `root_linux.go` does nothing unless on Android). Not done: too much trusted configuration for one simple axiom
  (2026-12-28). A draft that does not build: branch `zp3-authtls/2026-12-28` (local).
### What `go_humanize.Bytes` would need to be proved over its body (2026-12-28, #102 item 12)

- **Where.** `go_humanize.Bytes.implOk` (`Proof/github_com/dustin/go_humanize/Bytes.lean`): `Bytes(s)` returns some string. An axiom about an opaque body, because
  go-humanize v1.1.0's `humanateBytes` (`bytes.go:78`) cannot be proved panic-free with today's models. Checked by reading, no proof tried. Three things are missing:
  1. **A bound on the index.** `sizes[int(math.Floor(math.Log(s)/math.Log(1000)))]` must stay in `0..6`. `math.Log`'s spec gives the exact bits of the portable algorithm, except
     where the fraction equals the rounded `sqrt(2)/2` (`math.logDomain`): there the model of `archLog` returns any `float64`, because the amd64 assembly takes its other branch.
     Twelve `uint64` values convert to that fraction, the smallest `6369051672525773`, so for them the index is not bounded. Needed: at that fraction too, `archLog`'s result is
     close to the logarithm. Elsewhere the bound would still need an accuracy lemma for `portableLog`, which Perennial does not have (`LogBounds.lean` bounds intermediate values only).
  2. **`math.Pow` and `math.Pow10`.** `Pow`'s spec says "some `float64`"; `Pow10` has none. No panic depends on their values (`countDigits` terminates on any `int64`), so `Pow10` needs only
     the same weak spec.
  3. **`fmt` for floats.** No spec covers `%f`, and the format is computed: `Sprintf("%%.%df %%s", digits)`.
- **Proposed change.** Independent of this proof: `%f`/`%e`/`%g` in `fmt`'s model, and a model of `archLog` at that fraction that says what the assembly computes. Not started.
### `crypto/x509`'s package initializer has no configuration (2026-12-28, etcd's `AuthInfoFromTLS`)

- **Where.** `Code/crypto/tls.toml` does not import `crypto/x509`, which Go's `crypto/tls` does, so every program here that initializes
  `crypto/tls` leaves out x509's initializer, and nothing says so. For the same reason `tls.ConnectionState` (its fields name `*x509.Certificate`),
  and grpc's `credentials.TLSInfo` over it, are axiomatized types, whose generated points-to is a `sorry`.
- **Who needs it.** etcd's `authStore.AuthInfoFromTLS` declares a `TLSInfo` variable before its checked assertion, even for a peer with no TLS, so
  a proof of its body would rest on that `sorry`. It stays trusted (`authStore.AuthInfoFromTLS.implOk`).
- **What it takes.** `crypto/x509` in the `imports` of `tls.toml`; about 90 `[[skip]]` entries with reasons for x509's variables (literals, `errors.New`,
  `godebug.New`, and `mustNewOIDFromInts`, which panics in general, of a constant); its two `init` functions translated and proved (`constraints.go`
  fills `dnsCompareTable`; `root_linux.go` does nothing unless on Android). Not done: too much trusted configuration for one simple axiom
  (2026-12-28). A draft that does not build: branch `zp3-authtls/2026-12-28` (local).

### `slices.Compact` is not translated (2026-12-24, real start-up)

**Done (perennial#779, in the pin since `3fb1bba0f`; linked here 2026-12-28, p2-mainlibs: `slices.Compact.spec_holds`).** Was:
`logutil.mergePaths` (`client/pkg/logutil/zap.go`), so `MergeOutputPaths` and `embed.Config.setupLogging`, calls `slices.Compact`, which
Perennial's `slices` configuration does not list. Goose refuses it as it stands (tried 2026-12-24, by adding it to the configuration):
`copy of E between two memory places (s[k] = s2[k2]); the semantics copies by value, but gc does not when the two sides partially
overlap (docs/design/unsafe-memory.md, R4)` at `slices.go:380`. That is the only refusal: the rest of the body is `==`/`!=` on elements, reslicing
and the builtin `clear` on a slice, which Goose translates (`clear_slice`, `Perennial/Golang/Defn/Slice.lean`). Workaround: none; the
proofs of `mergePaths` and of what calls it take its spec on `[]string` (`Spec/slices/Compact.lean`) as a hypothesis, which
`etcdmain.config.parse.wp_linked` keeps. Proposed: translate `Compact`, either by Goose accepting a copy between two elements of slices of
the same element type (two elements of one array coincide or are disjoint; only `unsafe` makes slices whose elements partially overlap) or by a source overlay that copies through a local
variable, and prove its spec for any comparable element type.
### context: `AfterFunc` has no spec (2026-12-27, #102 item 6; proved here, upstreamable)

`context.AfterFunc` and its context's `cancel` are translated, and had no spec. `EtcdServer.Attach` calls it. Proved here over
Perennial's `cancelCtx`, on no axiom: `Spec/context/{AfterFunc,afterFuncCtx__cancel}.lean`, `Proof/context/`. General fix: move them
to Perennial's `Proof/context/`.
`etcdmain.config.parse.wp_linked` keeps. Proposed (2026-12-25), the smallest general fix, in goose's guard
only (`goose/modelcheck`, `sameBase`; no change to the semantics): two element places have the same base also when one's slice is a local variable
defined once as a reslice of the other's (`s2 := s[k:]`), neither being assigned again nor having its address taken in the function. Then both places are elements of one array at
whole multiples of the element's size, so they coincide or are disjoint, and gc's `Move` is right. It must come with a rejected test for `s2` reassigned. `Compact` and
`CompactFunc` (the same statement) then translate as they are; their specs are to be proved for any comparable element type. The guard is trusted, so this needs review. Not enough:
"both sides are elements of slices of the same type" (proposed here on 2026-12-24) is unsound, because two `unsafe.Slice`s of a pointer-free struct can partially overlap.
The other way, a source overlay that copies through a local variable, needs no change to goose but keeps an edited copy of the function.

### fmt: `%q` of a `[]string` (2026-12-24, real start-up; proved here, upstreamable)

`fmt.Sprintf(… "%q", valids)` with a `[]string` prints it through `printValue`'s slice case, by reflection, and Perennial's
`Sprintf.spec` covers no such argument (`fmt.isArg`). `etcdmain.newConfig` formats two usage texts so. Nothing of the translated code is
stuck on it: the slice case, `handleMethods` of a `string`, `printValue` at a depth above 0 and `reflect.Value.Interface` of a string
only lacked specs. Proved here: `Proof/fmt/SprintfOne.lean` (`fmt.wp_Sprintf_one`: `Sprintf` of a text and one directive, from the
triple of its one `printArg` call, any argument), `Proof/fmt/PrintStrs.lean`, `Proof/fmt/SprintfStrs.lean`. General fix: a slice
case in `fmt.isArg` and in Perennial's `printValue` spec, from these proofs.

### A spec of `strings.ContainsRune` (#102 item 11, 2026-12-23)

Perennial translates `strings.ContainsRune` and has no spec of it. semver's `containsOnly` calls it, so
`Spec/strings/ContainsRune.lean` here has one, proved over `strings.IndexRune`'s. It belongs in Perennial.
### `flag`'s and `pkg/v3/flags`' start-up path: `slices.SortFunc`, `ParseUint`/`ParseInt`, `ParseDuration`, `ToUpper`, `ReplaceAll` (2026-12-24, real start-up)

- **`slices.SortFunc` over a comparison right only on the slice's elements.** Perennial's spec asks the comparison to be right on every value
  of the element type; one that dereferences pointers (`flag.sortFlags`) is right only on the slice's elements. Workaround: copies of the
  sort's proofs relative to a predicate (`{Spec,Proof}/slices/*CmpFuncOn.lean`, `SortFuncOn.lean`, `Proof/slices/SortOn{Defs,Lemmas}.lean`).
  General fix: state Perennial's specs that way; its present ones are the case `P := True`.
- **`strconv.ParseUint` in base 0.** Perennial's spec covers bases 2 to 36; `flag`'s integer values parse in base 0. Workaround:
  `ParseUint.specBase0`, on a number's decimal text (`{Spec,Proof}/{internal/strconv/ParseUintAtBase0,strconv/ParseUintBase0}.lean`).
  `ParseInt` in base 0 is missing the same way (`flag.intValue.Set`, `int64Value.Set`: not proved).
- **Done (pin `9d4e66fab`, 2026-12-25; perennial#772).** Perennial translates and proves the three; `specText`, `specAscii` and `specByte` are cases of its specs
  (`Proof/time/ParseDuration.lean` for the first), linked 2026-12-28 (p2-mainlibs: `Proof/{strings/Std,time/ParseDurationText}Linked.lean`). Was: **`time.ParseDuration`, `strings.ToUpper`, `strings.ReplaceAll` are not translated.** `flag.durationValue.Set` and `flags.FlagToEnv` (so
  (`Proof/time/ParseDuration.lean`, `Proof/strings/{ToUpper,ReplaceAll}.lean`), linked in `etcdmain`'s `ParseLinked.lean`. Was: **`time.ParseDuration`, `strings.ToUpper`, `strings.ReplaceAll` are not translated.** `flag.durationValue.Set` and `flags.FlagToEnv` (so
  `setFlagFromEnv`, `SetFlagsFromEnv`) are proved from specs of them taken as hypotheses (`Spec/time/ParseDuration.lean`,
  `Spec/strings/{ToUpper,ReplaceAll}.lean`) and are not linked. General fix: translate and prove the three. `ToUpper`'s path for strings
  that are not ASCII calls `Map`, whose `Grow(len(s)+utf8.UTFMax)` can overflow (as `ToLower`'s).

### `syscall.Environ` over a primitive `envAt` (2026-12-24; prepared, not proposed yet)

- **Gap.** Perennial's `syscall` models `Getenv` over `envGet` (the operation `Getenv` of the extension named `os`) but not `Environ`;
  its body reads `envs`, an arbitrary list, so `os.Environ` and `os.Getenv` could disagree. `os.Environ` is names-only.
- **Needed by.** etcd's `pkg/flags.SetFlagsFromEnv` and `verifyEnv`: the flags come from `os.Getenv`, the warnings from
  `os.Environ`. The minimal program: `examples/osfs/envagree`.
- **Workaround here.** This repository's own `syscall` and `os` (project `bboltfs`) have the model and the translation, proved
  (`Spec/syscall/Environ.lean`, `Spec/os/Environ.lean`), over `fsExt`'s new operation `EnvAt`.
- **Proposed change.** The same Go model in `goose/model/overlay/syscall/env.go` over a stub `envAt` whose trusted model is
  `ExternalOp "os" "EnvAt"` (stuck without such an extension, as `envGet`), `os.Environ` translated, `env_test.go` extended,
  witness `goose/testdata/examples/envagree`. As for `envGet`, its specs stay here, where the extension is.
- **Status.** One commit off Perennial `cef3bd01c`, kept as a patch, unpushed (coordinator-E: its own PR).
### `os.Environ` and `os.Getenv` do not agree in the model (2026-12-24, etcd's real start-up path)

- **Gap.** `syscall.Environ` returns `envs`, which `runtime_envs`'s model fills with arbitrary strings; `Getenv` reads the OS extension's environment
  (`envGet`). A program that finds no `K=...` in `os.Environ()` learns nothing about `os.Getenv("K")`, where Go reads both from one list.
- **Needed by.** etcd's `flags.SetFlagsFromEnv` (`pkg/v3/flags`), and the check of `ETCD_*` variables before `etcdmain.Main`.
- **Workaround here.** None yet; a program can test each name with `os.Getenv`.
- **Proposed change.** `Environ` modelled in Go over a primitive `envAt(i)` (`ExternalOp "os" "EnvAt"`), as `Getenv` is over `envGet`; the extension keeps the
  environment as a list, with `Getenv`'s value defined from it by `copyenv`'s rule. `runtime_envs` stays arbitrary. Text:
  `notes/real-startup-plan.md`, section 11. Status: not proposed yet.

### `fmt`'s model does not format maps (2026-12-23, the audit of axioms about translated bodies, F12)

- **Gap.** `Errorf` runs the model printer (`printmodel.go`), whose `visitKind` calls `notModelled()` for an argument whose kind is neither a
  string nor an integer. A map is one, so `Errorf` of a map under `%v` is stuck in the model, where Go prints it. The translated `printValue`
  does not help: on a map it goes through `internal/fmtsort.Sort`, which is stuck too.
- **Needed by.** `cache.wp_Errorf_setArgs` (`Proof/k8s_io/client_go/tools/cache/ErrorfSet.lean`, for `storeIndex.addIndexers`) and
  `appslisters.wp_Errorf_labelArgs` (`Proof/k8s_io/client_go/listers/apps/v1/ErrorfLabels.lean`, for `GetPodDaemonSets` and
  `GetHistoryDaemonSets`). Both axioms promise a return where the model has none, and wait for this. No closed theorem rests on them.
- **Also** (2026-12-24, p2-su-gate): `Sprintf("feature gates: %v", f.enabled)`, the last log of featuregate's `SetFromMap`
  (`pkg/featuregate/feature_gate.go:246`). `f.enabled` is an `atomic.Value`, a struct holding the map: `printValue` is stuck one step earlier,
  at `reflect.Value.Field` (its model is `Stuck()` for a field in range, `goose/model/overlay/reflect/format_struct.go`), then at `fmtsort.Sort`.
  No axiom: `SetFromMap.wp_proof` takes the call as a law (`featuregate.sprintfEnabled.law`), a hypothesis of
  `etcdmain.startEtcdOrProxyV2.wp_linked`. A change of etcd's log line to `%s` of `f.String()` would avoid it. Same at Perennial cef3bd01c.
  The printer tries no method of the argument first (`atomic.Value` has no `Error`, `String` or `Format` in its value method set), so nothing
  short of the struct case is reached. Two general models are missing: (1) `reflect.Value.Field`, which needs in `reflectcore` a field's type,
  offset and whether it is exported or embedded (the read-only flag); (2) `internal/fmtsort.Sort` on a map: its length and its iteration in some
  order. The call cannot be left out by the choice of arguments: the deployment's command line always sets `--feature-gates` (`mainArgs`).
  No axiom: `SetFromMap.wp_proof` took the call as a law (`featuregate.sprintfEnabled.law`), and was not linked. A change of etcd's log line to
  `%s` of `f.String()` would avoid it. Same at Perennial cef3bd01c.
  **Provable since the pin `efe7be682`** (2026-12-27; perennial#775, #780): `Sprintf` of a map, of a struct of exported fields and of an
  `atomic.Value` under `%v` has a spec (`fmt.wp_Sprintf_atomicValue`; map keys strings, booleans and integers, at most 2^62 entries), so etcd's
  line stays as it is; it is proved (`featuregate.wp_sprintfEnabled`), and `SetFromMap` and `Set` are linked with no law. `Errorf` runs the model printer, so its gap above stays.
- **How known.** Lean: `visitKind` of a map reaches `Panic "not modelled"`. Read: that `Errorf` under `%v` reaches `visitKind`.
- **Workaround here.** The two axioms, kept as they are: their callers pass maps under `%v`, so a premise that excludes maps leaves them
  without a spec.
- **Proposed change.** Model map formatting in Perennial's `fmt` (the printer's map case, with the keys in `fmtsort`'s order) and give `Errorf`
  a spec that takes the map's ownership; the two axioms are then proved from it. Status: not proposed yet.

### A `sync.Mutex` at names chosen before it is initialized; a frame through a named existential (2026-12-15, the `sync.Mutex` port)

- **Gap.** Since Perennial `b2c4e69a6` (`sync.Mutex` verified, ghost-name-indexed `isMutex γ m R`/`ownMutex γ m`),
  `sync.init_Mutex` allocates the mutex's names itself (`… ={E}=∗ ∃ γ, isMutex γ m R`). An object whose names
  record is fixed before its mutex is initialized, and whose invariants hold the lock token across operations
  (bbolt's `rwlock`, names `BNs.rwl`; the backend's batch lock, `BNames.mu`), cannot record the names the
  mutex will get. Also: `iframe` does not instantiate an existential under `named` (`"*" ∷ (∃ γ, …)`, the form
  the port gives a mutex's named conjunct), so a concrete `isMutex γ …` does not frame into it.
- **Needed by.** bbolt's `Open`, the backend's `newBackend` (`NewAlloc.lean`); the named conjuncts everywhere.
- **Workaround here.** `Proof/sync/MutexNames.lean`: `sync.mutexFresh γ`/`mutexFresh_alloc` (the four ghost cells
  `init_lock` allocates), `sync.init_Mutex_at γ R E m`, `isMutex_convert(_at)` (the same lock with an equivalent
  resource), proved over Perennial's `internal/sync` definitions. For framing: repack with
  `ihave #H := Iris.BI.exists_intro (Ψ := fun γ => sync.isMutex γ _ _) _ $$ H`.
- **Proposed change.** Add `init_lock_at`/`init_Mutex_at` (names given) and `isMutex_convert` to Perennial's
  `internal/sync`/`sync` Base; make `iFrame` see through `named` for existentials (a `Frame` instance for
  `named s (∃ x, Φ x)`). Status: not proposed yet.

### `strings.Trim` is names only; a slice-to-array conversion has no rule (2026-12-28, `netutil.normalizeHost`)

(Replaces the entry "`net` and `net/netip` with their bodies" of 2026-12-12: both are translated here since, and `netutil.normalizeHost` is proved over them.)

- **`strings.Trim`.** `normalizeHost` calls `strings.Trim(host, "[]")`; `Perennial/Code/strings.toml` did not list `Trim`.
  **Landed** (2026-12-28, perennial#782, Perennial `0ebe4e17c`; this repository's pin): `Trim`, `TrimRight`, `trimRightByte`, `trimRightASCII`,
  `trimRightUnicode` with their bodies, and `strings.Trim.spec` (`Trim s cutset` is `strings.trim s cutset` for an ASCII
  `cutset`; the same for `TrimRight`). Nothing trusted. `netutil.normalizeHost`'s proof takes the spec.
- **`[N]T(s)`.** Perennial's semantics has no rule for the conversion of a slice to an array (Go 1.20), so `netip.AddrFromSlice`
  (`net.IP.String`) is stuck. **Workaround here.** A Go model of `AddrFromSlice`, `models/net/netip/model.go`: the same code with the array
  written as a literal of the slice's elements. **Proposed change.** A rule: panic if `len(s) < N`, else load the first `N` elements into an
  array value; the model then goes. Not started.

### A sum over a duplicate-free sublist (2026-12-09, #90 C′ step 2)

- **Gap.** No lemma (core, Batteries, Perennial) that `(l1.map f).sum ≤ (l2.map f).sum` for duplicate-free `l1`
  whose elements are `l2`'s (`l2` duplicate-free, `f : α → Nat`); nor `List.Nodup.map` for an injective function.
- **Needed by.** The lessor's item-map cost (`lease.itemCost`: a map's keys bound any of its keys' cost).
- **Workaround here.** `lease.sum_map_le_of_nodup_subset` and `lease.nodup_map_leaseItem` (`InvLessor.lean`).
- **Proposed change.** Both in Perennial's `Std/` list lemmas, with `GMap`'s `domList` corollary (a submap's
  domain sums to at most the map's). Status: not proposed yet.

### `Pos.Countable Rat` (2026-12-08, #90 S5)

- **Gap.** Perennial (and Iris) have `Pos.Countable` for `Nat`, `Int` and products but not `Rat`; a ghost
  mono-list of real times (`monoListLbOwn` over `List Rat`) needs it.
- **Needed by.** `etcd_dist.validUntil` (`Proof/.../examples/etcd/dist/LeaseValidUntil.lean`).
- **Workaround here.** A local instance `countableRat` there (through `(num, den)`, as `old/bbolt`'s).
- **Proposed change.** The same instance in Perennial's `Std/Countable.lean`. Status: not proposed yet.

### `math/bits.Div64` has no spec (2026-12-06, #90 S5 stage B)

- **Gap.** Perennial translates `math/bits.Div64` (`Perennial/Code/math/bits.lean`) but has no spec of it
  (`Mul64` has one). The fork's `ServerConfig.LeaseLocalAckWindow` computes `⌊D·900000/1100000⌋` with
  `bits.Mul64` and `bits.Div64`.
- **Workaround here.** `math.bits.Div64.spec` (`Spec/math/bits/Div64.lean`: at `hi < y`, the quotient and
  remainder of `hi·2^64 + lo` by `y`, Go's documented behaviour), assumed by the named interim axiom
  `math.bits.Div64.interim_wp_proof` until 2026-12-07; since then **proved here** over Perennial's translation
  (`Proof/math/bits/Div64.lean`, with `LeadingZeros64`'s spec and proof over Perennial's `Len64`,
  `Spec/math/bits/LeadingZeros64.lean`, `Proof/math/bits/LeadingZeros64.lean`; linked in
  `Proof/math/bits/Div64Linked.lean`). No axiom remains; the proofs can move to Perennial as they are (they use
  only Lean core and Perennial).
- **Proposed.** A `Div64` spec in Perennial beside `Mul64`'s, proved over the translation (the long
  division by 32-bit digits).
- **What the proof needs** (checked 2026-12-07, lease-s5b). The translation is complete: `Div64.impl` is Knuth's
  algorithm D in base 2^32. It panics on `y == 0` and `y <= hi` (the precondition excludes both), normalizes by
  `s = LeadingZeros64(y)` (64 − `Len64`, which has a spec, `Perennial/Proof/math/bits/Len64.lean`), and takes two
  digit steps (`q1`, `q0`). Each step is a `for` loop that corrects the estimate (`q ≥ 2^32 || q·yn0 > 2^32·rhat
  + un0`: `q--`, `rhat += yn1`, break once `rhat ≥ 2^32`). The proof needs a `LeadingZeros64` spec, a loop invariant
  for each correction loop (at most two iterations, with the estimate bounded below by the true digit and above by
  it plus 2), and the 128-bit arithmetic of the normalization and the remainder's shift back. All of it is pure
  `uint64` reasoning (`word`/`bv_decide` per step). (2026-12-07, lease-local) Done here as described: no
  termination argument is needed (WP is partial), and the break case needs only `q̂ ≤ 2^32` after a correction
  (the estimate is at most `2^32 + 1`).
- **Status.** Open as a Perennial change only (moving the two specs and proofs beside `Mul64`'s, on a branch off
  Perennial's `lean`); nothing here depends on it.

### `time.Now.spec` does not relate the result's `wall` to the reading's seconds; `addMonoOk`'s margin at 1885 (2026-12-09, #90 r13 (e) item 2)

- **Gap.** Perennial's `time.Now.spec` gives the reading's `sec` with "in Go's window ⇒ the result has a monotonic
  reading", but not what the result's seconds field is (`t.wallSec = sec + unixToInternal − wallToInternal`), which a
  caller of `t.Add` needs for `Add`'s keep direction (`addMonoOk` is stated over `t.wallSec`). `addMonoOk` also asks
  `1 ≤ wallSec + d/10^9` (a borrow's margin), which fails for a reading at 1885-01-01 (`wallSec = 0`) and `0 ≤ d <
  1 s`, where Go keeps the reading (no borrow for a non-negative `d`).
- **Workaround here.** None needed in Perennial: `time.Now.atomicSpec` (`Spec/time/NowAtomic.lean`) states the
  packing, proved over the translation's `wall` (`now_wall_bits`, `now_wall_sec`, `Proof/time/NowAtomic.lean`);
  `time.Time.Add.monoSpec` states the keep direction for `0 ≤ d` without the borrow's margin, proved from Perennial's
  `addSec.spec` (`Proof/time/AddMonoInterim.lean`).
- **Proposed.** `time.Now.spec`'s post gains `t.hasMono = true → uint.Z t.wallSec = sint.Z sec + 2682288000`;
  `addMonoOk`'s lower margin only for a negative `d`. **Status.** Not proposed yet.

### `time.Time.Add`'s spec says nothing of the monotonic reading (2026-12-06, #90 S5 stage B)

- **Gap.** `time.Time.Add.spec` (`Perennial/Spec/time/Time__Add.lean`) returns "some `Time`". The lessor's
  `refresh` sets `expiry = time.Now().Add(extend + TTL)` and the lease-timing proof needs the expiry's monotonic
  reading to be the read's plus the duration (`notes/lease-timing-s5.md` §11, stage B step 2).
- **Workaround here.** `time.Time.Add.monoSpec` (`Spec/time/Time__AddMono.lean`: a result carrying a monotonic
  reading comes from a `t` carrying one, at `t.ext + d`): an interim axiom until 2026-12-08, now the theorem
  `time.Time.Add.interim_mono_wp_proof` (`Proof/time/AddMonoInterim.lean`), proved over the translation with
  Perennial's `nsec`/`addSec`/`stripMono` specs (pin `8386854bd`: its `Time.Add.spec` gives the reading only
  for a `t` that has one, not that a `t` without one gives a result without one; `addSec.spec` gives the converse).
- **Proposed.** Strengthen Perennial's `time.Time.Add.spec` to that post (true of go1.27.3's `Add`: `te := t.ext +
  int64(d)` kept unless it wraps, else `stripMono`; `addSec` only clears the flag) and prove it over the
  translation (`Time.Add`, `addSec`, `stripMono`).
- **Status.** No axiom left here (proved 2026-12-08); the stronger Perennial spec is still to be proposed on a branch off Perennial's `lean`.
### The clock extension: per-machine monotonic clocks, a log of readings (2026-12-06, #90; Perennial branch `lease-clock/2026-12-06`, `195c7a6bd`)
- **Limitation.** `structFieldRef_step` (and three array siblings) computes a field's address through a nil
  pointer without panicking (its FIXME, `Perennial/Golang/Defn/PostLang.lean`), so the load after it is stuck.
- **Status.** Perennial's P2 (`docs/design/unsafe-memory-prerequisites.md`), a soundness fix: done in
  `d2327af70`, reverted by the lean reset `864598b33`, deferred. Not ours.
- **Not needed by `leaseHandler.ServeHTTP`'s nil-request arm.** Even with P2, the nil dereference would be a
  runtime panic, and Perennial's runtime panics are stuck (`wp_PanicOp`), not a panic value `handlerDone`
  admits. That arm stays on option 1 (the peer-URL facts, after (B); `nonissues/etcd-leasehttp-internal-nil-ttlreq-panic.md`).
### After-step lend of `notCrashed` in `wp_atomic_nc` (2026-12-08, hNS H7; proposal for later, not started)

- **What.** `wp_atomic_nc` (`Perennial/GooseLang/NotCrashed.lean:170`) lends the crash token `notCrashed` to an atomic
  update only before the atomic step: the update must give it back at its opening. So a client's crash-aware atomic
  update (`notCrashed -∗ AU <…> <{…, COMM notCrashed ∗ Q}>`, holding the token from opening to commit) cannot be
  committed at an `os` step, only at a ghost step. Locally, the `os` accessors' `osAUncPre`
  (`Proof/os/SharedAu.lean:133-136`) inherits this.
- **Who needs it.** Two functions hit it in hNS H7: `wal.Create`'s rename update (N6) and `wal.Discard`'s first
  update (N8), both committed at `os.Rename` (`DiscardR.lean:284ff`; `CreateAu.lean`). Ledger 2026-12-08 "hNS H7 N6
  rev. 6", "N3/N8 rev. 6", "N6/N8 rev. 7".
- **Workaround here.** Both updates stay plain; the composition lends the WAL's row out of the server's keep slot
  across the rename and relies on the slot's crash law admitting both namings (coordinator-E #84 7505824086 item 3,
  7505836826 item 7).
- **Proposed change.** A variant of `wp_atomic_nc` that also lends `notCrashed` after the step (the token returned
  with the step's post, for an update whose commit is after the physical step), with the `osAUnc` form whose commit
  branch receives it. To be designed and reviewed on its own (CLAUDE.md, "Changes to Perennial"); coordinator-E
  rejected building it for H7 (a change shaped by one proof).
- **Status.** Open; not started.
### `int(x)`/`uint64(x)` of a float: only `int64` has a spec (2026-12-09, #90 part E, lease-timing)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `7f421b06a` (etcd-grove#93): `wp_float64_to_int`, `wp_float64_to_uint64` in `Theory/FloatRound.lean`; `Proof/FloatToInt.lean` deleted, its importers import Perennial's module.

- **Limitation.** Since Perennial `b6a3ea1fa` (in `lean` `277a05ad8`, the float work of branch `ceil-value-spec/2026-12-08`),
  `convert_float64_to_integer` steps `T(x)` to an `if` on whether `T` represents `x`'s truncation (that integer, else
  `ArbitraryInt`); `wp_auto` leaves the `if`, and Perennial gives its spec at `int64` only (`wp_float64_to_int64`).
- **Needed by.** Every float-to-integer conversion proved here (they did `wp_apply wp_ArbitraryInt` before the pin
  moved to `277a05ad8`): to `int64` (and `time.Duration`, through `int64`) and `int` and `uint64`.
- **Workaround.** `Proof/FloatToInt.lean`: `wp_float64_to_int` and `wp_float64_to_uint64`, `wp_float64_to_int64`'s
  proof at the other two types. No assumption.
- **Proposed.** The same lemmas in Perennial's `Theory/FloatRound.lean` beside `wp_float64_to_int64` (or one over any
  64-bit integer type); the local file then goes. **Status:** not filed.
- **Landed with it (2026-12-09, pin `277a05ad8`).** Perennial's exact float specs (`math.Ceil`/`Floor`/`Trunc`/`Modf`
  values, `Copysign` bits, `IsInf`, `time.Duration.Seconds` within a second of `d / 1s`) and the in-range
  float-to-integer rule; etcd-grove's `math.Ceil.spec` restated as Perennial's (ledger 2026-12-09).

### A field address through `nil` panics: Perennial's P2 (2026-12-09, #90 keys-size, coordinator-E #84 7546397954)

- **Limitation.** `structFieldRef_step` (and three array siblings) computes a field's address through a nil
  pointer without panicking (its FIXME, `Perennial/Golang/Defn/PostLang.lean`), so the load after it is stuck.
- **Status.** Perennial's P2 (`docs/design/unsafe-memory-prerequisites.md`), a soundness fix: done in
  `d2327af70`, reverted by the lean reset `864598b33`, deferred. Not ours.
- **Not needed by `leaseHandler.ServeHTTP`'s nil-request arm.** Even with P2, the nil dereference would be a
  runtime panic, and Perennial's runtime panics are stuck (`wp_PanicOp`), not a panic value `handlerDone`
  admits. That arm stays on option 1 (the peer-URL facts, after (B); `nonissues/etcd-leasehttp-internal-nil-ttlreq-panic.md`).

### `sort.Sort` with a near-order `Less`: `sort.Sort.gapLessSpec` (2026-12-08, #90 item 1, lease-timing)

- **Limitation.** Perennial proves `sort.Sort` for a strict weak order; this repository proves it for any `Less`,
  giving a permutation (`Spec/sort/SortAnyLess.lean`, `sort.Sort.anyLessSpec`). Neither covers a `Less` that
  reads a clock: one exact but for its call's read gap (`Less(a, b)` reads the clock at `u ≤ v`; true means
  `key a < key b`, false `key b ≤ key a + (v − u)`; the calls' intervals disjoint inside `[T0, T1]`), after
  which the output is near-sorted, `key l'[p] ≤ key l'[q] + (T1 − T0)` for `p < q`.
- **Needed by.** `lessor.Promote`'s pile-up floor (lease timing #90, item 1): `leasesByExpiry.Less` compares
  `Remaining()`, read off the clock, and meets the premise with `key` the expiry.
- **Here.** No axiom (Upamanyu, #90 7507124252): the property is proved here first, as the one generalized
  spec `sort.Sort.gapLessSpec` with `anyLessSpec` its instance (`notes/sort-gapless.md`, the statement and
  the plan; the proof track `notes/sort-gap-proof.md`, branch `sort-gap-proof/2026-12-08`). Go evidence
  `examples/lib/sortgap` (6.1M runs on Go 1.27.3, misorder over `T1 − T0` at most 1.0000; the heapsort
  fallback reached in 31,680). **Proved** (2026-12-08): `sort.«Sort».wp_gapLess : sort.«Sort».gapLessSpec`
  (`Proof/sort/SortAnyLessLinked.lean`, exported in `Proof/sort/Results.lean`; the spec generalized in place in
  `Spec/sort/SortAnyLess.lean`, `anyLessSpec` its `none` instance), Lean's axioms only.
- **Proposed.** The same spec in Perennial's `sort` model, proved over the order-free helper proofs (the
  `anyLess` entry's proposal) extended with the near-order invariant (this repository's
  `Proof/sort/*Gap.lean`). It is general: any `Less` over keys read from a monotone source.
- **Status.** Proved here (above, about 3,600 lines); the Perennial proposal stands, not needed by this
  repository.

### The clock extension: per-machine monotonic clocks (2026-12-06, #90; Perennial branch `lease-clock/2026-12-06`, `5519c6f70`; landed on Perennial's `lean` as `20b2314b6`, 2026-12-07)

- **What.** `time.now` (behind `time.Now`, `Since`, `Until` and the timers) was three `ArbitraryInt`s, so no
  spec could relate two readings and no execution assumption could constrain the clocks (etcd's leases need a
  drift bound, #90). Perennial's branch makes it the operation `now` of an extension `clockExt` (`"time"`)
  with the minimal state (Upamanyu's decision, 2026-12-07): a machine keeps its boot's last reading with its
  real time (`ClockLocal.last : Option (w64 × Nat)`), the shared state the real time (`ClockGlobal.now :
  Nat`, nanoseconds); a reading's monotonic value does not go back within a boot, its nanoseconds are
  normalized, the wall clock is any value, and its real time is at least `now` and the last reading's; a
  crash empties `last`. No drift is bounded; `runtimeIsBubbled` is `false`.
- **Specs.** `machineClockLb` chains the readings; `wp_clockNowAU`'s update gets `ownRealTime τ'`, the boot's
  previous reading and `R prev (mono, τ')` for every restriction `R` the semantics satisfies; the specs hold
  over any semantics with `ClockSemOk`, so a proof can run over `clockSemStall R` (restricted by a condition
  on (previous, new) readings, a proof-only stall where `R` leaves none) and be carried to the real
  semantics under the assumption by `RobustWithAssumption.of_filtered_ex` with `clockSemStall_of_real` and
  `clockSemStall_real_ex` (the Fs pattern; the per-list transfer lemma is etcd-grove's). A boot's history,
  if a proof needs one, is the proof's own ghost state. `Time.Add` keeps the monotonic reading (proved):
  `ext' = t.ext' + d` absent overflow (`Time.addMonoOk`; Go strips the reading on an overflow); it retires
  the lease proof's `time.Time.Add.interim_mono_wp_proof` when the pin lands.
- **Here.** Every closed extension list gains `clockExt` (branch `lease-clock-pin/2026-12-06`, pinned at the
  Perennial branch's head).
- **Status.** Not landed; the pin moves to its landed commit when it lands.

### Lean v4.37: Perennial's `CollectFVars.State` literal; iris-lean's `Sigma.mapO` (2026-12-06, compat437)

- **What.** The sources build on Lean v4.36.0 (the pin) and on v4.37.0-rc2 (branch `compat437/2026-12-06`;
  the rc2 trial: branch `lean437/2026-12-06`, its notes in `/shared/tmp/zeldovich-coordinator/lean437/NOTES.md`).
  Two dependency changes are needed for 4.37, both outside this repository:
  - **Perennial** (`Perennial/Golang/Theory/ProofMode.lean`, `hoistClosedImpl`): `{ fvarSet := need }` as a
    `CollectFVars.State` is refused on 4.37 (the structure gained a private field, `visited`, so its
    constructor is private). Proposed: Perennial branch `compat437/2026-12-06`, which builds the same set
    (`need` plus `v`'s free variables) by folding `(collectFVars {} v).fvarIds` into `need`, accepted by
    both versions. Status: landed on Perennial `lean` as `16c13063d` (2026-12-06); the pin moves to it
    with the 4.37 move, not before (coordinator-E, #9).
  - **iris-lean** (not ours): 4.37 needs its OFE fix, `Sigma.mapO`'s `ne` (`OFE.lean`, about line 1650:
    `hdist _ _` no longer unifies under the `▸` cast; `by exact hdist x.fst x.snd`). The route is
    iris-lean's upstream PR leanprover-community/iris-lean#750 ("pre-release: upgrade to v4.37.0.rc1",
    draft, branch `v4.37.0-rc1`, commit 086bb5c063), which carries the same fix; iris-lean's master
    (75ee3f3d59) is still on v4.36.0. The rc2 trial used a local port of our pin (40e64184 plus the
    toolchain and that fix, 9c25336e, patches in `/shared/tmp/zeldovich-coordinator/lean437/iris-patches/`).
- **Workaround here.** None needed: no toolchain or manifest change until those land. The repository's own
  rc2 breakages are fixed in forms both versions accept (`notes/STATUS.md`, 2026-12-06 compat437).
- **When moving to 4.37:** the pin bump takes iris at a revision with #750 (or its release), batteries and Qq
  at the 4.37 tags, and Perennial with the change above.

### The clock: a reading's drift bound from an execution assumption (2026-12-07, #90 S3)

- **What is missing.** S3 states the drift assumption on executions (`Clock.EnvAssumption`,
  `GooseLang/Ext/Clock/EnvAssumption.lean`: each reading within ρ of its boot's previous one, in S2's recorded
  real time). The lease proof needs, at a reading, the bound between it and *any* earlier reading of the boot
  (`Clock.readingDrift.law`, today the interim axiom `Clock.interim_readingDrift_law`). Proving it from the
  assumption, as the file system's assumptions are (`Fs.fsSemWithS`, `RobustWithAssumption.of_filtered`), needs
  two things S2 (Perennial `195c7a6bd`) does not have:
  1. **Specs over a restricted clock semantics.** The proofs must run over the clock's semantics restricted to
     the readings the assumption allows (as `Fs.fsSemWithS SQ Q`), so that a reading's update learns that its step
     was allowed. `wp_clockNowAU`, `machineReadingAt`, `machineClockLb`, `ownRealTime` are stated at
     `[HasExt clockExt]` with the instance `clock_semantics` (`HasExt.sem_eq`), so none applies to a program whose
     clock semantics is a restriction. Needed: the clock's specs generic over the semantics, for any whose steps
     are `ClockStep`s (the `FsSemOk` pattern: a class `ClockSemOk`), with `wp_clockNowAU`'s update receiving the
     step's facts, and a stall for a state where the restriction leaves a reading no step (`fsSemStall`'s
     pattern; for the clock, only once a boot's monotonic clock would pass `int64`'s maximum).
  2. **The boot's whole history in the state interpretation.** A restricted step sees only the boot's previous
     reading (`ClockLocal.last`, `lastReal`); the pairwise bound needs the whole history, and
     `clockLocalCtx` ties its ghost list to the state only at its last element (`clockHistOk`). Needed: the
     history in the model's state (a model-only field `ClockLocal.hist : List (w64 × Rat)`, the boot's readings,
     `[]` at a crash, appended by a reading) with `clockLocalCtx`'s list equal to it, and `wp_clockNowAU`'s update
     given the new history `hist'` and `□ ∀ k x, machineReadingAt k x -∗ ⌜hist'[k]? = some x⌝`. Then a semantics
     restricted by the history form (`Clock.HistOk s'.hist`, `GooseLang/Ext/Clock/EnvFacts.lean`) gives the update
     the bound against every earlier reading (`Clock.histOk_clockPairOk`, proved); the transfer from the step form
     needs an invariant over the execution (each machine's `HistOk hist` and its last element `(last, lastReal)`),
     a `RobustWithAssumption.of_filtered` with an invariant (`Robustness/Transfer.lean`, untrusted, here).
- **Why not here.** Both are Perennial's: the clock's semantics and ghost state (1: its specs' instance; 2: a
  model-only field of the trusted `ClockLocal`, and the interpretation). A ghost-only law cannot replace them: the
  pairwise bound is a fact of the state interpretation's list, not of every `HeapGS` a proof could build, so the
  present `readingDrift.law` (an entailment between two `machineReadingAt`s) is unprovable as stated, and its
  replacement is a fact given at a reading, inside the interpretation.
- **Workaround here.** The interim axiom `Clock.interim_readingDrift_law` (`Proof/time/ClockDriftInterim.lean`,
  in `etc/tcb-collections/lease-timing.txt`; it reaches no exported statement). The pure core of the transfer
  is proved (`Clock.histOk_pair`, `histOk_clockPairOk`, `driftOk_trans`).
- **Change here once Perennial has it.** `readAU`'s update gains `□ ∀ k x, machineReadingAt k x -∗
  ⌜clockPairOk x (mono, τ')⌝`; `readingDrift.law` and the axiom go; `Lease.Remaining.wp_proof` and
  `time.now.atomic_wp_proof` use the update's fact (not only a Link change); the etcd deployments' proofs run
  over the restricted clock semantics (`[HasExt clockExt]` at it), and the statement's transfer
  (`etcdstart/EnvTransfer.lean`) gains the clock's part.
- **Update (2026-12-07, S2's revision `5519c6f70`).** Need 1 is met: the clock's specs hold over any semantics with
  `ClockSemOk`, `clockSemStall R` restricts by `R prev new`, and `wp_clockNowAU`'s update gets `R prev (mono, τ')` for
  every `ClockStepSat R`. Need 2 is not, and the revision rules out the route it suggested (S2's posts: "a boot's
  history, if a proof needs one, is the proof's own ghost state, updated in `wp_clockNowAU`'s update"): only a caller
  of `wp_clockNowAU` sees `prev` and its step's `R`, and on the server machine most readings are plain `time.Now`s
  outside the lease (`zap`, `rafthttp`, `v2stats`, `rate`, `storage.OpenBackend`, the lessor's own
  `scheduleCheckpointIfNeeded`: `Proof/go_etcd_io/etcd/server/v3/etcdserver/Link.lean`'s `time.wp_Now` callees). A
  history the lease keeps therefore misses readings, and the step bounds cannot be chained between its anchor and its
  expiry check. **Proposed instead** (ghost only; `ClockLocal` stays minimal): `clock_interp` takes the semantics
  (`[S : ExtSemantics clockExt]`) and `clockLocalCtx` also holds the boot's readings as a `monoList` with
  `⌜hist.getLast? = s.last⌝` and `⌜∀ R, ClockStepSat R → chainR R hist⌝` (consecutive readings related by `R`;
  `[]` at boot and crash); `wp_clockNowAU`'s update gets `hist` and `□ ∀ k x, machineReadingAt k x -∗ ⌜(hist ++
  [(mono, τ')])[k]? = some x⌝` with the chain fact for `hist ++ [(mono, τ')]`. With `R` = S3's step, `histOk_pair`
  gives the pairwise bound, and `readingDrift.law`'s `sorry` goes (`notes/lease-timing-s5.md` §14).
- **Status.** Need 2 is met by S2's `clock-hist` (Perennial branch `clock-hist/2026-12-07` @ 8386854bd, on
  Perennial's `lean`; pinned by `lease-s3rev/2026-12-07`): `machineHist l` (a `monoList` of the boot's whole
  readings `(sec, nsec, mono, real)`), `wp_clockNowAU`'s update gets `hist`, `machineHist (hist ++ [new])` and the
  chain of every `ClockStepSat R` along it, and `R` sees the whole reading. Used here: `Clock.readingDrift`
  (`GooseLang/Ext/Clock/ReadingDrift.lean`, proved); `Clock.interim_readingDrift_law` deleted
  (`notes/lease-timing-s5.md` §15). Left for the transfer: the lease's proofs generic in the clock's semantics
  (today every `[HasExt clockExt]` is at `clock_semantics`), not a Perennial change.

### Soundness: a field address through a nil pointer does not panic (2026-12-05, #85 leasehttp; worker-b57933be)

- **Gap (unsound).** `go.structFieldRef_step` (`Perennial/Golang/Defn/PostLang.lean:424`, its own FIXME) steps
  `StructFieldRef t f #l` to `#(structFieldRef V f l)` at every `l`, `null` included. Go panics: with
  `var p *struct{ A, B int64 }`, all three of these give `runtime error: invalid memory address or nil pointer
  dereference` (go1.27.3, recovered):
  - `&p.A` (offset 0 included);
  - `&p.B`;
  - `p.B`.

  The model continues where Go panics. The load that follows is stuck, since no points-to is at that address.
- **Who needs it.** `leasehttp.leaseHandler.ServeHTTP.wp_proof` (`leaseHandler__ServeHTTP.lean`, the `c.ttlReq = none`
  case; `nonissues/etcd-leasehttp-internal-nil-ttlreq-panic.md`): a `/leases/internal` body without its
  `LeaseTimeToLiveRequest` dereferences the nil field. With the panic modelled, `net/http`'s recover
  (`http.handlerDone`'s `v.isPanic`) closes the case with no premise. A `raftProto` premise was ruled out: the only
  sender, `TimeToLiveHTTP`, is names-only (coordinator-E, #85 7430828538).
- **Workaround.** No Perennial change (coordinator-E, #85 7436767608): `raftProto`'s `/leases/internal` clause asks
  that the body decode with `LeaseTimeToLiveRequest` set. The handler is proved over it, and `leasehttp.TimeToLiveHTTP`
  is translated with its body and proved to meet the clause.
- **Proposed change** (#85 7430849203; Perennial's `fix-semantics`, the sibling of its Case 16):
  `⟦StructFieldRef t f, #l⟧ ⤳[under] (if #l = #null then Panic "nil pointer dereference" else #(structFieldRef V f l))`.
  - Mitigations, proof side only: `iStructNamed` keeps `⌜l ≠ null⌝`, and the field-address step discharges the
    guard from the context.
  - The cost to existing proofs (field accesses on split structs) is being measured by a prototype and a VM build
    before any decision.
  - It does not give the law of the entry below (a field address of a non-nil base is non-nil): the guard says
    nothing of `structFieldRef`'s value at a non-nil base.
- **Status.** Open as a general soundness item. The prototype branch `fieldref-nil-panic` was deleted unlanded
  (2026-12-05, #85 7436767608). A fix goes to Perennial's `fix-semantics` on its own, not shaped by the lease handler.

### A field address of a non-nil struct pointer is non-nil (2026-12-04, msm-noax)

- **Limitation.** `structFieldRef` (`Golang/Defn/PostLang.lean`) is opaque with no law about `null`, so a struct
  whose embedded structs were split into leaf fields cannot be put back together: `typedPointsto_combine` at
  `structFieldRef T f l` needs `structFieldRef T f l ≠ null`, which no lemma gives from `l ≠ null` (the
  `structFieldRef_step` FIXME: computing the address of a nil base panics in Go, so such an address is never
  nil). Only plain layouts have `structFieldRef_offset`.
- **Who needs it.** `schema.membershipBackend.MustSaveMemberToBackend.wp_proof` (msm-noax): `json.Marshal(m)`
  (`encoding.json.MarshalMemberPtr.spec`) takes the member's record whole, and `membership.memberAt` holds its
  leaf fields under the embedded `RaftAttributes`/`Attributes`.
- **Workaround.** `membership.memberAt`'s last pure conjunct holds `mRaftAttrAddr m ≠ null ∧ mAttrAddr m ≠ null`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/Defs.lean`), from the record's points-to where a
  member is made (`typedPointsto_not_null` before `iStructNamed`); ledger 2026-12-04 (msm-noax), coordinator-E
  #50 7426982427. Drop the conjunct once the lemma exists.
- **Proposed change.** A law of `GoSemanticsFunctions` (or a theorem from the semantics, if it can be derived):
  `l ≠ null → structFieldRef V f l ≠ null`, for every struct type and field; with it `typedPointsto_combine`
  of a nested struct needs only the outer pointer's non-nil-ness (a `typedPointsto_combine_field` helper).
- **Status.** Proposed, not started.

### `io.ReadAll`'s spec asks more of the reader than Go does (2026-12-04, #85 leasehttp)

- **Limitation.** `io.ReadAll.spec` takes `io.readerOk`, whose `Read` leaves the bytes of `p` past `n`
  unchanged. Go's `io.Reader` allows them to be scratch (`io/io.go`, "may use all of p as scratch space"),
  and `http.MaxBytesReader`'s reader writes one past its limit (`notes/axiom-review/http-maxbytes.md`,
  `examples/axiomcx/maxbytes`). Perennial already has the contract (`io.readerOkOut io.scratchOut`),
  but no `ReadAll` spec over it.
- **Workaround.** `Spec/io/ReadAllScratch.lean`, `Proof/io/ReadAllScratch.lean`: Perennial's proof of
  `ReadAll` copied, with `Read`'s buffer as `scratchOut` says (`ReadAll` keeps only the delivered prefix).
- **Proposed change.** State `io.ReadAll.spec` over `io.readerOkOut io.scratchOut` (any `io.readerOk`
  reader meets it: `readerOkOut_of_readerOk`, `readerOkOut_mono`, `keepOut_scratchOut`); or add it beside
  the current spec and derive the latter.
### `reflect` cannot allocate or assign: `New`, `Zero`, `Value.Set`, slice growth (2026-12-04, #50, B3/T2)

- **Done for the k8s list path (pin `8054856292e`, 2026-12-28, perennial#792).** `New`, `Zero`, `Value.Set`, `MakeSlice`, `Append` and
  `Copy` have specs over their translated bodies, stated with `Value.holds`; this repository's six axioms are proved from them. Still
  missing: `Value.Set` at an interface type.
### reflect: `Value.Set` of an unnamed slice type; a model of `Value.Addr` (2026-12-04, json-model-lean, json-routes)
### A thread token without its top level, and a shared-adder leveled join (2026-12-04, grpc F4, helper f4i)

- **Limitation.** Perennial's leveled join (`sync.tokJoinL`) has one exclusive adder (`ownAdder`) and its started
  level fixed at 0; `GooseLang/Threads.lean` splits a thread token from the bottom (`threadTok_level0`,
  `threadTokFrom_succ`) but not from the top. grpc's `Server.handlersWG` is added to by every connection's
  `serveStreams` concurrently, and each live handler goroutine's unit must be backed by a level that every `T`
  has and that is not level 0 (which etcd's runs use as their own): the top level `T - 1`.
- **Workaround.** `Proof/google_golang_org/grpc/ThreadTokTop.lean` (`levelsToks_snoc`, `threadTokBelowTop`,
  `threadTok_top`) and `InvGrpcHandlersWG.lean` (the shared-adder join `EtcdGrove.hwg`: started level `s`, pending
  level `p`, no `Wait`; its specs proved from `WaitGroup`'s), owned by grpc's server.
- **Proposed change.** `threadTokBelowTop`/`threadTok_top` and `levelsToks_snoc` in `GooseLang/Threads.lean`;
  a `sync.tokJoinSL` beside `tokJoinL` (shared adders, started level a parameter). Not needed to land F4.
- **Status.** Proposed; not started.

### reflect: `Value.IsNil` and `Value.Interface` of an addressable pointer; a model of `Value.Addr` (2026-12-04, json-model-lean)

- **Limitation.** (1) The element dispatch's slice route (`unmarshalSlice`, `notes/json-model.md`) calls
  `sv.Set(reflect.Zero(sv.Type()))` (for `null`) and `sv.Set(reflect.MakeSlice(sv.Type(), 0, 0))` (for `[]`)
  on `sv` of an unnamed slice type (`[]*Member`, etcd's `getClusterFromRemotePeers`). Perennial's `Value.Set`
  spec (and `assignTo`'s, `directlyAssignable`'s, `tokIdent`'s under it, `4dcb86039`) holds only for a type
  `go.identByName` holds of (a defined type or a pointer to one); the model's `tokIdent` (`type.go`) also takes
  an unnamed pointer, slice or array type whose element it takes (`[]*Member`: yes), but no spec says so.
  (2) `Value.Addr` is still `gomodel.Stuck()`, so an element `T` of a `*[]T` cannot be decoded at its own address.
  (Done: `Value.IsNil` and `Value.Interface` of an addressable pointer `Value`, Perennial `reflect-indir-ptr`,
  `4dcb86039`, the pin since json-routes 2026-12-04: the pointer route `unmarshalPtr` is proved over them.)
- **Workaround.** (1) The slice route is not stated yet (`notes/json-model.md`, status). (2) A `*[]T` of values is
  not decoded by the dispatch (decoding at a copy differs from Go: `notes/axiom-review/json-model-2026-12-04.md`, CX2).
- **Proposed change.** (1) `tokIdent`'s spec for its recursive case (an unnamed pointer, slice or array type
  whose element `tokIdent` takes), carried to `directlyAssignable`, `assignTo` and `Set` (a predicate
  `tokIdentL t` in place of `identByName t`). (2) `Value.Addr` for an addressable `Value`.
- **Status.** Open (to propose on a branch off Perennial's `lean`).
### Goose: a struct field named as its own type fails to compile (2026-12-03, bbolt-netscw)

- **Limitation.** A struct with a field whose name is the name of its type (`type Entry struct { Path []string;
  Pair Pair }`) translates to Lean that does not compile: the field's projection `Pair'` shadows the type `Pair'`
  in `Entry.TypeAssumptions` (`type expected, got (Pair' : Entry → netscw.Pair')`), and the rest of the package's
  assumptions fail after it.
- **Workaround.** `examples/bbolt/netscw`'s field is named `Item`.
- **Proposed change.** goose names a type inside its own package's declarations unambiguously (qualified), so a
  field of the same name does not capture it.
- **Status.** Open.

### `math/bits.Len`'s spec leaves `Len(0)` free (2026-12-03, grpc-mem, helper mb)

- **Limitation.** `math.bits.Len.spec`/`Len64.spec` say `uint.Z x < 2^l ∧ (x = 0 ∨ 2^l ≤ 2x)` (and `l ≤ 64`), so
  `Len(0)` may be anything up to `64`; the code returns `0`. grpc's `BinaryTieredBufferPool.poolForGet(1)` indexes
  a 63-entry table at `Len(0)`.
- **Workaround.** `Proof/google_golang_org/grpc/internal/mem/LenZero.lean`: `wp_Len64_zero` (over `Len64`'s
  translated body, `len8tab_exact`) and `wp_Len_full` (`Len`'s spec with `x = 0 ∧ l = 0` in place of `x = 0`).
- **Proposed change.** Strengthen the two specs' disjunct to `x = 0 ∧ l = 0` (their proofs already compute it).
- **Status.** Open.

### `append` keeps its input's array: in place, or given back (2026-12-02, #37 S3c2)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `843bbd9f8` (etcd-grove#93): `sliceKeep`, `sliceKeep_refl/trans/ptr/fit`, `wp_slice_append_keep` in `Theory/Slice.lean`; `Net/Proof/models_lab/pbcodec/SliceKeep.lean` deleted (its uses were `EtcdGrove.`-qualified).

- **Limitation.** `wp_slice_append`'s post gives the result and its capacity only; `wp_slice_append_undo`
  gives the input back only in exchange for the result. Neither says that the result is `sl[0:N]` (in
  place) or that `sl`'s array and capacity are untouched and owned again (reallocated): what a caller
  keeping a reusable buffer across an append chain needs (`proto.MarshalAppendCachedRecord`'s in-place
  clause, for the WAL encoder's 1 MiB buffer).
- **Workaround.** `Net/Proof/models_lab/pbcodec/SliceKeep.lean`: `sliceKeep V b b'` (`b' = b[0:N]`, or
  `b ↦* ys ∗ ownSliceCap b`), `sliceKeep_trans` (chains), `sliceKeep_ptr` (same pointer and capacity),
  and `wp_slice_append_keep`, a copy of `wp_slice_append_undo`'s proof with that post.
- **Proposed change.** Add `sliceKeep` and `wp_slice_append_keep` (with `_trans`, `_ptr`) to
  `Perennial/Golang/Theory/Slice.lean`, beside `wp_slice_append_undo`; drop the local copy.
- **Status.** Local; not yet proposed.

### `make` with capacity 0 returns a non-nil slice, which `wp_slice_make3` does not say (2026-12-02, #37 S3c)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `57eaaf6f3` (etcd-grove#93): `wp_slice_make3_nn`, `wp_slice_make2_nn`, `wp_slice_append_nn`, `wp_slice_append_dfrac_nn`; `Proof/SliceMakeNN.lean`, SwiftPaxos's `swift/SliceNN.lean` and the k8s `WatchLemmas.lean` copy deleted.

- **Limitation.** `wp_slice_make3`'s post is `sl ↦* replicate len 0 ∗ ownSliceCap sl ∗ ⌜sl.cap = cap⌝`;
  it does not say `sl ≠ slice.nil`, though its capacity-0 case allocates a non-null address
  (`GoPrealloc`), as Go's `make([]T, 0, 0)` is not nil. `wp_slice_append`'s post does not say that
  `append` of nothing keeps the pointer either. pbcodec's `CopyBytes` (`make([]byte, 0, len(v))` then
  `append`) must return a non-nil copy of an empty `v` (a present proto2 `bytes` field).
- **Workaround.** `Net/Proof/models_lab/pbcodec/CopyBytes.lean` steps `make3`'s body for an empty `v`
  (`wp_func_call; wp_call; wp_apply wp_GoPrealloc`), then `append` by `wp_slice_append_fits` and
  `wp_slice_copy_of_len_zero`, and builds the empty slice's points-to (`ownSlice_empty`, `array_empty`).
- **Proposed change.** `wp_slice_make3` (and `make2`) add `⌜sl ≠ slice.nil⌝` to the post (true in both
  cases: capacity 0 by `GoPrealloc`, positive by the allocation), and `wp_slice_append` adds
  `⌜sl ≠ slice.nil → s' ≠ slice.nil⌝`.
- **Second user** (2026-12-04, recover-b3 B3). `memberAt`'s `peerNil ↔ pu = nil` needs `URLs.StringSlice`'s and
  `jdec_S_string`'s `make` results non-nil: `Proof/SliceMakeNN.lean`, local copies `wp_slice_make3_nn`,
  `wp_slice_make2_nn` of the two specs with the proposed post (proved from `wp_slice_make3`'s body).
- **Status.** Open.

### A field load's `TypeRepr` through an axiomatized field's `sorry` (2026-12-02, quepaxa-recvown)

- **Limitation.** `structFieldRef_step'` needs `TypeRepr t V` of the struct; instance search finds it as
  `IntoValTyped.type_repr` of `underlying_to_into_val_typed` over the struct's generated
  `<S>_into_val_typed`, which is built from every field's `IntoValTyped`. When one field has a type Goose
  does not translate (its instances `sorry -- axiomatized type`), a proof that only loads another field
  depends on `sorryAx`. Seen in `grpc.DialContext.wp_proof` (`ClientConn.parsedTarget : resolver.Target`).
- **Workaround.** `attribute [-instance] <S>.<S>_into_val_typed` in the proof's section: search then takes
  the package's `<S>.type_repr` assumption (`go.type_repr_underlying`), which needs no field instance
  (`Proof/google_golang_org/grpc/DialContext.lean`).
- **Proposed change.** Generate a direct `TypeRepr` instance per struct (from the package's
  `type_repr` assumption) with a priority above the `IntoValTyped` route, or give `type_repr` of
  `underlying_to_into_val_typed` a lower priority, so a field load never goes through the field instances.
- **Status.** Open.
### goose passes a non-`int` slice bound unconverted, which makes the slice expression stuck (2026-12-02, grpc-c1, #81)

- **Limitation.** Go accepts slice bounds of any integer type (`p[4:4+n]`, `n` a `uint32`). goose's
  `sliceExpr` (`goose/goose.go:861`) passes `ctx.expr(e.Low)`/`ctx.expr(e.High)` (and `e.Max`) as they are,
  where its index expressions are converted (`Convert go.uint32 go.int`, e.g. `http2ErrConvTab[errCode]`).
  `slice_slice_step_pure` (`Golang/Defn/Slice.lean:88`) is stated for w64 bounds only, so a w32 bound is
  stuck: a correct Go program has no proof. The same for `make` sizes (the kvraft-udp entry below).
- **Who.** The grpc model (`models/grpc/model_wire.go`, translated whole on `grpc-model/2026-12-02`):
  `cutString`'s `p[4:4+n]` and `p[4+n:]` (`n uint32`), and, of the `make` gap, `readHeaderBlock`'s and
  `readData`'s `make([]byte, n)` (`n uint32`). These are the client's and the server's readers of every
  header block and data frame: in the Lean semantics every call of the translated model is stuck at its
  first header field or data message, so the `Invoke`/`NewStream`/`Serve` axioms, read over the
  translated bodies, state WPs of stuck code. A scan of every `Code/**` translation for a non-64-bit
  `make` size or slice bound finds these four, k8s `client-go/tools/pager`'s `make2` of an `int32` and
  Gryff's `bitvec` `make2` of a `uint32`.
- **Workaround here.** None yet. A `MODEL:` edit of the grpc model (`int(n)` at the three places, the same
  behaviour: the bounds are checked against `len(p)` first) would do, at the cost of a grpc
  re-translation (10.7k importers).
- **Proposed change.** goose converts each slice-expression bound and `make` size of a typed integer
  type other than `int` to `int` (`Convert t go.int`), as it does index expressions.
- **Status.** Open (found by grpc-c1, branch `grpc-c1-transport/2026-12-02`; not started).

### `wp_auto` on a whole struct points-to: a kernel blow-up under Lean v4.36.0 (2026-12-02, #78)

- **Limitation.** Under Lean v4.36.0 (Perennial `b00b88f6a` and later), the proof term `wp_auto` builds
  for the field loads and compares of a function that reads fields off a *whole* struct points-to
  (`l ↦ {...}`) takes the kernel longer than any heartbeat budget ("(kernel) deterministic timeout" at
  200k to 4M heartbeats, still unfinished after 15 min at `maxHeartbeats 0`); elaboration is fine. Seen in
  Epaxos `master/BtlReply.lean`, `replica.defs.UpdateBeTheLeaderReply.wp_proof` (two `int32` field loads,
  each compared with `int32(-2)`); `wp_auto; sorry` still times out in the kernel, `wp_alloc_auto; sorry`
  does not. It checked in seconds under v4.34.1.
- **Workaround.** Split the points-to into its field points-tos first (`iStructNamed Hl`, after recording
  `typedPointsto_not_null`), run `wp_auto` on the fields, and join them back for the post
  (`typedPointsto_combine _ _ _ Hnn`, `simp only [TypedPointsto.typedPointstoDef]`, `iframe`): the file
  checks in seconds (`150fb5b895`).
- **Proposed change.** Find which step of `wp_auto`'s struct-field load path (the typed points-to split it
  does itself, or the field-address terms) the 4.36 kernel reduces expensively, and make its proof term
  cheap to check; no minimal repro yet (the next step: an `example` on the load step alone).
- **Status.** Open.

### `math/rand`'s `Intn` for a positive bound (vr-plain, 2026-12-01)

- **Limitation.** Perennial proves `math.rand.wp_Intn` with its precondition in a form the drivers do not
  call it in; the lemma `math.rand.wp_Intn_pos` (`rand.Intn(n)` for `0 < n`: some `x` in `[0, n)`) is a
  fact about Perennial's own `math/rand`, not about a package of this repository.
- **Workaround.** `Proof/math/rand/IntnPos.lean` (main tree, moved there from vr's copy of
  `Dsverify/Proof/math/rand/IntnPos.lean`, which the kits still use).
- **Proposed change.** Add `wp_Intn_pos` to Perennial's `Proof/math/rand/`; drop both copies.
- **Status.** Open.

### `bag_nonblocking_recv_au`: a bag channel's non-blocking receive (2026-11-30, #68, Antithesis's patch R3)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `e01dd59af` (etcd-grove#93): `bag_nb_recv_au`, `bag_nb_recv_au_now`, `bag_nb_recv_au_alt` in `Chan/Idioms/Bag.lean`; Hraft's copies (`FutBase.lean`, `tracer/TxDefs.lean`) deleted, `Raft__leaderLoop.lean`'s `bag_nb_recv_au` (the whole `nonblockingRecvAu`) now over `bag_nb_recv_au_now`.

- **Limitation.** `Chan/Idioms/Bag.lean` has the blocking `bag_recv_au` and the non-blocking send
  (`bag_nb_send_au`), not a non-blocking receive. hashicorp raft's `processLogs` checks its shutdown channel with a
  `select { case <-shutdownCh: ... default: }` since Antithesis's patch R3.
- **Workaround.** `Dsverify/Proof/github_com/hashicorp/raft/ChanLemmas.lean`: a copy of xiang90/paxos's
  `NetProof.bag_nonblocking_recv_au` (two copies here now).
- **Proposed change.** Add `bag_nonblocking_recv_au` to `Bag.lean`; drop both copies.
- **Status.** Open.

### `convert_underlying` lifted conversions to interface types (2026-11-29, #638 item 2b; etcd-grove#65)

- **Limitation.** `CoreSemantics.convert_underlying` lifted any `under`-tagged `Convert` step at the underlying
  types to a named type, including `convert_to_interface`'s at `U`, whose own rule at the named `N` keeps `N` as
  the dynamic type: `any(N(x))` was both `mkOk N x` and `mkOk U x`, so `[go.Semantics]` proved `False` (at
  `channel.Channel T`).
- **Change.** Perennial `fix-2b/2026-11-30` (`f5be43244`, on `fc87579a1`; approved by Upamanyu): `convert_underlying`
  takes `[NotInterface to_under]`, with `NotInterface` instances for the predeclared types
  (`Theory/PostLifting.lean`); regression test `Perennial/Tests/NamedToInterface.lean`. Here: four proofs follow the
  global instances (`AlarmType__String`, `Event_EventType__StringPtr`, `EtcdServer__adjustTicks`: a local instance
  and the `wp_auto` it enabled removed; `healthNotifier__startServe`: `notInterface_int32` off in its section).
- **Tags are not a semantic restriction.** `IsGoStepPureDetTagged` (`⤳[t]`) only directs instance search, and
  anyone may tag a step (`EtcdErrorCmp`, uuid's `slice_array_step_under` do). So every step rule must be valid
  when a lifting rule (`*_underlying`) applies it at a named type; the #65 audit checked this, and
  `convert_to_interface` was the one exception, now excluded by `NotInterface`. A new step rule must keep it so.
- **Status.** Prepared and gated; coordinator-E lands the Perennial side.

### `go.Semantics` proved `False`: `min`/`max` at every arity, builtins' `_underlying` equations (2026-11-29, mit-pdos/perennial#718, #719; etcd-grove#65)

- **Limitation.** At Perennial `284d1037f`, `PredeclaredSemantics.min_unfold`/`max_unfold` held at every
  arity although `min.impl t n`/`max.impl t n` are `LitPoison` unless `n = 2` (#718), and
  `append_underlying`/`copy_underlying`/`clear_underlying`/`make{1,2}_underlying` equated a builtin at a
  named slice (channel) type with the one at its underlying type although the slice rules' closures name
  the type (#719). Each made the semantics classes prove `False`, so every theorem with a `[go.Semantics]`
  premise held vacuously.
- **Who needs it.** Every result here.
- **Workaround here.** None (a soundness fix cannot be worked around).
- **Proposed change.** Perennial branch `fix-718-719/2026-11-30` (`fc87579a1`; approved by Upamanyu):
  `min_unfold`/`max_unfold` at two arguments only (`FuncUnfold min [t, t] (min.impl t 2)`); the
  `append`/`copy`/`clear`/`make1`/`make2` `_underlying` equations deleted, `make1_map`/`make2_map` (and
  `wp_map_make1`/`wp_map_make2`) at any `t` with `[t ↓u go.MapType k v]`; regression tests
  `Perennial/Tests/{MinMaxArity,NamedSliceBuiltins}.lean` (the issues' proofs of `False` under
  `fail_if_success`). This repository's uses rewritten on branch `perennial-718-719/2026-11-30`:
  `type_args := [go.uint64, go.uint64]` (9 lines, k8s etcd3); the 19 `rw [go.make{1,2}_underlying, go.is_underlying …]`
  lines deleted (`wp_map_make*` applies at the named map type).
- **Status.** Prepared and gated, not landed. (`len`/`cap`/`delete`/`make3_underlying` remain; every rule
  they lead to already takes `[t ↓u …]`, so they are candidates for deletion.)

### `reflectExt` has no crash interpretation (2026-11-28, reflect-ext, branch `reflect-ext/2026-11-27`)

- **Limitation.** Perennial's reflection extension (`GooseLang/Ext/Reflect/{Impl,Specs}.lean`, on its
  branch `reflect-ext/2026-11-27`) gives `reflect_semantics`, `reflect_interp` and
  `reflect_init_compat`, but no `ExtCrashInterp reflectExt`, which every closed list of extensions run
  with crashes needs (`GooseCrashInterp`'s tuple).
- **Who needs it.** Every crash-adequacy list here (`fsExts`, `osFsExts`, `netExts`, `kvraftExts`,
  `kvraftUdpExts` and their `...With Q` variants), now that each has `reflectExt`.
- **Workaround here.** `GooseLang/Ext/Reflect/CrashInterp.lean`'s `reflect_crash_interp`: `crashStart`
  is `emp`, the ghost state (none) stays none. Untrusted.
- **Proposed change.** The same instance in Perennial's `Ext/Reflect/Specs.lean` (or beside
  `CrashAdequacy.lean`), on the reflect-ext branch; then this module goes.
- **Status.** Done (2026-11-29): Perennial `284d1037f` (mit-pdos/perennial#717) has it, in
  `Perennial/GooseLang/Ext/Reflect/CrashInterp.lean` (not `Specs.lean`, which is in `CrashAdequacy`'s
  import closure); the local module is gone.

### Thread ids separate from thread tokens (2026-11-28, Antithesis parity B2; mit-pdos/perennial#716)

- **Limitation.** `sync.tokJoin` bounds a WaitGroup's `int32` counter by the thread tokens in its slots. A goroutine
  that keeps a whole `threadTok` of its own (it forks) runs on a lent slot, and the `Add` law (`lendLawCtr`) bounds
  `n` deposited tokens plus `b` receipts knowing only `n < threadBound`: a client with K lent slots needs
  `threadBound + K ≤ 2^31`, although in Go the counter is at most the live threads (each running lent-slot goroutine
  is charged twice, its token and its slot). No sound `tokJoin`-only fix: tokens and receipts are both created at
  every fork; `tokJoinL` halves the bound for clients that fork further.
- **Who needs it.** `raft_antithesis_robust_durable` (etcd-grove#33, B2): `antThreadBound = 2^31 - 5` for the
  harness's (at most 5) node goroutines on lent `nodesWg` slots (`RunClusterLendB2.lean`, `slotLendLaw`).
- **Workaround here.** The lowered bound, stated in the theorem's docstring (approved by Upamanyu 2026-11-28).
- **Proposed fix.** A `threadId` per thread, separate from its token: minted at `fork` from a stock of
  `threadBound - 1`, returned at exit (`threadIds b ⊢ b < threadBound`); a join variant whose slots hold ids (the
  adder swaps its id for the child's at `go`). Core program logic (fork/exit rules, thread fuel, adequacy; proved,
  not trusted); the old rules as corollaries. Upamanyu's call; nobody on it.

### `context.WithCancel`'s `cancel` does not say `Err()` returns `Canceled` (2026-11-24, grpc-trusted-T, T4)

- **Limitation.** Perennial's `context.WithCancel.spec` gives the cancel function's post `ContextClosed γ'`
  only, and `isContext`'s `Err()` contract says a done context's error is `Canceled`'s or
  `DeadlineExceeded`'s value (`isCtxErr`), never which. A call grpc fails with `codes.Canceled` because
  its context's `Err()` is `context.Canceled` (`toRPCErr`), not `DeadlineExceeded`.
- **Who needs it.** The gRPC driver's `ctx-canceled` section (`ctx, cancel := WithCancel(Background());
  cancel(); c.Echo(ctx, …)` must fail with `Canceled`), through `grpcInvokerDone`'s premise
  `ctxCanceledIs ctx` (`Proof/google_golang_org/grpc/InvGrpc.lean`: a `*cancelCtx` whose `Err()` stably
  returns `Canceled`'s value).
- **Workaround here.** The interim axiom `context.WithCancelBackground.wp_proof_canceled`
  (`Proof/context/WithCancelBackgroundCanceled.lean`, spec `context.WithCancelBackground.spec_canceled`):
  `WithCancel(Background())`'s post adds that the context is a `*cancelCtx` (`isCancelCtxCtx`) and that its
  `cancel()` leaves `Err()` returning `Canceled`'s value for good (`errIsCanceled`). Reviewed sound
  (`notes/axiom-review/grpc-driver-interim.md`; the `isCancelCtxCtx` fix applied).
- **Proposed change.** Perennial's `cancelCtxInv` records which errors `err` may take: e.g. a ghost set of
  the errors allowed per context (for a child of `Background()` cancelled only by its own `cancel`, just
  `Canceled`), from which `cancel()`'s post proves `errIsCanceled`. With only `isCtxErr` and the invariant's
  full ownership of `err`, the theorem is not provable as stated: a GooseLang-only call of the internal
  `c.cancel(false, DeadlineExceeded, nil)` would store `DeadlineExceeded` and contradict `errIsCanceled`.
  That call is not reachable from Go (`cancelCtx` is unexported; `WithCancel`'s callers get only the
  `CancelFunc`, which passes `Canceled`), so the axiom is true of Go; the ghost set is what makes the
  invariant say so. General: any program that tells a cancelled context from an expired one needs it.
- **Status.** Done (2026-11-25): Perennial `lean` `0fd2c2394` (perennial#705). `cancelCtxInv` has an index
  `A : GoInterface → Prop`, the errors `err` may take, fixed when the context is made (`withCancel`'s new
  argument); `isCancelCtxOfA c γ P A` is what `c.cancel` needs (with `A err`), `isCancelCtxOf` is `∃ A`
  (no right to cancel), `cancelCtx.Err` returns an error `A` allows. New `wp_WithCancel_genA` and
  `wp_WithCancel_Background_canceled` (allowed errors `(· = Canceled's value)`). The interim axiom is now a
  theorem from the latter (pin bump branch `context-canceled-proof/2026-11-25`).
- **Workaround here.** None yet: the premise is stated; the driver cannot produce it until Perennial does.
- **Proposed change.** `cancel()`'s post also gives that the new context's `Err()` returns `Canceled`'s
  value on every call when the parent was not done first (for instance a parent whose `PDone` is `False`,
  `Background()`'s): `cancelCtx.cancel` stores `Canceled` only if `err` is unset, and `propagateCancel`
  sets the parent's error only if the parent finishes first. General: any program that tells a cancelled
  context from an expired one needs it.
- **Status.** Open (not started).
### goose passes a non-`int` size to `make` unconverted, which makes the call stuck (2026-11-24, kvraft-udp)
### `bag_nb_send_au(_now)`: a bag channel's non-blocking send (2026-11-24, branch `raft-retire/2026-11-24`)

- **Status.** bag_nb_send_au(_now): Perennial branch chan-bag-nb-send (3b51f8790), replaces kvreconf's
  BagSend and kvraft's queue_nb_send_au. **Done**: pinned (bca1cd2e5); the local copies deleted
  (`bagsend-perennial/2026-11-24`, landed).
### goose passes a non-`int` size to `make` unconverted, which makes the call stuck (2026-11-24, kvraft-udp)

- **Limitation.** Go accepts a size of any integer type in `make` (`make([][]byte, d.total)`, where `d.total`
  is a `uint32`). goose translates it as `FuncResolve go.make2 [st] #() (load uint32 ...)` and passes the w32
  value unconverted. `make2_slice` unfolds to `make3_slice` (`Golang/Defn/Slice.lean:130`), which compares
  its arguments with `<⟨go.int⟩`, and `lt_int` (`Predeclared.lean:284`) is defined only on w64 values. So
  the call is stuck: a correct Go program has no proof.
- **Who.** kvraft-udp's `reassembler.add` (`examples/raft/kvraft/udptransport.go`).
- **Workaround here.** The Go code converts the size itself: `make([][]byte, int(d.total))` (same behaviour).
- **Proposed change.** goose converts every `make` size and capacity argument whose type is not `int` to
  `int` (`Convert t go.int`), as the Go spec's conversion of a typed integer size to `int` does. An untyped
  constant needs no conversion.
- **Status.** Open.
### `sync.Mutex` has no spec for an owned (unshared) mutex (2026-11-25, claim #34 stage 2)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `9089d0ccf` (etcd-grove#93): `Proof/sync/MutexOwned.lean` (`sync.lockedMutex`, `sync.wp_Mutex_Lock_owned`, ..., `sync.init_Mutex_locked`) and `Proof/sync/RWMutexOwned.lean`; the local `Proof/sync/MutexOwned.lean` and `mvcc/PlainRWMutex.lean` deleted. `mvcc/RWMutexWLocked.lean`'s `init_RWMutex_wlocked` stays (Perennial has no write-locked `init_RWMutex`).

- **Limitation.** Perennial's `sync.Mutex.Lock`/`Unlock` specs take `isMutex m R`, a lock invariant allocated
  for good (`init_Mutex`, an `inv`), so a mutex that a constructor locks before it shares the object cannot be
  given its real lock invariant afterwards.
- **Who needs it.** `membership.NewClusterFromURLsMap`'s `genID` (`MemberIDs`) and `bootstrapNewClusterNoWAL`'s
  `MemberByName` lock the new cluster's mutex before `Finalize` makes `isRaftCluster` of it.
- **Workaround.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/OwnedMutex.lean`: `lock.lock`/
  `lock.unlock` of an owned lock (the first compare-and-swap with the whole points-to), and from them
  `internal.sync.Mutex.wp_{Lock,Unlock}_owned`, `sync.Mutex.wp_{Lock,Unlock}_owned` (zero value to
  `sync.lockedMutex` and back) and `RaftCluster`'s promoted pair. Derived from the trusted code, no trust.
- **Proposed change.** The same lemmas in Perennial's `Golang/Theory/Lock.lean` and `Proof/sync/`.
- **Status.** Not proposed yet.

### `sort.Sort` with a `Less` that answers anything: `sort.Sort.wp_anyLess` stays an axiom (2026-11-24, sortslice, claim #18)
### `runtime.callers` may fill its buffer every time: `zap.Stack` cannot be proved (2026-11-23, zap-z2, claim #40)

- **Limitation.** Perennial `ca6df841b`'s trusted `runtime.callers` (`TrustedCode/runtime.lean`) writes an
  arbitrary prefix of `pcbuf` and returns its length `n`, any `0 ≤ n ≤ len(pcbuf)`, on every call. zap's
  `stacktrace.Capture(skip, Full)` (`internal/stacktrace/stack.go:48-53`) doubles its buffer while
  `numFrames == len(pcs)`: `for numFrames == len(pcs) { pcs = make([]uintptr, len(pcs)*2); numFrames =
  runtime.Callers(skip+2, pcs) }`. In the model every iteration may fill the buffer, so the buffer grows
  until `make` cannot allocate it (an allocation past the address space; at the latest after 57 doublings
  of 64, where `len(pcs)*2` overflows and `make` panics with a negative length): a model execution that
  fails, where Go cannot (a goroutine's stack is finite, at most 1 GB on 64-bit: fewer than 2^27 frames, so
  `Callers` returns `n < len` once `len` exceeds the depth). Partial correctness does not help: the loop
  terminates, by a panic. `zap.Stack(key)` = `StackSkip(key, 1)` = `String(key, stacktrace.Take(2))`, and
  `Take` calls `Capture(skip+1, Full)`.
- **Needed by.** `zap.Stack.wp_proof` (the backend's `batchTx.UnsafeRange`/`UnsafeDelete`/`unsafePut` log a
  stack on their `Fatal` path), which stays a trust-boundary axiom.
- **Proposed change.** The trusted model bounds the stack depth: `callers` returns `n < len(pcbuf)` once
  `len(pcbuf)` exceeds a fixed bound on a goroutine's frames (e.g. `2^27`: the 1 GB maximum stack,
  `runtime/debug.SetMaxStack`'s default on 64-bit, over the 8-byte minimum frame), still any `n` below it;
  Go evidence beside `goose/model/runtime/callers_test.go` (a deep recursion's `Callers` with a buffer
  larger than its depth). A trusted-model change: for upamanyus's review.
### `io.Discard`'s value and `discard.ReadFrom` (2026-11-27, hraft-iocopy)

- **Limitation.** Perennial's `io.isInit` said only that `Discard` holds some fixed `Writer`, and nothing of
  `blackHolePool`; `discard.ReadFrom` was a name only. So `io.Copy(io.Discard, r)` (copyBuffer's `ReaderFrom`
  branch) was stuck.
- **Who needs it.** `io.Copy_Discard.spec` (`Spec/io/Copy.lean`), a callee of hashicorp/raft's
  `Raft__installSnapshot` (drains the snapshot stream).
- **Change.** Perennial `148615524` (landed, no review needed: proofs and a translation): `io.toml` translates
  `discard.ReadFrom` with its body; `io.isInit` gains `"#HDiscardV"` (`Discard` holds `discard{}`) and
  `"#HblackHolePool"` (`sync.isPool` of 8192-byte buffers, `New` not nil), proved from the translated initializer.
  Existing users are unaffected (new conjuncts before `"_"`). Needs the pin bump (#9).

### `io.WriteString` names only (2026-11-24, phase 7 S5)

- **Limitation.** Perennial's `io` translates `WriteString` as a name only (`Perennial/Code/io.toml`), so a
  proof of code that calls it is stuck there.
- **Who needs it.** `net/http/internal`'s chunked writer (`chunkedWriter.Write`, `Close`;
  `Net/Proof/net/http/internal/`), which the Transport writes chunked request bodies through (S5's client
  half); next, the server's `chunkWriter` and the Transport's head writer (`bufio.Writer.WriteString`).
- **Workaround.** `Spec/io/WriteString.lean` states Go's behavior (the `StringWriter` assertion, else
  `Write` of the string's bytes) and the Links take it as a hypothesis (`Net/Proof/net/http/Results.lean`,
  `section chunked`). No axiom, no `sorry`.
- **Proposed change.** Translate `io.WriteString` with its body in Perennial, with this spec and its proof
  (seven lines of Go; the `[]byte(s)` conversion's slice).
- **Status.** Not proposed yet.

### `net/url.ParseRequestURI` unreachable over bodies: `strings.Cut`/`ToLower`/`Index`/`Count` names only (2026-11-23, models-rpc-http)

- **Limitation.** Go's `url.parse(rawURL, true)` calls `strings.ToLower` (always, on the scheme), `strings.Cut(rest,
  "?")` (whenever the URI does not end in a lone `"?"`), and on other inputs `strings.Count`, `Index`, `Contains`;
  Perennial translates them as names only (and `Cut`/`Index` reach `bytealg.IndexByteString`, untranslated, assembly).
  Besides, `setPath`'s `escape` reads `net/url`'s `table` (a `[[skip]]` variable of the main tree's `Code/net/url.toml`),
  and the main tree's `net/url` is names-only (project etcd), so translating it with bodies rebuilds every importer
  (`zap`, `rafthttp`, `types`).
- **Who needs it.** net/http's `readRequest` (the request URI of net/rpc's `CONNECT /_goRPC_`), `Net/Proof/net/http/`.
- **Workaround.** In the model (`models/net/http/textproto_model.go`, MODEL, pending the user's review):
  `modelParseRequestURI`, Go's result on a `/`-initial path of bytes `net/url` leaves alone (`modelPathByte`), Go's
  function on every other URI; translated with its body and proved; evidence `internal/httpdifftest`'s
  `TestReadRequestURI` (every byte after `/`, inside a path and after `//`, 2000 random paths; `URL`'s every field).
- **Proposed change.** `strings.ToLower` (ASCII fast path), `Cut`, `Index`, `Count` translated in Perennial with
  `bytealg.IndexByteString`/`CountString` as trusted models (as `LastIndexByteString` is translated), with specs; then
  `net/url`'s `parse` with its bodies.
- **Status.** Not proposed yet.

### `sync.NewCond.spec` does not say its result is not `nil`; `context.WithValue` names-only (2026-11-23, models-rpc-http)

- **`isParentCtx` done (pin `f7f22b5e0`, 2026-12-12).** Perennial `56232e2a4` (etcd-grove#93): `isParentCtx` is `nilDoneCtx ∨ isContext`, `ctxBg` and `wp_WithCancel_ctxBg` in Perennial; `Net/Proof/context/CtxBg.lean` deleted and the axiom `context.WithCancel.wp_proofValBg` proved from `wp_WithCancel_ctxBg`.

- **Limitation.** (1) `NewCond.spec`'s post is `isCond c m`, without `⌜c ≠ null⌝` (the struct field
  points-to it holds does not give it: no lemma relates `structFieldRef` and `null`). A lazily made
  condition variable (`if cr.cond == nil { cr.cond = sync.NewCond(&cr.mu) }`, net/http's `connReader.lock`)
  needs it: with `cv = nil` stored, the next `lock` would store again into a field already read-only.
  (2) `context.WithValue` has no body in Perennial's translation (and `Background()` is not an `isContext`),
  so net/http's `Serve` (`WithValue(baseCtx, ServerContextKey, s)`) and `conn.serve`
  (`WithValue(ctx, LocalAddrContextKey, ...)`) are stuck at that call.
  (2026-11-24, S5 batch 10) Also: `WithCancel`'s Perennial specs (`WithCancel.spec`, `wp_WithCancel_gen`'s
  `isParentCtx`) take a parent that is `Background()`/`TODO()` or an `isContext` (or a `*cancelCtx`).
  A `*valueCtx` chain over `Background()` is neither (its `Done()` is `nil`, which no `isContextDone`
  describes), yet it is what `conn.serve` cancels: `WithCancel(WithValue(WithValue(Background(),
  ServerContextKey, s), LocalAddrContextKey, la))`. Both calls block `conn.serve` and `Serve`.
- **Who needs it.** net/http's server (`Net/Proof/net/http/`, `notes/dsverify-net-port-plan.md`, phase 5.2).
- **Workaround.** (1) `wp_NewCond_nn` (`Net/Proof/net/http/ConnReaderLemmas.lean`): Perennial's proof of
  `NewCond` over the translated body, the allocation's non-null kept. (2) (2026-11-24, S5 batch 11) Two
  **interim pending hypotheses** of the linked results that use them (not axioms; approved as interim by
  coordinator-E on #24, 7139755664, each with a Go test and an adversarial review): `context.WithValue.specPtr`
  (`Net/Spec/context/WithValuePtr.lean`: `WithValue` of a non-nil parent and a pointer key returns a fresh
  `*valueCtx` with its three fields, read-only) and `context.WithCancel.specValBg`
  (`Net/Spec/context/WithCancelValBg.lean`: `WithCancel` of `Background()` or a `*valueCtx` chain over it,
  `context.ctxBg` in `Net/Proof/context/CtxBg.lean`, gives what `wp_WithCancel_Background` gives with
  `PDone' := True`). Go evidence (go1.27.3): `examples/stdlib/ctxhyp/` (`TestWithValuePtrKey`,
  `TestWithValueExcluded`, `TestValueCtxFieldsNeverWritten`, `TestWithCancelValBg`, `TestNetHTTPChain`).
  Retired by: `WithValue`'s body over Perennial's `internal/reflectlite` model (reflection S0.5, Perennial branch
  `reflect-s05`); `isParentCtx` widened to `ctxBg` chains (then `specValBg` is a corollary of `wp_WithCancel_gen`).
  Adversarial review (`axiom` skill, 2026-11-24): both sound, no counterexample
  (`notes/axiom-review/context-interim-hypotheses.md`); evidence moved to `examples/stdlib/ctxhyp/`.
  **2026-11-25: made per-function trust-boundary axioms** (Upamanyu's option (a), #18 7144816148):
  `context.WithValue.wp_proofPtr` (`Net/Proof/context/WithValuePtr.lean`) and
  `context.WithCancel.wp_proofValBg` (`Net/Proof/context/WithCancelValBg.lean`), so that `http.Serve`'s
  rpc spec is a closed linked result (`net.http.Serve.wp_rpc`); retired the same way.
  **Constraint on `reflect-s05` (and any later `reflect` spec):** a `*valueCtx`'s embedded `Context` field is
  exported, so Go's reflection can write it from outside `context` (`Elem().Field(0).Set`,
  `TestReflectWritesEmbeddedContext`). `specPtr`'s `↦□` on it is sound only because every write needs full
  ownership: a future `reflect.Value.Field`/`FieldByName`/`Set` spec must require ownership of the struct (not
  just `reflElem`) and must never apply to memory a `↦□` covers.
- **Proposed change.** (1) `NewCond.spec`'s post with `⌜c ≠ null⌝` (the proof has it). (2) `WithValue`
  translated with its body (its `reflectlite.TypeOf(key).Comparable()` check modelled) and a spec giving
  `isContext` of a value context over `isContext` or `Background()`; `isParentCtx` widened to a `*valueCtx`
  chain over `Background()`/`TODO()` (`propagateCancel` returns at `Done() == nil`).
- **Status (2026-12-02).** (2)'s `WithValue` part landed: Perennial `eb2ce8e04`, pin bump on branch
  `pin-withvalue/2026-12-02`; `context.WithValue.wp_proofPtr` is a theorem (entry "`context.WithValue`
  translated with its body" under "Landed"). `WithCancel.wp_proofValBg` (the `isParentCtx` part) stays.
  (2026-12-02, helper lv of the grpc track, #81 group L) The other half of (2), `isContext` of a `*valueCtx`
  over an `isContext` parent, is also what `metadata.AppendToOutgoingContext` needs (its post gives
  `context.isContext` of the `*valueCtx` `WithValue` makes; branch `grpc-leaves/2026-12-02` left it an axiom).
  `isContext parent` alone may not suffice: the child's `Value(&cancelCtxKey)` and `parentCancelCtx(child)`
  run Go's `value(parent, …)` loop, which reads the parent chain's fields, not the parent's `Value` method.
### `encoding/binary`'s `AppendUint32` has no spec (2026-11-23, phase7-s2-core)

Perennial translates `bigEndian` with its bodies but specifies only `Uint32`/`Uint64`/`PutUint32`/
`PutUint64`. The grpc model's frame writers call `binary.BigEndian.AppendUint32`; proved here from the
translated body (`Spec/encoding/binary/bigEndian__AppendUint32.lean`, its proof: load the global, a
four-byte slice literal, `wp_slice_append`). Proposed: the `Append*` methods of both byte orders in
Perennial (`Perennial/Spec/encoding/binary/`), with the pointer-method lifts of `PtrMethods.lean`.

### `time.Until` has no spec; `strings.LastIndex` has no model (2026-11-23, phase7-s2-core)

The grpc model's `createHeaderFields` calls `time.Until` (the `grpc-timeout` field) and
`strings.LastIndex` (the audience of per-RPC credentials). Perennial translates `Until` with its body
but states no spec: stated and proved here as `time.Since`'s (`Spec/time/Until.lean`, its proof the
same `repeat'` over the same callees). `LastIndex` is names-only (the entry "`strings.LastIndex` and
`log.Print` have no model" below, net/rpc's): `createHeaderFields`' credentials branch is stuck on it
until Perennial models it, or the model replaces it by a backwards byte loop as net/rpc's did (a
trusted-model change, for the user). Proposed: `time.Until.spec` beside `Since`'s in Perennial;
`LastIndex` as in that entry.
### `sort.Slice` is names-only: `mvcc.hashStorage.Store` stays an axiom (2026-11-23, ps2-crc32-merge, claim #18)

- **Limitation.** Perennial proves `sort.Sort` (and `slices.Sort`/`SortFunc`) only for a `Less` that agrees with
  a strict weak order. `lease.leasesByExpiry`'s `Less` reads the clock, so the lease package and bbolt's
  `Tx.write` use etcd-grove's trust-boundary axiom `sort.Sort.wp_anyLess` (`Spec/sort/SortAnyLess.lean`:
  a permutation, no order).
- **Proposed change.** In Perennial: order-free copies of the `pdqsort` helper proofs (each index bounded by
  the slice, never by `Less`'s answers, as Go's code is), proving `sort.Sort`'s permutation-only spec. Found
  while porting the helpers for `sort.Slice` (sortslice, the `*_func` copies, since dropped).
- **Status.** Not started.

### klog's printf path: `bytes.Buffer.WriteByte`, `fmt` over `[]string`, `fmt.Fprint` (2026-11-23, klog-leaves, #25)

- **Limitation.** klog's `printfDepth` (`klog.go:764`: `Errorf`, `Warningf`, `Verbose.Infof`) ends
  with `buf.WriteByte('\n')` on its `*buffer.Buffer` (which embeds `bytes.Buffer`); Perennial's
  `bytes` translates `Buffer.Write`, `Bytes`, `Len`, `String`, ... but not `WriteByte` (names-only).
  The compactor's `Errorf`/`Infof` calls pass `[]string` arguments (`c.client.Endpoints()`), on which
  Perennial's `fmt` model is stuck (reflection into a slice; here `fmt.SprintfSlice`/`ErrorfSlice` are
  axioms for that reason), so `fmt.wp_Fprintf` does not cover `klog.argsOk`. `Verbose.InfoS`'s
  `printS` also calls `fmt.Fprint` (of a `*bytes.Buffer`, a `Stringer`) and `strconv.AppendQuote`,
  neither with a spec.
- **Who needs it.** The axioms `klog.Errorf`, `klog.Warningf`, `klog.Verbose.Infof`,
  `klog.Verbose.InfoS` (`Proof/k8s_io/klog/v2/`); `klog.V` is proved without them.
- **Workaround.** The four stay trust-boundary axioms.
- **Proposed change.** `bytes.Buffer.WriteByte` translated and proved (as `Write`); `fmt`'s model
  printing a slice of basic-typed elements by reflection (`%v`/`%s`); `fmt.Fprint`'s spec;
  `strconv.AppendQuote`'s. With the first two, the three printf axioms become proofs over trusted
  models of klog's sink only (`loggingT.header`, `loggingT.output`, the `sync.Pool` buffer pool).
- **Status (2026-11-24, pin `580868e54`).** `fmt.Fprint` is modelled with a spec in Perennial
  (`08164dd00`, `Perennial/Spec/fmt/Fprint.lean`); `WriteByte`, slices in the `fmt` model and
  `strconv.AppendQuote` are still missing, so the klog axioms stay.
- **Status (2026-11-24, pin `b3f2fc485`).** `strconv.AppendQuote` (and `Quote`) translated and proved in
  Perennial (`327b68826`, `strconv.wp_AppendQuote`). The klog axioms stay: `bytes.Buffer.WriteByte` and
  slices in the `fmt` model are still missing, and klog itself translates only `V`, `VDepth`, `newVerbose`,
  `Level.get`, `logging` (`Code/k8s_io/klog/v2.toml`), so retiring `Verbose.InfoS` means translating
  `InfoS`/`printS` and klog's sink and proving them: not a mechanical step of a pin bump.
### Dist adequacy bounds threads by steps (2026-11-23, dsv-epaxos)

- **Limitation.** The distributed adequacy's thread bound is the step count (+ 2): a run's
  `threadBound` is what its steps could have forked. Net's net/rpc server (`ServeCodec`,
  `ServeConn`, `Accept`; hence `HandleHTTP`/`Serve`) needs `threadBound GF ≤ 2^31`, so a kit using
  it is covered only for executions of fewer than `2^31 - 1` steps, not `2^63`.
- **Who needs it.** dsv-epaxos (`notes/dsv-epaxos.md`, "Findings / open points" 1:
  `epaxos_remote_robust`'s step bound `2^31 - 1`); any kit serving net/rpc.
- **Workaround.** The statement's step bound is `2^31 - 1` (stated, honest; review of #24).
- **Proposed change.** A dist adequacy that bounds live threads (`threads ≤ 2^31`, a premise on the
  run) while allowing `2^63` steps would restore the `2^63` bound.
- **Status.** Done: perennial#690 (`goose_dist_adequacy_below` and crash variants), lean's pin
  580868e54 (5f5f28beeb); epaxos and swiftpaxos moved to `2^63` steps with `2^31` threads on
  dsv-steps63 (notes/dsv-epaxos.md, "Step bound 2^63").

### Goose copies Go doc comments' tabs into Lean doc comments (2026-11-23, dsv-rabia)

- **Limitation.** `glang/lean.go`'s `leanComment` keeps a Go doc comment's tabs; a doc comment
  whose lines start with a tab (Rabia's, indented with tabs throughout) fails to parse ("tabs are not
  allowed").
- **Who needs it.** dsv-rabia (`notes/dsv-rabia.md`): every package of the fork.
- **Workaround.** `etc/goose.py`'s `Project.expand_comment_tabs` (set for `dsv-rabia`): the tabs in
  the translation's comments become four spaces (the lab's `goose.sh` did the same); the Go source
  stays the fork's.
- **Proposed change.** `leanComment` expands tabs.
- **Status.** Not proposed yet.

### Goose converts to another package's constant type without importing its module (2026-11-23, dsv-rabia)

- **Limitation.** `err == redis.Nil` (go-redis v8: `const Nil = proto.Nil`, of type
  `internal/proto.RedisError`) is translated as a `Convert` to
  `github_com.go_redis.redis.v8.internal.proto.RedisError.ty`, but the translation of the calling
  package (`rabia/roles/server/layers/proxy`) does not import that package's module: "Unknown
  identifier".
- **Who needs it.** `Proxy.redisExecuteCmd` (dsv-rabia, `notes/dsv-rabia.md`).
- **Workaround.** `Dsverify/Code/rabia/roles/server/layers/proxy.toml` leaves `Proxy.redisExecuteCmd`
  names only (the kit never uses Redis: `Conf.StorageMode` 0).
- **Proposed change.** goose imports the package of every named type it emits, a constant's type
  included.
- **Status.** Not proposed yet.
### `atomic.Value.Store` into a non-empty cell may panic in the model: the feature gates' `Add` (2026-11-23, featuregate, claim #36)

- **Limitation.** Perennial's trusted `Value.Store`/`Swap` (`TrustedCode/sync/atomic.lean`) may `Panic` (`ArbitraryInt`)
  whenever the cell is non-empty, because the model cannot compare the stored and new values' dynamic types (Go panics
  only when they differ); `Value.Store.spec` requires the cell to hold `nil`. Both feature gates store again into a
  filled cell: etcd's `featureGate.Add` (`pkg/featuregate/feature_gate.go`, `f.known.Store(known)` after `New` stored
  one) and Kubernetes' `AddVersioned`/`SetFromMap` (`component-base/featuregate`). So neither gate's registration
  can be proved over the model.
- **Who needs it.** `features.NewDefaultServerFeatureGate.wp_proof` (etcd), `k8s_io.apiserver.pkg.features.init_0_ok`
  (k8s), and through the gate `addFeatureGateMetrics.wp_proof`.
- **Work-around here.** None: the three stay trust-boundary axioms.
- **Proposed (general).** Model the type check: `GoInterfaceOk` carries its dynamic type (`fi.ty`), so `Store`/`Swap`/
  `CompareAndSwap` can compare the old and new values' types (panic only when they differ, as Go), and their specs
  take `ownValue u 1 x` with `x = nil ∨ x.ty = v.ty` instead of `x = nil`. **Status.** Done in Perennial
  `87ffd73b7` (a pure `TypeOfEq` instruction; specs over any `x` with `sameTypeOrNil x v`), in the pin since
  `71de6f043` (2026-11-23). The three axioms above are not yet proved over it: the second increment
  (2026-11-23, branch `featuregate-2`) found each blocked elsewhere. `featuregate.New` calls `maps.Clone`
  (below, "Generic maps and slices iterators"); `init_0_ok`'s input map is built by `version.MustParse`
  (`regexp`) and `DefaultMutableFeatureGate_init` states nothing of the gate's state; `addFeatureGateMetrics`'s
  spec is unprovable as stated (ledger, 2026-11-23).
  (2026-11-23, branch `maps-featuregate`) With `maps.Clone` now specified, `NewDefaultServerFeatureGate`
  is blocked one step further: etcd's `featuregate.MutableFeatureGate` (what `New` returns and
  `NewDefaultServerFeatureGate` calls `Add` on) names `*flag.FlagSet` in `AddFlag`, and no project
  translates the standard library's `flag`, so goose leaves the interface's `underlying` opaque; the
  conversion `*featureGate -> MutableFeatureGate` and the method call need `t ≤u InterfaceType ...`
  (`InterfaceSemantics.method_interface_ok`). Translating `flag` names-only (tried: etcd project,
  `flag=`, `Code/flag.toml`) brings its untranslated initializers (`ErrHelp`, `errParse`, `errRange`
  via `errors.New`; `CommandLine = NewFlagSet(os.Args[0], ...)`; `Usage`, a func literal) and its
  `init` function (`CommandLine.Usage = commandLineUsage`). The four variables can be `[[skip]]`ped as
  pflag's are; the `init` function cannot, so it needs either a new trust-boundary axiom
  `flag.initFuncsOk` (**for approval**) or `CommandLine`/`NewFlagSet`/`FlagSet`/`init` translated
  with bodies and proved (`os.Args[0]` needs `os.Args` non-empty, a fact of `os`'s package). The rest
  of the proof is unblocked: `New`/`Add`/`Enabled`/`defaultFeatures`/`specialFeatures` translate
  (`featuregate.toml` translate list `New`, `featureGate.Add`, `featureGate.Enabled`,
  `defaultFeatures`, `specialFeatures`, `setUnsetAlphaGates`, `setUnsetBetaGates`, `allAlphaGate`,
  `allBetaGate`; imports `flag`, `fmt`, `maps`, `sync`, `sync/atomic`, `go.uber.org/zap`), the struct
  `featureGate` is then translated, and what remains is a local spec of `maps.Copy` (translated in
  Perennial, no spec), the facts of `featuregate`/`features` (`apply/Base.lean`/`BaseApply.lean`), and
  the proofs.
  (2026-11-23, branch `featuregate-3`) **Done, without a Perennial change and without an axiom:**
  `features.NewDefaultServerFeatureGate.wp_proof` is a theorem. go1.27's `flag.init` handles an empty
  `os.Args` itself (`if len(os.Args) == 0 { CommandLine = NewFlagSet("", ExitOnError) }`), so no
  non-empty fact of `os.Args` is needed: `os`'s fact only records `Args`' slice read-only. `flag` is
  translated here (project etcd, `flag=`, `Code/flag.toml`), as `os` is, because a Perennial `flag`
  would import Perennial's `os`, which must never meet this repository's. `maps.Copy`'s spec is proved
  here (`Spec/maps/Copy.lean`, generic, over Perennial's translation), and the same spec is in
  Perennial `6965e6194` (`maps` below). `featureGate.Add`'s `Store` into the filled `known` uses
  `71de6f043`'s `sameTypeOrNil` (same map type). Still open from this entry: `init_0_ok`,
  `DefaultMutableFeatureGate_init` (k8s `component-base/featuregate`, `regexp`), `addFeatureGateMetrics`.

### `float64(c)` of an untyped integer constant did not step; prometheus's metric methods need `math.Float64bits` (2026-11-22, prove-ps2-metrics, claim #18)

- **Limitation.** goose emits `Convert go.untypedInt go.float64` for a unary untyped-integer constant in a
  float context (`g.Add(-1)` in `gauge.Dec`, `val * -1` in `gauge.Sub`), and `Float64Semantics` had no rule
  for it: the translation was stuck. `gauge.Set`/`Add`/`Sub` and `counter.Add` call `math.Float64bits`/
  `Float64frombits`, names-only at the pin.
- **Work-around here.** None: the branch `prove-ps2-metrics/2026-11-22` is built against Perennial
  `680fbbc03` and waits for the pin to reach it.
- **Proposed (general).** mit-pdos/perennial#682 (the int-to-float conversions, through #676's `ratToFloat64`)
  and mit-pdos/perennial#675 (the bit casts). **Status.** Both merged (#675 in the pin `1a0322fc6`, #682 as
  `680fbbc03`); waits for the pin bump (#9).
### `math.Sqrt` names-only: translated over a trusted `sqrt` in mit-pdos/perennial#675 (2026-11-22, prove-ps2-succ)

- **Limitation.** `math.Sqrt` had no body at the pin, so `v2stats.FollowerStats.Succ` (its standard deviation) stayed a
  trust-boundary axiom after the IEEE 754 floats (perennial#654).
- **Who needs it.** `v2stats.FollowerStats.Succ.wp_proof` (branch `prove-ps2-succ/2026-11-22`: proved, landed with
  the pin).
- **Proposed change.** perennial#675 (merged, branch `math-sqrt`): `Sqrt`, `Float64bits`/`Float64frombits` (the
  `unsafe.Pointer` views, under the plain-memory rules), `IsNaN`, `IsInf`, `Abs`, `NaN` translated with specs and
  proofs; `sqrt` trusted as an arbitrary float, because gc compiles it to `SQRTSD` (a compiler intrinsic), whose NaNs
  differ from the Go body's (measured: `Sqrt(-1)` is `0xfff8000000000000`, the body's `0x7ff8000000000001`), so
  translating the body would be unfaithful.
- **Status.** Done: merged, pinned at Perennial `74471ecd8` (2026-11-22).

### The robustness theorems' standard-library leaf axioms: what the pinned Perennial lacks (2026-11-21, claim #26, branch `prove-stdlib-leaves/2026-11-21`)

- **Done here, no Perennial change.** `bufferM.ownBuffer_new` is a theorem, `ownBuffer` a definition
  (`Proof/bytes/Buffer.lean`: Perennial's `bytes.ownBuffer` plus `buf`'s capacity).
- **Limitation (`context.WithCancelTodo`).** `WithCancel(TODO())` is translated, and most of it
  proves from the code here (`TODO()`'s `Done`/`Deadline` from `emptyCtx`, `propagateCancel(TODO(), c)`
  returning at once on its `nil` `Done()`, `wp_WithCancel_gen_of` whose own `isParentCtx` premise is
  unused), but its cancel function runs `c.cancel(true, Canceled, nil)`, and Perennial's
  `cancelCtx.cancel.spec` (through `removeChild.spec`) takes `isParentCtx` of the parent, which is
  `Background()` or an `isContext`; `TODO()` is neither (its `Done()` is `nil`). A local proof would
  copy `cancelCtx.cancel`'s 190-line proof to change one premise. Proposed: `isParentCtx` admits
  `todoCtxVal` (Go treats both empty contexts alike: `parentCancelCtx` returns `false` on a `nil`
  `Done()`, `removeChild` returns), with `removeChild`'s and `propagateCancel`'s cases for it; then
  the local axiom is a theorem as above.
- **Limitation (the rest).** At the pin `d648cfe22` (and Perennial `lean` head `04ed1c622`) none of
  these has a body or a spec in Perennial, so each stays a local axiom:
  - `bytes.Buffer.Write`, `bytes.Buffer.Bytes`: `bytes.toml` translates `Buffer.Read`/`empty`/`Reset`
    only (needs `Write`, `Bytes`, `grow`, `tryGrowByReslice`, `growSlice`; `growSlice`'s `recover`);
  - `io.Pipe`, `io.PipeWriter.CloseWithError`, `io.MultiReader`: not in `io.toml` (`pipe`'s mutex and
    channels; `multiReader` is translated as a type only);
  - `slices.Clone`, `slices.Concat`, `slices.ContainsFunc`: not in `slices.toml` (generic, plain Go);
  - `strings.Contains`, `strings.SplitN`, `strings.ToLower`: not in `strings.toml` (`Contains` over
    `stringslite.Index` and `bytealg` (assembly: a trusted model), `SplitN` over `genSplit`,
    `ToLower` over `unicode` and `Builder`);
  - `fmt.ErrorfSlice`, `fmt.SprintfSlice`: Perennial's trusted `Sprintf`/`Errorf` model is stuck on a
    slice argument under `%v`/`%s` (reflection into a slice);
  - `os.Getenv`, `os.Getpagesize`: `os` is names-only (a model of the process environment, and
    `syscall.Getpagesize` = 4096 on linux/amd64);
  - `math.Ceil`: `math` translates only its tables (and `FloatOps` has no laws);
  - `rand.Int63n`: `math/rand` is names-only (`globalRand`, its lock and source);
  - (2026-11-22, prove-ps2-rqb) `rand.Float64`, likewise (client/v3's `jitterUp`: the trust-boundary
    axiom `rand.Float64.wp_proof`, `Proof/math/rand/Float64.lean`);
  - `sort.SliceIsSorted`: names-only, through `reflectlite.ValueOf(x).Len()` (the entry below);
  - `context.WithValue`: `context.toml` excludes it (`reflectlite.TypeOf(key).Comparable()`);
  - `context.WithCancelValCtx`: `WithCancel` of etcd's `valCtx` takes `propagateCancel`'s last
    branches (the `afterFuncer` assertion and the goroutine selecting on `parent.Done()` and
    `child.Done()`), which Perennial's `cancelCtx.propagateCancel.spec` does not cover (its parents:
    `Background()` or an `isContext`, whose `"#HParentCC"` finds a `*cancelCtx`); a proof also needs
    a channel invariant for `client/v3`'s never-closed `valCtxCh` from its package initializer.
- **Proposed.** Translate (or model, where assembly or reflection is reached) and specify each in
  Perennial, then restate the local specs as theorems over Perennial's; for `WithCancelValCtx`, a
  `propagateCancel` spec for a parent whose `Done()` is a channel that is never closed.
- **Status.** Not started in Perennial (to be filed by the claim's coordinator).
- **Re-surveyed at the pin `b3f2fc485` (2026-11-24, branch `stdlib-leaves-3`).** Retired since the list
  above: `bytes.Buffer.Write`/`Bytes`, `slices.Clone`/`Concat`, `context.WithCancelTodo`
  (`stdlib-leaves-670`), `rand.Int63n`/`Int31` (`rand-retire`); `fmt.SprintfWalName` becomes a theorem
  over real `fmt` stage 1's `fmt.wp_Sprintf_walName` with the pin bump to `50596346c` on
  `prove-ps2-fmtstage1/2026-11-24` (not at `b3f2fc485`, whose `Sprintf` model leaves `%0Nx` arbitrary).
  Nothing else is coverable at `b3f2fc485` (no Perennial change since `47ec64a9d` touches these
  packages but `encoding/binary`'s varints and `fmt.Fprint`). What each remaining one needs:
  - `strings.Contains`/`SplitN`/`ToLower`, `slices.ContainsFunc`, `io.Pipe`/`PipeWriter.CloseWithError`,
    `os.Getenv`/`Getpagesize`, `sort.SliceIsSorted`, `context.WithValue` (`math.Ceil`/`Pow`: retired below): still names
    only in Perennial, as above (`slices.ContainsFunc` is plain generic Go: adding it, with `IndexFunc`, to
    `slices.toml` and a spec is the cheapest of them);
  - `binary.WriteUint8`: `binary.Write` is translated now, but a named type of underlying `uint8` misses
    `intDataSize`'s fast path and takes the reflection path (`reflect.Indirect`, `encoder.value`);
  - `io.MultiReader`: Perennial's `bytes.wp_MultiReader_buffer` (a `*Buffer` then a reader keeping
    `io.readerOkOut`) is the proof, but the local spec's reader is `backend.readerStreams rc Φ`, an opaque
    that only the `io.Pipe` axiom gives: the proof needs `readerStreams` defined as an `io.readerOkOut`
    contract (errors `ptrTyped`), which makes the trusted `io.Pipe` post say more (an approval), and the
    spec needs `isPkgInit pkg_id.io` and `io.EOF`'s global, which `createSnapBody`'s proof must pass;
  - `errors.AsNoMatch`: Perennial's `errors.As.spec` returns some `b` and `v'`, too weak for
    `RET #false; l ↦ v` (needs a no-match triple in Perennial);
  - `context.WithCancelValCtx`: unchanged (`propagateCancel`'s goroutine branch);
    `context.madeCancelCtx_of_isCancelCtx` is a theorem since 2026-12-28 (`madeCancelCtx` defined:
    Perennial's `isCancelCtxOfX` with the stored errors `X` hidden);
    known limitation (2026-11-26): a `reflect.New` zero `cancelCtx` counts as made by `context`
    (`reflect.New.spec` with `reflNew_pointsto` gives its points-tos, hence `isCancelCtxOfX`); sound because
    no consumer reads its `Context` field (`madeCancelCtx`'s docstring lists them;
    `notes/axiom-review/madecancelctx-per-index.md`);
  - `fmt.SprintfSlice`, `fmt.ErrorfSlice` (`[]Decision`, a slice of structs: `printValue`, stuck by
    design in the model and in real `fmt`: a fork rewrite per perennial#671), `fmt.ErrorfStrs` (`%q` of a
    `[]string`: real `fmt` stage 1.5), `fmt.Sscanf`/`SscanfWalName` (no `Sscanf` in Perennial);
  - `time.Time.Format.wp_proofBroken`: `time`'s formatting is names only.
- **Retired (2026-11-26, branch `strings-contains/2026-11-26`).** `strings.Contains`: Perennial branch
  `strings-contains` (`200ab1aa8`, off its `lean` `62ed5bb7f`, not landed) adds `Contains` to
  `strings.toml`'s `translate` (the real Go, `Index(s, substr) >= 0`, over the already translated
  `Index`) and proves `strings.wp_Contains` (`RET #(decide (substr <:+: s)); True`), so
  `Proof/strings/Contains.lean` is a theorem from it (statement unchanged; the proof takes
  `[strings.Assumptions]`, which every caller's package assumptions give, as for `HasSuffix`).
- **Retired (2026-11-26, branch `math-ceil-pow/2026-11-26`).** `math.Ceil`, `math.Pow`: Perennial branch
  `math-ceil-pow` (`1ba9dfe4b`, perennial#709, reworked after Upamanyu's review; not landed) translates
  `Ceil` and `Pow` with the pure Go on their path (`pow`, `isOddInt`, `Modf`, `Trunc`, `Floor`, the
  portable `floor`/`ceil`/`trunc`, `Copysign`, `Frexp`, `Ldexp`, `Exp`, `Log`, ...). The amd64 assembly
  they reach is replaced by Go models (`goose/model/overlay/math`, no TrustedCode): `archFloor`/`archCeil`/
  `archTrunc` are the portable bodies on non-NaN inputs and some NaN on NaNs, and `archExp`/`archLog` are
  some float64. A differential test against the real assembly and gc's ROUNDSD covers 2.2M inputs. The
  branch also has a goose change for `x++`/`x--` at float types (`pow`'s `yf--; yi++`) and fixes
  `blank_asm`'s reading of `GLOBL d<>+0(SB)`. It proves `math.wp_Ceil` and `math.wp_Pow` (some
  `float64`), so `Proof/math/Ceil.lean` and `Proof/math/Pow.lean` are theorems from them (statements
  unchanged). The proofs take `[math.Assumptions]`, which etcdserver's, workqueue's and gryffnet's
  package assumptions give. math's initializer now imports `internal/gomodel`, so the generated
  PkgTables changed.

### otel trace's `maxSpan` and `var _` assertions: two goose limits (2026-11-21, prove-otel4)

- **Limitation 1 (the guard).** `var maxSpan = newSpanLimits()` (`go.opentelemetry.io/otel/trace` v1.47.0,
  `auto.go:622`) is refused by goose's modelcheck (R4, `docs/design/unsafe-memory.md`: a call returning a
  pointer-free struct in a package-variable initializer, which gc may inline and build in place). Here the callee's
  literal elements are `firstEnv(...)` calls returning `int`s, which cannot overlap `maxSpan`, but the guard does not
  look at callee bodies. The doc says any change to the guard's rule needs the project owner's approval: not
  proposed by this repository; `maxSpan.init` stays in `go_opentelemetry_io.otel.trace.opaqueInitsOk`.
- **Limitation 2 (axiomatized aliases).** goose declares a names-only type alias as `opaque X : go.GoType`, but
  every reference to an alias names its descriptor `X.ty` (`TypeIdent`), as a translated alias declares it. In
  go1.27 `encoding/json.Marshaler` is an alias (`= jsonv2.Marshaler`, `v2_encode.go:206`), so otel trace's four
  `var _ json.Marshaler = ...` assertions do not compile (`Code/encoding/json.lean` is names-only), and with them
  every `var _` of the package (goose's `"_"` selects them all): 11 entries stay in `opaqueInitsOk`. Today such a
  reference is avoided by translating the alias itself (`protoimpl.toml`), which for `json.Marshaler` needs
  `encoding/json/v2` translated (reflect, an `init`).
- **Tried (not proposed).** goose declaring an axiomatized alias's descriptor `opaque X.ty` (patch
  `/shared/tmp/otel4/alias.patch`, goose's tests pass) makes the `var _` assertions compile, and the rest of the tree
  builds (with encoding/json's `IsPkgInit` instance moved from `apply/Base.lean` to `mvcc/Base.lean`), but the
  initializer still does not step: `Convert TraceID.ty encoding.json.Marshaler.ty` needs `Marshaler.ty` known to be
  an interface type, which an opaque descriptor is not; `attributeOption{}` also needs a `wp_slice_literal` step.
  So retiring these entries needs `json.Marshaler`'s target translated (the alias in `Code/encoding/json.toml` and
  `encoding/json/v2`'s `Marshaler`, names-only), on top of the goose fix: not done (the PR was not opened).
- **Done here.** The other four initializers (`tracerProviderInstance`, `autoInstEnabled`, `start`, `ended`)
  translated: `opaqueInitsOk` from 15 entries to 12.

### Goose keeps a struct axiomatized when a field's type is another package's alias (2026-11-21, prove-k8s4)

- **Limitation.** `translate_types` fails a type whose definition mentions an alias of another package
  (`goose/util/autotypes.go`: "alias from another package"), whatever that package's translation does with
  the alias. So `watch.FakeWatcher`/`RaceFreeFakeWatcher` (field `logger klog.Logger`, klog translating
  `Logger = logr.Logger`) stay opaque, and the `var _ Interface = &FakeWatcher{}` checks of `watch`'s
  initializer cannot be stepped: `watch.opaqueInitsOk` stays.
- **Workaround.** None: the axiom stays.
- **Proposed change.** Goose decides such an alias with the imported package's own translation decision
  (its configuration in the same configuration directory, extended by `ExtendFilter`), with the goose example
  `xpkgalias`: Perennial PR mit-pdos/perennial#646 (in review). Then `watch.toml` imports `sync` and klog and
  translates `DefaultChanSize` and `_` (`/shared/tmp/k8s4/watch-toml.patch`), and gen-init proves `watch`'s
  initializer.
- **Status.** Open (PR #646 in review).

### `strconv.Atoi` had no body: landed in Perennial `78ac98e99`, not yet in the pin (2026-11-21, prove-metrics3)

- **Limitation.** Perennial translated `strconv` without `Atoi`, so otel trace's `firstEnv` (`maxSpan =
  newSpanLimits()`, `trace/auto.go:622-690`, v1.47.0) could not be stepped and stays in
  `go_opentelemetry_io.otel.trace.opaqueInitsOk`.
- **Landed.** Perennial `78ac98e99` (on `lean`): `strconv.Atoi` and `internal/strconv.Atoi` translated, with
  specs (a nil error, `ErrSyntax` or `ErrRange`, wrapped by `toError` in `strconv`; the number unspecified) and
  proofs.
- **Status.** Waiting for a pin bump past Perennial `7ad4f91b1` (its crash-token channel updates need
  `ncfupd_of_fupd` in this repository's channel proofs: the coordinator's). Then: translate otel trace's
  `maxSpan`, `newSpanLimits`, `firstEnv` (over `os.Getenv`'s spec and `strconv.wp_Atoi`) and its other
  initializers (`/shared/tmp/extlib-metrics3-triage.md`).

### `-x` of a `float64` does not step: `Float64Semantics` has no `GoNeg` (2026-11-21, prove-metrics3)

- **Limitation.** `FloatOps` has `float64Neg`/`float32Neg`, but `Float64Semantics`/`Float32Semantics`
  (`Perennial/Golang/Defn/Predeclared.lean`) give no rule for `GoUnOp GoNeg go.float64` (only the untyped
  constant's `neg_untyped_float`), so a run-time float negation is stuck.
- **Needed by.** x/time/rate's token bucket: `reserveN`'s `lim.limit.durationFromTokens(-tokens)` (`rate.go:357`),
  which `Limiter.Reserve` and `Limiter.Wait` run (their axioms stay; the rest of the bucket, `advance`,
  `durationFromTokens`, `tokensFromDuration`, the lock, steps: draft proofs in `/shared/tmp/metrics3/rate-draft/`).
- **Workaround here.** None: the two functions stay trust-boundary axioms.
- **Proposed (general).** `neg_float64 (v : w64) : ⟦GoUnOp GoNeg go.float64, #v⟧ ⤳[under] #(float64Neg v)` and its
  `float32` twin, completing the existing scheme (a trusted-semantics change: Perennial's `fix-semantics` workflow,
  with the user's sign-off).
- **Status.** Landed: Perennial `c14cca87a` (#654, IEEE 754 floats: `neg_float64`/`neg_float32`, relational,
  `wp_float64_neg`), in the pin since `d845edaf90`. `Limiter.Reserve` is proved over the real code
  (prove-metrics-float, 2026-11-22: `reserveN`, `advance`, `durationFromTokens`, `tokensFromDuration` translated).

### `ExponentialBuckets` and `math.Ceil` after the IEEE 754 floats: what is still missing (2026-11-22, prove-metrics-float, claim #27)

- **`ExponentialBuckets`.** Its translation needs nothing new (`histogram.go:315`, `panic`, `make`, a loop of
  `start *= factor`), and Perennial `c14cca87a` steps every operation. What its spec (exact buckets, `expBuckets`:
  `start`'s bits plus `i * 2^52`) needs is the doubling law, now a theorem of Perennial's model rather than an
  assumption: for a positive normal `x` (`2^52 ≤ x.toNat < 0x7FE0000000000000`, sign clear),
  `float64Encodes (float64Mul x 0x4000000000000000) f ↔ f = x + 2^52` (`mulDef`'s `round false (m * 2)` of a
  significand on the grid: `floorLog2 ((2^52 + T) * pow2 k) = 52 + k`, `roundHalfEven` of an integer, `encode` of a
  normal). It is a fact about Perennial's own definitions that belongs to no Go package, so it goes to Perennial's
  `Perennial/Golang/Theory/Float.lean` (CLAUDE.md, "There is no `Proof/Lib/`"), with the general `floorLog2`
  characterization (`pow2 (floorLog2 a) ≤ a < pow2 (floorLog2 a + 1)` for `a > 0`) it rests on. Until then
  `prometheus.ExponentialBuckets.wp_proof` stays an axiom (its spec re-read against v1.24.1: true, no float edge case
  reached: `start` normal and positive, `factor = 2`, every bucket normal; the product after the last may overflow
  to `+Inf`, unused).
- **`math.Ceil`.** Perennial's `math.toml` translates only constants and tables: `Ceil` has no body, and on amd64
  (and arm64, 386, ...) it is `archCeil`, assembly (`floor_amd64.s`: `ROUNDSD` with SSE4.1, else a bit-level
  fallback), behind `haveArchCeil`, an opaque constant of the translation. Proposed: translate `Ceil`/`ceil`/`floor`/
  `Modf` and model `archCeil` (or `haveArchCeil = false` with a trusted equivalence: `ceil`'s Go body is exact),
  with a spec (the least integral float `≥ x`; NaN, `±Inf`, `±0` unchanged). Until then `math.Ceil.wp_proof` stays
  an axiom (its spec, some `float64`, is true: `Ceil` never panics).
- **Status.** Not started (to be filed by the claim's coordinator). `ExponentialBuckets`: worked around locally
  (small-leaves-2, 2026-11-23, claim #35): the doubling law and what it rests on (`pow2_add`, `pow2_lt`,
  `floorLog2_eq`: `pow2 e ≤ a < pow2 (e + 1) → floorLog2 a = e`, `roundHalfEven_nat`, the bits of `pack`) are
  private lemmas of `Proof/github_com/prometheus/client_golang/prometheus/ExponentialBuckets.lean`, whose
  `wp_proof` is now a theorem over the translated body. They are proved from Perennial's definitions (no
  assumption), so moving them to Perennial's `Theory/Float.lean` is still the proposal; the proof file then
  drops its copies.

### Float facts: `FloatOps` has no laws, so no float-dependent panic can be excluded (2026-11-20, prove-promdeep)

- **Limitation.** `FloatOps` (`Perennial/Golang/Defn/PostLang.lean`) is a field of the semantics class with no laws:
  `float64Leb`, `float64Add`, `uint64ToFloat64`, ... are arbitrary functions. A proof cannot show
  `¬ (float64(n) < 0)` for an unsigned `n`, nor relate the float order to the bits' order, and an axiom here stating
  such a fact would be false of some instance (inconsistent), so a local workaround can only keep the whole function
  behind an axiom.
- **Needed by.** prometheus (`/shared/tmp/extlib-promdeep-triage.md`): `counter.Add`'s `if v < 0 { panic }` (inside
  `NewCounter`'s and `CounterVec.WithLabelValues`'s posts, `metric.counterSpec`), `newHistogram`'s bucket checks
  (`bucketsOk` is stated over the bits' order), `ExponentialBuckets` (exact doubling); also x/time/rate's token bucket
  and `lessor.Promote` (smalllibs, etcdstorage).
- **Workaround here.** The functions stay trust-boundary axioms.
- **Proposed (general).** IEEE-754 binary64 facts as assumptions of the semantics (a `FloatLaws` class over
  `FloatOps`, required by `go.Semantics` or by the packages that need it): the order of finite non-negative floats is
  their bits' order, `uint64ToFloat64`/`int64ToFloat64` of a non-negative integer is non-negative and finite, NaN
  compares false, doubling a normal float whose result is normal adds `2^52` to its bits. Or a full model (Lean's
  `Float` is opaque to the kernel; a bit-level IEEE model would be checkable). Each law is true of Go's `float64`.
- **Status.** PR https://github.com/mit-pdos/perennial/pull/648 (pgaps, 2026-11-21; review by upamanyus):
  the sign facts `counter.Add` needs (`lt_zero_false_of_sign_clear`: a float64 with a clear sign bit is not
  `< +0`; `{int64,uint64,int32,uint32}ToFloat64_sign_clear`), with float64/float32 negation steps (`neg_float64`,
  `neg_float32`, which x/time/rate's `reserveN` needs: `-tokens`); Go evidence `docs/design/float/float_test.go`.
  The order and doubling laws (histogram buckets, `ExponentialBuckets`) are not in it. Float-to-integer
  conversion already steps (Perennial `08d191151`, an arbitrary integer): `lessor.scheduleCheckpointIfNeeded` is
  proved on the current pin (pgaps); `lessor.Promote` is blocked by its spec (ledger 2026-11-21), not by floats.

### `wp_apply` with a `have`-local spec can close the goal with `sorry` (2026-11-20, k8s-authz)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `481915e00` (etcd-grove#93): `wp_apply_core` without recovery, regression tests `ProgramLogic/WpApplyNoSorryTest.lean`.

- **Limitation.** In `Proof/k8s_io/apimachinery/pkg/util/errors/aggregate__visit.lean`, `have hrec :=
  IHn m Hm sl' ys' f I; wp_apply hrec $$ [$HI] as HI` reported no error, skipped the tactics after it
  ("never executed") and left the theorem using `sorry`; without `$$ [$HI]` it failed with `unknown free
  variable`. The term check of `ProofMode.lean` ("the proof would contain `sorry`") did not catch it.
- **Needed by.** Any proof that applies a local (induction-hypothesis) spec.
- **Workaround.** `wp_bind` the call and `iapply hrec` (aggregate__visit, aggregate__Error).
- **Proposed change.** Find why `wp_apply` loses the local hypothesis (its context reversion) and make
  the elaboration failure an error.
- **Status.** Not started.

### `unsafe` and `reflect` beyond plain bytes: what all of etcd needs (2026-11-20, survey)

- **Limitation.** Perennial models byte views of pointer-free types only (R1-R5 of its
  `docs/design/unsafe-memory.md`, for bbolt), and `reflect` is names-only. That leaves 23
  reflect axioms here (`Spec/reflect/`, `Proof/reflect/Values.lean`), and every protobuf
  operation is an axiom per message type (`Spec/google_golang_org/protobuf/proto/`).
- **Needed by.** A proof of etcd that includes grpc, net/http and protobuf-go (at etcd's pins:
  grpc v1.84.0, protobuf-go v1.36.12, x/net v0.59.0, Go 1.27.3). Almost all of the `unsafe` is
  in protobuf-go's `internal/impl` and `reflect/protoreflect`, which every generated `*.pb.go`
  calls. v1.36.12 has no reflect-only `purego` build any more, so avoiding that `unsafe` would
  take a fork. grpc's and net/http's direct uses are few: `RegisterService`'s `Implements` check,
  `unwrapNopCloser`'s `Field(0)`, a type-name test, `reflect.DeepEqual`, and `go:linkname`
  (naming only). They also reach `errors.As`, `fmt`'s `%v`, `sort.Slice` and `atomic.Value`.
- **Requirements.** Seven requirement snippets, each a minimized copy of the real code with its
  location, one package per Go package whose semantics they constrain: `examples/specreq/unsafe/`
  (the offset-driven codec, `ProtoReflect`'s `*Msg`-as-`*messageState` pun with pointer atomics,
  `protoreflect.Value`'s interface headers and `unsafe.String`) and `examples/specreq/reflect/`
  (struct tags against the raw descriptor, grpc's registration, net/http's unwrapping,
  `errors.As`). Their `doc.go` files name the capabilities: U1 field layout for every type,
  U2 representation-compatible casts of pointer-carrying types (cells hold words with
  provenance, not bytes), U3 the representations of strings, slices and interfaces (empty and
  non-empty interfaces differ), U4 pointer atomics through casts; R1 type descriptors as values
  (identity, Kind, Elem, fields with tags and offsets, method sets, Implements: Goose keeps no
  struct tags today), R2 `reflect.Value`'s operations (map and slice ones included), R3 the
  bridge (offsets, `Pointer`, `NewAt`). The reflective facts the snippets' panics depend on are
  about constants (tags, raw descriptors, method sets), so a proof should discharge them by
  computation on the translation, not by hand.
- **Workaround here.** The axioms above.
- **Proposed.** Not designed. A semantics of unsafe and reflect is adequate for etcd only if
  every snippet is provably panic-free from it.
- **Status.** Requirements only. (2026-11-24, branch `specreq-reflect-cov/2026-11-24`) The reflect
  snippets now cover every reflection use pattern of the verified code and the libraries it reaches
  (22 files, `examples/specreq/reflect/doc.go`'s table; the unsafe-dependent ones in `unsafedep.go`),
  translated by goose project `specreq-reflect`, for the reflection semantics being designed.

### Adequacy's thread bound is about every execution, so it caps the step count: landed, in the pin since `c44b74871` (2026-11-19, the closed theorems' step bounds; the distributed form since `1b144292b`, 2026-11-20)

- **Limitation.** `goose_adequacy` (`Perennial/GooseLang/Adequacy.lean`) takes the thread bound as
  `RealThreadsBelow T n`: *every* execution of at most `n` steps keeps fewer than `T` threads. A
  program whose goroutine count an adversarial schedule can grow (a ticker that fires while its
  goroutines are never scheduled: every etcd example, the trace check's harness) can only discharge it
  as `T = n + 2` (`realThreadsBelow_of_one`), and a proof that needs a constant thread bound (a
  `WaitGroup` backed by thread tokens: `2^28` for etcd, `2^31` for the trace check) then caps the
  step count at it. That is why the etcd, k8s and mvccfull closed theorems have `n + 2 ≤ 2^28` and
  the trace check had `n + 2 ≤ 2^31`. The same holds for the crash and distributed variants
  (`RealCrashThreadsBelow`, `DistCrashThreadsBelow`), hence `Robust`'s bounds.
- **The change** (Perennial `3b4acdf9a`, docs `c44b74871`, on `lean` 2026-11-19; reviewed with Perennial's
  `review-trusted`: OK, its one gap the README/reference docs (R6), fixed):
  `Perennial/GooseLang/AdequacyAlong.lean`, `RealNstepsBelow T n ρ κs ρ'` (an execution every
  configuration of which has fewer than `T` threads) and `goose_adequacy_below`/`goose_invariance_below`,
  which conclude about every such execution of fewer than `N` steps. The proof of `goose_adequacy`
  already used the premise only along the given execution; no axiom (`#print axioms`: Lean's three).
  `goose_adequacy_of_below` derives the old theorem.
- **Uses.** The trace check (branch `tracecheck-thread-bound`): `init_adequate_below`
  (`examples/lib/etcdstart/Adequacy.lean`), `raft_tracecheck_safe` at `n + 4 ≤ 2^61` and
  `RealNstepsBelow (2 ^ 31) n`. (2026-11-20, branch `robust-threads`) The etcd examples, through
  `goose_adequacy_start` restated over `RealNstepsBelow` (this repository's axiom, `Proof/runtime/Start.lean`;
  its old form the theorem `goose_adequacy_start_all`) and `etcdstart`'s `etcd_adequate*_below`: 22
  closed theorems at `RealNstepsBelow (2 ^ 28) n` and `n + 12 ≤ 2^40` (the backend's write-back budget,
  `backend.wbInit = 2^40 - 1`, a proof constant: next to raise, with mvcc's and the server's
  `receiptBound ≤ 2^48`).
- **The distributed form** (Perennial `910c71c0e`, docs `1b144292b`, on `lean` 2026-11-20; `review-trusted`:
  OK): `DistCfgThreadsBelow` and `DistCrashNstepsBelow boots T n c κs c'` in `DistLang.lean` (a
  distributed execution, crashes included, every configuration of which has fewer than `T` threads on
  every node), with `nsteps`, `start`, `mono`, `of_threadsBelow`, `of_single`. `Robust` quantifies over it
  (`Robust crashing stable g threads bound`). The adequacy theorems over it landed with perennial#690
  (Perennial `09a0f88cd`, pin `580868e54`, 2026-11-24): `goose_crash_adequacy_below` (over
  `RealCrashNstepsBelow`), `goose_dist_adequacy_below` (over `DistCrashNstepsBelow []`),
  `goose_dist_crash_adequacy_below`, `goose_dist_mixed_crash_adequacy_below`. Users: `bboltfs`
  (#30, `Robust.of_single_crashing_below`), the dsverify kits (dsv-steps63). The other crash and
  multi-machine examples still state `threads := bound + 1` and can move the same way.

### `go.NotInterface` of the predeclared named types; the standard-library axioms that only bodies would discharge (2026-11-19, branch `prove-stdlib/2026-11-19`)

- **Limitation.** `go_method_resolve_step` needs `[go.NotInterface tunder]`, and Perennial's
  instances (`Golang/Theory/PostLifting.lean`) are per type constructor (`notInterface_Named`, ...):
  none matches `go.int64` (`def int64 := go.Named go!"int64" []`, not reducible) or the other
  predeclared types. So a value method of a named type over a predeclared one, called through
  goose's pointer wrapper (`(*time.Duration).Nanoseconds`), has no step.
- **Workaround here.** `Proof/time/Duration__Nanoseconds_ptr.lean`: a local
  `haveI : go.NotInterface go.int64 := ⟨by simp [go.int64]⟩` (a proof, no axiom).
- **Proposed change.** `NotInterface` instances for the predeclared types (or make them
  reducible), next to `notInterface_Named`.
- **Also (the stdlib group of trust-boundary axioms).** Of `strings.{Contains,HasSuffix,SplitN,
  ToLower,TrimSuffix}`, `strconv.{FormatBool,FormatInt,FormatUint,Itoa,ParseBool,ParseInt}`,
  `binary.{ReadInt64LE,ReadUint64,WriteUint64,WriteUint8}` (`binary.Read`/`Write`, through
  `reflect`), `errors.Join`, `io.{ReadFull,CopyN}` and `time.Duration.{Seconds,String}` (floats,
  formatting), the pinned Perennial (`3afd77e35`) translates none of the bodies (names only), so
  each stays an axiom here until Perennial's `*.toml` translates it (`Seconds`: never, a float).
  The cheap ones to translate: `strings.HasSuffix`/`TrimSuffix`/`Contains` (over
  `internal/stringslite`), `strconv.FormatBool`/`ParseBool`, `io.ReadFull`/`ReadAtLeast`.
- **Status.** Partly done (2026-11-20, Perennial `e9988b5cd`, branch `prove-stdlib`): Perennial
  translates and proves `strings.HasSuffix`/`TrimSuffix` (over `internal/stringslite`'s),
  `strconv.FormatBool`/`ParseBool`, `errors.Join`, `time.Time.IsZero`/`Time.Unix`/`time.Unix` and
  `sort.StringSlice`'s methods; the axioms here became theorems over them. The rest is open.

### `SprintfOut` of a literal prefix and of `pre%vmid%v` (2026-11-18, k8s 7g)

- **Missing.** `fmt`'s inversions (`Perennial/Proof/fmt/Base.lean`) go one byte at a time
  (`byte_inv`) or name whole formats (`v_str`, `str_x`, ...); nothing copies a `%`-free literal in one
  step, nor computes a format of the shape `lit%vlit%v`.
- **Who needs it.** `storage.Preconditions.Check`'s message (`KPre.failMsg`, k8s 7g: the checker's
  model compares two `NewInvalidObjError`s by their messages).
- **Workaround.** `k8s.sprintfOut_lit` and `k8s.sprintfOut_v2` in
  `Proof/k8s_io/apiserver/pkg/storage/InvalidMsg.lean`, from `byte_inv`, `strArg_inv`, `v_str`.
- **Proposed.** `SprintfOut.lit_inv` (a `%`-free literal) beside `byte_inv`. Status: recorded, not
  proposed yet.

### `≤u` to an interface does not chain through a named interface alias (2026-11-18, k8s 7g)

- **Missing.** `method_interface_ok` needs `[t ≤u go.InterfaceType elems]`. For `meta.List`
  (goose: `List'.ty`, underlying the reducible `List'.underlying := metav1.ListInterface.ty`, itself
  a named interface) instance search does not find `List'.ty ≤u InterfaceType _`, though both
  `List'.ty <u metav1.ListInterface.ty` and `metav1.ListInterface.ty ≤u InterfaceType _` are found
  (the outParam of the first is the reducible `List'.underlying`, not syntactically the type the
  second instance is keyed on). `wp_auto` then makes no progress on `accessor.GetResourceVersion()`.
- **Who needs it.** The maintainers' checker's `listResponseRV`/`equalListResponse` (k8s 7g step 3).
- **Workaround.** In the proof: `haveI : List'.ty ≤u InterfaceType _ :=
  ⟨hle2.underlying_unfold.trans hle1.underlying_eq⟩` from the two found instances
  (`Model__listResponseRV.lean`, `Model__equalListResponse.lean`).
- **Proposed.** Goose emits the alias's `underlying` instance at the aliased type itself (or the
  transitive instance unfolds reducible outParams). Status: recorded, not proposed yet.

### Generic maps and slices iterators: `maps.Keys`/`Clone`/`Equal`, `slices.Sorted`/`Collect`/`AppendSeq` (2026-11-17, k8s 7g)

- **Missing.** Perennial translates the standard library's `maps` names only (no bodies), and
  `slices.Sorted`, `slices.Collect`, `slices.AppendSeq`, `slices.Values` names only, so no generic
  spec of them exists. They are small, generic and need no reflection: `maps.Keys(m)` is a closure
  ranging over `m`; `slices.Sorted(seq)` is `Collect` then `Sort`; `Collect` is
  `AppendSeq(nil, seq)`, a range over a function iterator (which goose already translates:
  `testdata/examples/semantics/range_func.go`); `maps.Equal` is a length test and a loop with
  `==` on a `comparable` value type; `maps.Clone` calls the runtime's `maps.clone` (linkname).
- **Who needs it.** The maintainers' checker in the k8s etcd3 driver (k8s 7g,
  `notes/k8s-7g-scope.md` Q8): `slices.Sorted(maps.Keys(s.Items))` in `Model.list`/`listItems`, and
  the D30g patch's `maps.Clone`/`maps.Equal` of `NeedsRewrite`. Any later Go code ranging over
  sorted map keys (a common idiom since Go 1.23) needs the same. (2026-11-23, claim #36) etcd's
  `featuregate.New` (`known := maps.Clone(defaultFeatures)`, a `map[Feature]FeatureSpec`), and its `Add`/
  `SetFromMap`/`GetAll`/`DeepCopy` (`maps.Copy`): `features.NewDefaultServerFeatureGate.wp_proof` stays an
  axiom until `Clone` has a spec at that type (the local `maps.Clone.spec_strBool` is at `map[string]bool`
  only; a second local instance would be a new trust-boundary axiom, for approval).
  (2026-11-23, `featuregate-3`) Perennial's `maps` (`70706ce5e`) specifies `Clone` and `Equal`
  generically; `Copy` is translated with no spec. This repository proves one (`Spec/maps/Copy.lean`,
  `maps.Copy.spec`, at any `M1 M2 ↓u map[Kt]Vt` with safe keys: `dst ↦$ D ∗ src ↦${dq} S` to
  `dst ↦$ (S ∪ D)`, by `wp_map_for_range`; its loop state `maps.copyPrefix`, `Proof/maps/CopyPrefix.lean`).
  **Landed in Perennial** `6965e6194` (2026-11-23, the same spec and proof: `Perennial/Spec/maps/Copy.lean`,
  `maps.wp_Copy`, `maps.copyPrefix` in `Proof/maps/Base.lean`), not yet in the pin; this repository's
  copy (`Spec/maps/Copy.lean`, `Proof/maps/{Copy,CopyPrefix}.lean`) goes at the pin bump that brings it
  (requested on #9).
- **Workaround here.** Four trust-boundary specs at the checker's types only
  (`Spec/maps/Keys.lean`: `maps.Keys.spec_objMap`, which states what `slices.Sorted` returns on the
  iterator; `Spec/maps/Clone.lean`, `Spec/maps/Equal.lean` at `map[string]bool`), each with a Go
  test (`examples/k8s/etcd3/trustspecs_test.go`). They go when the pin reaches the change.
- **Proposed change (translation and proofs only, no new assumption).**
  1. Translate `maps` with bodies: `Keys`, `Values`, `All`, `Equal`, `EqualFunc`, `Copy`, `Collect`,
     `Insert`, `DeleteFunc`; `Clone` with a model of `runtime.maps.clone` as a loop of inserts over a
     fresh map (`make(M, len(m))` then `for k, v := range m { r[k] = v }`), which is the observable
     behavior (a fresh map, same entries; `nil` for `nil`), stated in the model's docstring.
  2. Translate `slices.Collect`, `AppendSeq`, `Sorted`, `SortedFunc`, `Values`, `All` with bodies.
  3. Specs over `ownMap` (with `SafeMapKey` for the key type) and an iterator protocol: a predicate
     `seqYields f P xs` ("running `f` with a yield that accepts yields `xs` in order, under the
     resource `P`"), produced by `maps.Keys` (`xs` some order of the domain, `P` the map points-to),
     consumed by `Collect`/`AppendSeq`/`Sorted` (`Sorted` at an ordered element type: the sorted
     permutation, at `string` by `go.GoStringLt`, reusing `slices.Sort`'s spec); `Equal` at a
     strictly comparable value type (`b = true ↔ m1 = m2` for non-nil maps; nil maps as empty);
     `Clone` (`m ↦$ M` fresh, or `nil` for `nil`).
- **Status (2026-11-17).** Proposed only (no Perennial branch). To be designed and reviewed on a
  branch off Perennial's `lean` when the user wants it.
- **Status (2026-11-23).** Item 1 done in Perennial `70706ce5e` (in the pin): `maps` translated with
  bodies (`clone` over the semantics instruction `InternalMapClone`), with proved generic specs of
  `Clone` and `Equal` (`maps.wp_Clone`, `maps.wp_Equal`). Here (branch `maps-featuregate`) the
  names-only `Code/maps` is gone and `maps.Clone.wp_proof_strBool`/`maps.Equal.wp_proof_strBool` are
  theorems from them (trust base -2). Still open: iterator specs (`Keys`, `slices.Sorted`/`Collect`,
  item 3's protocol), so `maps.Keys.wp_proof_objMap` stays an axiom; and a spec of `maps.Copy`
  (translated, no spec), which `featuregate.Add` needs.
- **Status (2026-11-23, maps-keys).** The iterator specs are in Perennial `ccfeb3895` (in the pin):
  `maps.wp_Sorted_Keys_string`. `maps.Keys.wp_proof_objMap` is a theorem from it (trust base -1), with
  its premise `GMap.size M ≤ 2^62` added to `spec_objMap` (ledger, 2026-11-23) and supplied by the
  k8s checker's model invariant (`itemsRO`).


### Goose's guard R4 refuses deepcopy-gen's copies of pointer-free structs (2026-11-18, k8s deep copies)

- **Limitation.** `modelcheck.Assign` (`docs/design/unsafe-memory.md`, R4) reports every copy of a
  pointer-free struct between two memory places whose bases differ. deepcopy-gen writes two such
  copies that cannot partially overlap: `*out = new(T); **out = **in` (the destination is the
  allocation of the line before: `LifecycleHandler.Sleep`, a `*SleepAction`), and
  `out.F = in.F` with `in`, `out` two `*S` of a struct `S` that holds pointers (`NodeStatus`'s
  `out.DaemonEndpoints = in.DaemonEndpoints`): R3 makes every `unsafe` view of a non-plain type
  stuck, so two `S` objects are the same or disjoint, and so are their fields at the same path.
- **Needed by.** The deep copies of `Pod` and `DaemonSet` (`LifecycleHandler.DeepCopyInto`) and of
  `Node` (`NodeStatus.DeepCopyInto`), `etc/gen-k8s-deep.py`; their `DeepCopyObject.wp_proof` stay
  trust-boundary axioms (`Proof/k8s_io/api/{core,apps}/v1/*__DeepCopyObject.lean`).
- **Workaround here.** None: the two functions are not translated (Goose's `trusted` does not apply
  to methods), so their callers' copies are not proved.
- **Proposed change.** Two exemptions in `modelcheck.Assign`, each a syntactic argument like the
  existing ones: (1) a dereference whose base was assigned a fresh allocation by the statement just
  before in the same block (`*out = new(T)` then `**out = ...`); (2) the same field path on both
  sides from two bases of the same pointer type `*S`, `S` not pointer-free.
- **Status.** Not started.

### A range-loop spec for slices (2026-11-18, k8s deep copies)

- **Missing.** Perennial has `wp_string_for_range` and `wp_map_for_range`, but no spec of
  `slice.forRange` (only its unfolding, `pure_wp_slice_for_range`, to a counter loop).
- **Workaround here.** `wp_slice_for_range` in `Proof/k8s_io/api/DeepCopyBase.lean` (a loop that
  only reads the slice, an invariant `P i`, a body that ends normally); the generated modules
  remove the instance `pure_wp_slice_for_range` locally so that `wp_auto` stops at the
  `slice.forRange` the spec is about.
- **Proposed change.** A general `wp_slice_for_range` in `Theory/Slice.lean` (with
  `forRangePostcondition`, as the string one), and a way to apply it after `wp_auto`.
- **Status.** Not started.

### `io.NewSectionReader`, `io.CopyN` without bodies (2026-11-18, S4, branch `s4-io`)

- **Missing.** Perennial's `io.toml` translates `io` names-only for `NewSectionReader`, `CopyN`,
  `Copy`, `copyBuffer`, `LimitReader`, `(*LimitedReader).Read` and `(*SectionReader).Read`
  (`Perennial/Code/io.lean`), so none can be stepped. bbolt's `Tx.WriteTo` (tx.go) copies its data
  pages with `io.CopyN(w, io.NewSectionReader(tx.db.file, dataOffset, dataSize), dataSize)`.
- **Workaround here.** Two trust-boundary axioms: `io.NewSectionReader.wp_proof`
  (`Spec/io/NewSectionReader.lean`) and `io.CopyN.wp_proof` (`Spec/io/CopyN.lean`), over the
  vocabulary of `Proof/io/SectionReader.lean` (`io.secReader`, opaque; the `io.ReaderAt` contract
  `io.readerAtOk`; `io.writerPlain`: no `ReadFrom`, which `copyBuffer` would call instead) and the
  backend's writer contract `backend.writerOk`. An `*os.File` meets `readerAtOk` from its racing
  read (`os.File.readerAtOk`, `Proof/os/ReaderAt.lean`). Not a part-local translation, for the reason
  of `io.ReadFull`'s entry below (`io` is imported by Perennial's other packages).
- **Proposed.** `io.toml`: translate the seven with bodies (`SectionReader`'s struct and its other
  methods may stay names-only; `EOF`, `ErrShortWrite` and `errInvalidWrite` are package variables
  already), and prove in `Perennial/Proof/io/` the two specs over a `ReaderAt` contract and a `Writer`
  contract (the latter moved from etcd-grove's backend to Perennial with `writerPlain`):
  `NewSectionReader` an allocation, `CopyN` a Löb induction over `copyBuffer`'s loop with the
  invariant "`written` bytes appended, the section and limited readers at `off + written`, `n -
  written` left", the type assertions `src.(WriterTo)` (a `*LimitedReader` has none) and
  `dst.(ReaderFrom)` (excluded by `writerPlain`) by the method sets goose emits. The axioms then
  become theorems with the same statements. Not yet proposed.
- **Status.** DONE (stdlib3, 2026-11-21): Perennial `9097e1e6d` translates the seven (`io.toml`);
  etcd-grove proves both specs over the translation (`Proof/io/NewSectionReader.lean`,
  `Proof/io/CopyN.lean`). `io.secReader` is now defined (the struct's points-to, with
  `NewSectionReader`'s premises), and `io.readerAtOk`'s post says the error is well-typed
  (`io.ptrTyped`: comparing it with `io.EOF` must step; `os.File.readerAtOk` proves it). The proofs
  stayed in etcd-grove (the contracts are etcd-grove's); moving them to Perennial is still open.

### `wp_auto`'s free-variable checks were exponential on struct values: landed, in the pin since `3afd77e35` (2026-11-18, perf2; pin bump 2026-11-19)

`k8s.etcd3.genFrom` (326s on CI): after `wp_apply wp_uidOf`, one `wp_auto` took 147s (202s profiled
under load), in no step of a second or more. Cause (gdb stack samples: 22 of 26 in
`Expr.containsFVar`): `unusedPointsto`, which `wp_auto` runs at its end for every local points-to and
every hypothesis, used `Expr.containsFVar`/`hasAnyFVar`, which walk an expression as a tree. A struct
value updated field by field (`in.Kind = ...; in.Val = ...; ...`) is `mk (p₁ v) … x … (pₙ v)` around
`v` once per update: a DAG of linear size but a tree of `n ^ k` nodes; for 34 fields and 5 updates one
`containsFVar` takes 580ms (reproduction: `n` = 4, 8, 16, 34 fields, `k` = 1..5 updates; 16 fields and
5 updates 18ms, 34 and 4 18ms, 34 and 5 580ms; `Expr.findExt?`, which visits each shared subterm once,
0ms for all). `wp_if_subst_closed` and the `PureWp` cache's scope check had the same pattern. Not
superlinear in the struct automation itself: the cost is in the number of field updates.

Perennial `cbc377b20` (landed on `lean` as `721050938`): `exprHasAnyFVar`/`exprContainsFVar`
(`Golang/Theory/ProofMode.lean`) through `Expr.findExt?`, used in those three places. Measured here
against the pin `6d365ee1a` with the two changed modules' `.olean`s overlaid (`lake env lean`, run beside
the base): `genFrom` 211s to 124s CPU (227s to 134s wall); `NewServer` (389s) and `NewServerR` (458s)
unchanged: their slow `wp_auto` steps are not this. Take it with the next pin bump.

### `solve_pkg_init` searched the package DAG without memoization: landed, in the pin since `3afd77e35` (2026-11-18; pin bump 2026-11-19)

Perennial `cb8e7bc67` (on `lean`): `pkgInitChain` remembers the packages whose dependencies were searched
without reaching the target (the same proof found). `EtcdServer.LeaseRenew` 220s to 175s (14 calls, 3.5s
each); it runs in nearly every proof's `wp_apply`/`wp_auto`. Take it with the next pin bump (a bump
rebuilds everything; no bump of its own).


### The thread-token `WaitGroup` joins have no `Add` by a member, during a `Wait` (2026-11-16, k8s 7f-5b)

- **Missing.** `sync.tokJoin` and `sync.tokJoinL` (`Perennial/Proof/sync/WaitGroupTokJoin{,L}.lean`)
  let only the holder of the exclusive `ownAdder` call `Add`, and `Wait` consumes `ownAdder`: the
  `added` count is split half in the invariant, half in `ownAdder` (`ownTokAuthDfrac γ.ndGn ½`), and
  `ownAdder` holds `ownWaitGroupWaiters γ 0`. So no goroutine can `Add` while another `Wait`s, even at
  a positive count. The raw specs allow it: `sync.WaitGroup.Add.spec`'s first disjunct (`oldc ≠ 0`)
  needs no waiter state, as Go's `Add` panics ("Add called concurrently with Wait") only when the
  count was `0`.
- **Who needs it.** k8s's watcher (`k8s.io/apiserver/pkg/storage/etcd3/watcher.go`, 7f-5b, the
  `ConcurrentWatchObjectDecode` branch): `run` waits on `resultChanWG` while
  `concurrentOrderedEventProcessing.scheduleEventProcessing` (itself a goroutine of the group,
  holding a count until its deferred `Done`) runs `wg.Add(1); go func(){ defer wg.Done(); ... }()`
  once per event, unboundedly; so the counter needs thread tokens (tokJoinL with pending level `1`
  fits the accounting: the scheduler holds `threadTokFrom 1`).
- **Workaround here (proposed, not written).** A local idiom over the raw `Add`/`Done`/`Wait` specs
  (no trusted text): tokJoinL's invariant without the `added` half in the adder, a member's `Add(1)`
  (`ownDone P ∗ levelTok p ⊢ … ownDone P ∗ ownPending True`), the counter at least the member's own
  unit, `Wait` giving the top-level `Done` propositions.
- **Proposed change.** `tokJoinL.WaitGroup.wp_Add_member`: a holder of `ownDone N p wg P` and a
  level-`p` token may `Add(1)` at any time, the new slot's `Done` proposition folded into `P`'s (or
  `True`), with the invariant's `added` count owned by the invariant (the adder keeping a fragment).
- **Status.** Open; hard stop of 7f-5b (2026-11-16), options to etcd-grove-02.

### `internal/stringslite.HasPrefix`/`HasSuffix` and `strings.HasSuffix` without bodies (2026-11-14, branch `wal-leaf6`)

- **Missing.** Perennial's `internal/stringslite.toml` translates nothing but `Clone` (trusted), and
  `strings.toml` has `HasPrefix` as a trusted model but not `HasSuffix` (names only). Two calls of
  the WAL cannot be stepped: `filepathlite.IsAbs(p)` is `stringslite.HasPrefix(p, "/")`
  (`path_unix.go`; the part translates `internal/filepathlite` with bodies, `LinuxFs/Code/
  internal/filepathlite.toml`), reached by `filepath.Abs`, `fileutil.IsDirWriteable`,
  `TouchDirAll`, `CreateDirAll`, `Create`; and `strings.HasSuffix(name, ".wal")` (`checkWALNames`,
  `parseWALName`).
- **Workaround here.** `strings.HasSuffix.spec` is a main-tree trust-boundary axiom
  (`Proof/strings/HasSuffix.lean`), linked in the WAL's `Link.lean` through the part's generated copy
  (`etc/gen-part-copies.py`; the same axiom, no new one); `filepathlite.IsAbs.spec` has no axiom and
  stays a hypothesis `h_filepathlite_IsAbs` of the six results that reach it. The part cannot
  translate `internal/stringslite` itself: its translation would declare Perennial's names
  (`Perennial.internal.stringslite.*`), which Perennial's `strconv`, `strings`, ... already import.
- **Proposed.** Translate `stringslite.HasPrefix` and `HasSuffix` with bodies (`len(s) >= len(prefix)
  && s[:len(prefix)] == prefix`; goose now translates string slicing, `Slice go.string`, as the
  part's `filepathlite.Dir` shows) and `strings.HasSuffix` (a call of `stringslite.HasSuffix`), with
  specs `RET #(decide (pre <+: s))` / `#(decide (suf <:+ s))` in `Perennial/Proof/{internal/
  stringslite,strings}/`. Then `filepathlite.IsAbs.spec` is proved in the part (`RET #(decide
  (p.head? = some (W8 47)))` from `go!"/" <+: p`) and the HasSuffix axiom becomes a theorem.
- **Status.** `HasSuffix` done (2026-11-20, Perennial `e9988b5cd`): `stringslite.HasSuffix`/`TrimSuffix`
  and `strings.HasSuffix`/`TrimSuffix` translated and proved, the axiom here a theorem.
  `stringslite.HasPrefix` (and `IsAbs`) still open.
  (2026-11-22, wal-safe session 8) `stringslite.HasPrefix`: drafted on Perennial branch `stringslite-hasprefix`
  (`d508df6ff`, off `lean` at `04ed1c622`, worktree `/shared/perennial-stringslite-hasprefix`, **not pushed**: the
  user pushes Perennial): `HasPrefix` translated with its body (from go1.26.3's source, as the committed
  `HasSuffix`), `internal.stringslite.HasPrefix.spec`/`wp_proof`, linked; its modules build. Here
  `filepathlite.IsAbs.spec` is proved (`Proof/internal/filepathlite/IsAbs.lean`) over the callee spec
  `stringslite.HasPrefix.spec` (`Spec/internal/stringslite/HasPrefix.lean`, a hypothesis with Perennial's
  statement), which goes once the pin reaches the branch.

### `bytes.HasPrefix` without a body (2026-11-30, branch `row3-marker-impl-wip/2026-11-30`)

- **Missing.** Perennial translates `bytes` with `HasPrefix` names-only. The WAL's `UnmarshalSnapDrop`
  (R3-38, wal.go:1000 at the fork's `fc5c79be4`) calls `bytes.HasPrefix(d, []byte(snapDropMagic))`.
- **Workaround here.** `Spec/bytes/HasPrefix.lean` states `bytes.HasPrefix.spec` (`RET #(decide (ps <+: bs))`,
  both slices only read), a callee hypothesis of `walRaftHsO_unmarshalDrop` and so of `walRaftHsO_own`
  (`RaftModel/Laws.lean`); no axiom. The WAL's own proofs take `WalHsOwn` (its new field `unmarshalDrop`).
- **Proposed.** Translate `bytes.HasPrefix` with its body (`len(s) >= len(prefix) && Equal(s[:len(prefix)],
  prefix)`), proved over `bytes.Equal.spec`, as `stringslite.HasPrefix` was; then the hypothesis goes.
- **Status.** Resolved (2026-11-30, Perennial `d76fe0fd5`, pinned by `a93a3c9c28`): `bytes.HasPrefix` translated
  with its body and linked as `bytes.wp_HasPrefix` (`Perennial.Proof.bytes.Link`), with the same statement
  (`Perennial.Spec.bytes.HasPrefix`). `Spec/bytes/HasPrefix.lean` is gone; the tester's `Adequacy.lean`
  passes `bytes.wp_HasPrefix` to `walRaftHsO_own`, and `tMain_linked`/`etcd_wal_crash_safety_bounded` no
  longer take the hypothesis.

### `append` does not model `growslice`'s `maxAlloc` limit (2026-11-14, branch `wal-small14`)

Go's `append` panics ("growslice: len out of range") once the new capacity times the element size
passes `maxAlloc` (`2^48` on linux/amd64); Perennial's `go.append` assumes only that the new length
does not overflow an `int` (`sumAssumeNoOverflowSigned`). A slice built by appends is therefore
bounded only by `2^63` in the model, and `sort.Strings.spec` needs at most `2^62` elements (Go's
`heapSort` overflows past that). Local workaround: the trusted `File.Readdirnames.impl` of the
`LinuxFs` part assumes fewer than `2^44` names before each append (`notes/wal-fsext-plan.md`, W7-W12
log, third session; pending the user's review). General fix: `append` (and `make`) assume
`newLen * elemSize ≤ maxAlloc`, as they assume the overflow, and `wp_slice_append` returns the bound.

### An indexed handshake idiom (2026-11-13, branch `wal-cut2`)

- **The gap.** `Chan/Idioms/Handshake` hands the sender one proposition `Q` for every exchange, so a
  protocol whose returned resource depends on the round (the WAL's file pipeline: file `n` for the
  claim on the name of file `n + 1`) cannot be stated over it.
- **Local workaround.** `LinuxFs/Proof/.../storage/wal/HandshakeN.lean`: `isHsn γ ch P Q`, `P` and `Q`
  indexed by the exchange, each side's count a ghost-variable half (`hsnSnd`, `hsnRcv`).
- **Proposed change.** Move it to `Chan/Idioms/` (the plain handshake is the case of constant
  `P`, `Q` with the counts dropped).

### `notCrashed` before a step: `wp_notCrashed_acc`, `wp_atomic_nc` (2026-11-13, branch `wal-ncau`)

- **The gap.** The generation's `notCrashed` is in the bounded language's state interpretation
  (`gooseBstateInterp`, `Lifting.lean:752`), and no lifting lemma lets the update before a step use
  it (as `wp_ext_acc` does for an extension's state). An invariant whose crash branch is
  `crashed ∗ tok` (the WAL's `walInv`) can then be opened only inside a physical step's own proof,
  not by a client's atomic update opened (`wp_atomic`) around an `os` call's step.
- **Who needs it.** Every WAL unit over `fsExt` that opens `walInv` in a client update nested in an
  `os` spec's atomic update (`notes/wal-fsext-plan.md`, W1 log, fourth and fifth sessions); also the
  older entry "No WP step lemma refutes the generation's `crashed`" below (its `wp_crashed_elim`
  follows from `wp_notCrashed_acc` and `notCrashed_crashed`).
- **Local workaround (proved, no axiom).** `GooseLang/Ext/Fs/NotCrashedAcc.lean`: for a non-value `e`,
  `wp_notCrashed_acc : (notCrashed -∗ |={E}=> notCrashed ∗ WP e @ s; E {{Φ}}) ⊢ WP e @ s; E {{Φ}}`,
  and `wp_atomic_nc [Atomic ↑s e] : (notCrashed -∗ |={E1,E2}=> notCrashed ∗ WP e @ s; E2 {{v, |={E2,E1}=>
  Φ v}}) ⊢ WP e @ s; E1 {{Φ}}` (iris's `wp_atomic`'s proof, with the token taken out of the first
  step's state interpretation and put back). Over them, `osAUnc`/`wp_aunc_step`
  (`LinuxFs/Proof/os/SharedAu.lean`).
- **Proposed.** Both lemmas in Perennial's `GooseLang/Lifting.lean`, beside `wp_ext_acc` (they use
  only `goose_bstateInterp_eq` and iris's `wp_unfold`); generic, nothing about `fsExt`.
- **Status.** Done: Perennial `7ad4f91b1` (`GooseLang/NotCrashed.lean`, Upamanyu Sharma) has both, with
  `wp_atomic_nc`'s update written `|NC={E1,E2}=> ...` (`ncfupd`, a reducible abbreviation of the same
  wand); the local copies were deleted at the pin bump of 2026-11-21 (branch
  `pinbump/perennial-ncfupd-2026-11-21`).
- **Addition (2026-11-21, raft's crash law, `notes/raft-crash-law-design.md` (i)).** The crash-token
  update `ncfupd E P := notCrashed -∗ |={E}=> notCrashed ∗ P` (Rocq Perennial's `ncfupd`) with
  `wp_ncfupd` (before a step: `wp_notCrashed_acc`) and **`wp_ncfupd_post`**: for a non-value `e`,
  `WP e @ s; E {{ v, ncfupd E (Φ v) }} ⊢ WP e @ s; E {{ Φ }}` (the postcondition's update run after
  `e`'s last step, by the state interpretation it holds; Löb over `wp_unfold`, as iris's
  `wp_strong_mono`). Proved locally first (`GooseLang/NotCrashed.lean`); Perennial `7ad4f91b1` has it, and the local module went at the merge of `lean` (2026-11-21). Raft's ghost steps take the token,
  and `raft.Step`'s arms, whose ghost step runs at the return, get it by `wp_ncfupd_post`. Proposed for
  `GooseLang/Lifting.lean` with the two above.

### No translation of `hash/crc32`, `bufio`, `path/filepath`; no models of `io.ReadFull`/`io.Copy`, `fmt.Sscanf`, `strings.HasSuffix` (2026-11-13, branch `wal-fsext-translate`)

etcd's real WAL over `fsExt` (the part `LinuxFs/`) calls `crc32.MakeTable(crc32.Castagnoli)` and
`crc32.Update` (`pkg/v3/crc`), `bufio.NewReader` and `*bufio.Reader`'s methods (`fileutil.FileBufReader`,
the decoder), `filepath.Join/Base/Dir/Clean/Ext/Abs/Walk`, `io.ReadFull` (decoder.go:117), `io.Copy`
(repair.go:81), `fmt.Sscanf` (util.go:112, `parseWALName`) and `strings.HasSuffix`. Perennial
translates none of the first three (the default root `Perennial` names modules that do not exist),
and has the others names only. Workaround here: names-only translations in the part
(`LinuxFs/Code/{hash/crc32,bufio,path/filepath}.toml`, project etcd's part). Proposed: Perennial
translations with bodies (crc32's generic table path, bufio's `Reader`, filepath over `path`'s
lexical functions and `os` for `Abs`/`Walk`) and specs; `io.ReadFull`/`io.Copy` with bodies over the
`Reader` interface. Not yet proposed; the trust decision is open (no model was written).

**`hash/crc32` (2026-11-13, branch `wal-leaf-enc`): a trusted model, pending the user's review.**
`LinuxFs/TrustedCode/hash/crc32.lean` models `MakeTable` and `Update` (`trusted` in
`LinuxFs/Code/hash/crc32.toml`) as Go's portable code: `MakeTable(Castagnoli)` allocates the table of
`simplePopulateTable(Castagnoli)` (a Lean constant computed bitwise, `castagnoliTableArr`), any other
polynomial panics; `Update` is `simpleUpdate` reading the table it is given. The pure vocabulary is
`LinuxFs/Spec/hash/crc32/Model.lean` (`crc32c`, with the check vector proved by kernel evaluation,
table-driven and bitwise). Evidence: `examples/stdlib/crc32/crc32_test.go` (go1.27.3 linux/amd64:
the whole table, the check vector, 20,000 random inputs and splits against Go's SSE4.2 path).
Deviations, documented in the model: other polynomials panic; `MakeTable(Castagnoli)` allocates a
fresh table where Go returns one shared pointer. **Proposed upstream**: the same model in Perennial's
`TrustedCode/hash/crc32.lean` (with `crc32.toml`'s `trusted`), generalized to every polynomial by a
GooseLang `simplePopulateTable` (or by translating `crc32_generic.go` with bodies and trusting only
`Update`'s dispatch to it), with `IEEE` alongside; then this part's names-only `hash/crc32` and the
local model go.
(2026-11-21, prove-etcdint3: the second form, locally. `Code/hash/crc32.toml` translates `New`,
`digest.Write`/`Sum32`, `Update`, `simpleMakeTable`/`simplePopulateTable` and the package's
initializers (`IEEETable`, the two `sync.OnceFunc`s) with bodies, and trusts `MakeTable` and the
dispatching `update` (in place of `Update`, which calls it): mvcc's hasher is proved over them, and
`hash.crc32.opaqueInitsOk` is gone. Still a local model, pending the user's review.)

### `io.ReadFull`/`ReadAtLeast` and `binary.Read`'s fast path without bodies (2026-11-13, WAL leaf specs, branch `wal-leaf-std2`)

- **Missing.** Perennial's `io.toml` translates `io` names-only for `ReadFull`/`ReadAtLeast`, and
  `encoding/binary.toml` only the byte orders (`Read` goes through `reflect`), so neither call can be
  stepped. The WAL's decoder calls both (decoder.go:117 `io.ReadFull(fileBufReader, data)`,
  decoder.go:227-231 `binary.Read(r, binary.LittleEndian, &n)` of an `*int64`).
- **Workaround here.** Two trust-boundary axioms, pending the user's review:
  `io.ReadFull.wp_proof` (`Spec/io/ReadFull.lean`, over a stream reader `io.readerStream`,
  `Proof/io/ReaderStream.lean`) and `binary.ReadInt64LE.wp_proof` (`Spec/encoding/binary/
  ReadInt64LE.lean`, over the triple of its `io.ReadFull` call). **Why not a part-local translation
  (as `bufio`'s):** a part may replace a package only if no module it imports reaches Perennial's
  copy (the part's `os`/`io/fs` replace Perennial's because the part also has its own importers of
  them). `io` is imported by Perennial's `fmt`, `strings`, `bytes`, `bufio`'s part copy, ..., which
  the WAL's translation imports: a `LinuxFs/Code/io.lean` declaring `Perennial.io.ReadFull` would
  clash with Perennial's `Perennial.Code.io` in every such module, and a function's `FuncUnfold` can
  come only from its package's own `Assumptions`. So the bodies have to come from Perennial.
- **Proposed.** (1) `io.toml`: translate `ReadAtLeast` and `ReadFull` with bodies (`ErrShortBuffer`,
  `EOF`, `ErrUnexpectedEOF` already are), and prove in `Perennial/Proof/io/` the spec of
  `Spec/io/ReadFull.lean` (the stream-reader vocabulary `io.readerStream`/`io.readFullOk` moves there
  with it): a loop over `r.Read(buf[n:])` with the invariant "`ys` delivered, `buf` is `ys ++ rest`,
  `S (r0 ++ ys)`", the exit's error comparison `err == EOF` an interface comparison of
  `*errorString`s (no panic). (2) `encoding/binary.toml`: translate `Read`, `intDataSize` and
  `decodeFast` with bodies and `reflect` names-only (the reflect fallback is unreachable for the
  fast-path types, as `Read`'s spec premise `intDataSize data ≠ 0` would say), and prove
  `ReadInt64LE`'s spec (and `ReadUint64`'s) over them; or a trusted model of `Read` restricted to the
  fast path, if goose cannot translate the type switches. Then the two axioms here become
  `theorem`s with the same statements (the specs are already over Perennial's names). Not yet
  proposed.
- **Status.** (2026-11-14, `wal-leaf6`) The WAL's `Link.lean` (`LinuxFs/`) rests on both axioms
  through the part's generated copies of `Proof/io/ReadFull.lean` and `Proof/encoding/binary/
  ReadInt64LE.lean` (`etc/gen-part-copies.py`: the same statements, not new axioms).
  (2026-11-21, group `stdlib2`, Perennial `d5bf68438`) (1) done in Perennial: `io.ReadAtLeast`,
  `io.ReadFull` and `io.ReadAll` translated and proved over a reader contract `io.readerOk ri Pre S E`
  (`Perennial/Proof/io/Reader.lean`: non-negative counts, a per-call condition `Pre`, and the
  reader's errors well-typed, `io.ptrTyped`, which stepping `err == EOF` needs); `bytes.NewBuffer`
  and `(*Buffer).Read` too (`bytes.ownBuffer`). This repository's `io.ReadFull.wp_proof` is not yet a
  wrapper: `io.readerStream` does not promise `ptrTyped` of the reader's errors, and the WAL's
  (`decRdE`'s `IoE`) come from the file-system layer without it; `http.ReadAll_ok` needs in addition a
  bound on the body (`2^60`, ReadAll's `int` sizes in the model), `http.ReadFull_stream_ok` the
  invariant `bodyStream rd Pre Φ r ⊢ ⌜Pre r⌝`. `http.NewBuffer_ok` and `http.readerHas_nil` are
  theorems (`readerHas` defined over `bytes.ownBuffer`).

### Operations on untyped rune constants have no step (2026-11-13, WAL leaf specs, branch `wal-leaf-std2`) -- DONE (Perennial `04b42a139`, pin moved 2026-11-21, branch `pin-04b`)

- **Done.** Perennial `04b42a139` (fix-semantics Cases 39/40): goose folds constant expressions of untyped
  runes (`Separator == '/'` is now a constant), `UntypedIntSemantics.convert_untyped_int_to_string` steps
  `string(c)` of an untyped integer to `go.runeString c` (its UTF-8 encoding, U+FFFD if not a code point),
  and `string(b)` of a byte is `go.runeString b` too (no longer the one byte `b`). The local class
  `UntypedRuneSemantics` (`Proof/internal/filepathlite/UntypedRune.lean`) is deleted; `filepathlite.Base`,
  `FromSlash`, `filepath.join` and the WAL's, WalTester's and the server's `NewStorage` results no longer take
  it (`go.runeString 47 = [W8 47]` by `decide`). `rnNewStorageOk` stays a premise of the closed theorems: what
  is left for passing the law to `newRaftNode` is `os`'s `fileStat`/`file` field assumptions
  (`notes/wal-item3-handoff.md`). `bufio.opaqueInitsOk` (`errorRune`) stays: its initializer is untranslated
  (names-only), so the new step does not reach it; translating `bufio`'s initializers would.
- The entry as it was:

- **Missing.** Goose emits `Separator == '/'` (`GoOp GoEquals go.untypedRune`) and `string(Separator)`
  (`Convert go.untypedRune go.string`) of `internal/filepathlite`'s untyped constant as run-time
  operations, and Perennial's semantics has no rule for either (`UntypedIntSemantics` converts untyped
  integers to the integer types only). Go evaluates both at compile time.
- **Workaround here.** A hypothesis class `UntypedRuneSemantics`
  (`LinuxFs/Proof/internal/filepathlite/UntypedRune.lean`, like `UntypedIntToFloat64Semantics`):
  equality of untyped integers, and `string(c)` an uninterpreted string that is the one byte `c` for
  ASCII `c`; `filepathlite.FromSlash`/`Base` (and what calls them) take it as an instance. To be
  added to `etc/gen-link.py`'s `SEM_PREMISES` when the package is linked. **Pending the user's
  review** (a semantic assumption).
- **Proposed.** Goose folds constant expressions of untyped constants (the language's "Constant
  expressions"), or Perennial's `UntypedIntSemantics` gains the two steps. Not yet proposed.
- **Also hit** (2026-11-20, `prove-smallinits`): `bufio`'s `errorRune = []byte(string(utf8.RuneError))`
  (`Convert go.untypedRune go.string #65533`, a non-ASCII rune), so `bufio.opaqueInitsOk` stays.
- **Also blocks** (2026-11-21, wal-item3): removing the premise `rnNewStorageOk` from every closed theorem over
  the server. `rnNewStorageOk_law_holds` (`etcdserver/RnNewStorageLinked.lean`) proves it from the WAL's linked
  results, which take `[UntypedRuneSemantics]` (storage `Save` → WAL `Save` → `cut` → `filepath.join`); passing
  the law to `bootstrappedRaft.newRaftNode` would put the class in every closed statement. Decided by
  etcd-grove-03 (option (c)): the premise stays until this general fix (the two steps in Perennial's
  `UntypedIntSemantics`, `string(c)` of an untyped rune and `==` of untyped runes, or Goose folding constant
  expressions) lands and the pin moves; then `newRaftNode`'s proof takes `rnNewStorageOk.law`
  (`=rnNewStorageOk_law_holds`) and the class is discharged. No Perennial branch started yet.

### `Sprintf`'s `%0Nx`, `Sscanf`'s `%0Nx` of a `uint64`, `Time.Format` (2026-11-13, WAL leaf specs, branch `wal-leaf-std2`)

- **Missing.** Perennial's model of `Sprintf` (`Perennial/TrustedCode/fmt.lean`) formats `%d`, `%v`,
  `%0Nd` and `%x` exactly, but from a `%0Nx` on its output is arbitrary (`intVerb` accepts a width
  only before `d`); `Sscanf` has no model (names-only); `time.Time.Format` has no body. The WAL's
  `walName` is `Sprintf("%016x-%016x.wal", seq, index)` (util.go:117), `parseWALName` scans it back
  with `Sscanf(str, "%016x-%016x.wal", &seq, &index)` (util.go:112), and `cleanupWAL` names the
  broken directory with `time.Now().Format("20060102.150405.999999")` (wal.go:299).
- **Workaround here.** Trust-boundary axioms, pending the user's review: `fmt.SprintfWalName`,
  `fmt.SscanfWalName` (`Spec/fmt/`, the pure model `Proof/fmt/WalName.lean`: `walNameStr`,
  `scanWalName`, with the round trip proved) and `time.Time.Format` (some string). Go evidence:
  `examples/stdlib/fmtwalname/` (the Lean models transcribed and compared with `fmt` on edge values,
  100,000 random pairs and 200,000 random strings) and `examples/stdlib/timeformat/` (no panic on
  200,000 random layouts and times, any location).
- **Proposed.** (1) The `Sprintf` model's `intVerb` returns the verb too and accepts `%0Nx` as it
  accepts `%0Nd`; `formatHex` takes the width and pads with zeros after the sign, as `%0Nd` does
  (Go's `fmtInteger` with the `zero` flag: `Sprintf("%05x", -255)` is `"-00ff"`); the spec relation
  `fmt.SprintfOut` gains the case. Then `SprintfWalName` is a corollary of `wp_Sprintf` (the
  argument list is two `uint64`s, `fmt.ArgsWf`). (2) A model of `Sscanf` for a format of literal
  bytes and `%x`/`%0Nx`/`%d` of unsigned integers, transcribing `fmt/scan.go`'s `doScanf` on those
  verbs (`SkipSpace` over-approximated as here: an input byte that may begin a space makes the rest
  arbitrary), with `scanWalName` as its instance. (3) A trusted model of `Time.Format` returning an
  arbitrary string (Perennial's `arbitraryString`), so its spec is proved. Not yet proposed.
- **Status.** (2026-11-14, `wal-leaf6`) Still missing at the pin (`intVerb` accepts a width only
  before `d`; `Sscanf` names-only). The WAL's `Link.lean` rests on `fmt.SprintfWalName.wp_proof` and
  `fmt.SscanfWalName.wp_proof` through the part's generated copies (`etc/gen-part-copies.py`: the
  same statements, not new axioms).
  (2026-11-24, `prove-ps2-fmtstage1`) (1) done by real `fmt` stage 1 (perennial#671, `50596346c`):
  `fmt.SprintfWalName` is a theorem from `fmt.wp_Sprintf_walName`. (2), (3) still open.

### `errors.Is` with a struct-valued target: `net.ErrClosed` (2026-11-14, branch `net-tcp`)

`errors.Is.spec` (`Perennial/Spec/errors/Is.lean`) admits only a `nil` or pointer target
(`IsPointerError`), because Go's `==` on a target of another comparable type compares it with the
tree's errors of its type and can panic on uncomparable fields. `net.ErrClosed` is
`poll.ErrNetClosing`, the value `errNetClosing{}` of an empty struct, so `errors.Is(err,
net.ErrClosed)`, the check every Go client of `net` makes, has no spec: a client proof is stuck there
(sound: less defined). The TCP semantics v3 gives the closed kind's `Err` as that value
(`NetTcp/Proof/net/Base.lean`, `closedErr`), and `NetTcp/Proof/net/ErrorsIs.lean` proves only the
`os.ErrDeadlineExceeded` (pointer) target. The general fix: a spec for a target whose dynamic type
is comparable and whose tree's errors of that type are comparable too (a struct with comparable
fields, here none), a premise like `TreeTyped`. Not done here (no Perennial change for one proof).

Two related gaps of this repository's own translations, not Perennial's: the main tree's `os`
(`Code/os.toml`, names only) has no body for `(*SyscallError).Unwrap` (nor `Error`, `Timeout`), so
`errors.Is` on a `sys` error is stuck at its `Err`; and `internal/poll`'s package fact
(`Proof/internal/poll/PkgInit.lean`) says only that `ErrDeadlineExceeded` holds some error, not
`&DeadlineExceededError{}`, so `errors_Is_deadline` takes that as a premise. (Now Perennial's
`Proof/internal/poll/Base.lean`, `isInit`'s `∃ e`; its initializer proof could keep the
`*DeadlineExceededError`.) dsv-fix6 (2026-11-25) meets it again: `models_lab.errFmt`
(`Net/Proof/models_lab/ErrFmt.lean`) needs a timeout's `*OpError` `Err` to have no `Format`/`GoString`
and to be printed as an address, which its type would give; without it, `errFmt`'s `*OpError` case
admits for `Err` the variable's own points-to (`globalAddr poll.ErrDeadlineExceeded ↦□ Err`) beside
`errLeaf`. With the stronger package fact that disjunct goes.

### `copy`'s count is only `sint.nat n = min …` (2026-11-14, branch `net-tcp`)

- **The gap.** `wp_slice_copy` (`Perennial/Golang/Theory/Slice.lean`) returns `n` with
  `sint.nat n = min vs.length vs'.length`, which leaves `n`'s sign free when the minimum is 0 (a
  negative `w64` has `sint.nat` 0). Go's `copy` returns the minimum itself.
- **Effect here.** `net.Conn.Read`'s spec (`NetTcp/Spec/net/Conn__Read.lean`, `ReadOut`), whose model
  returns `copy`'s count, can promise only the same, so a caller that reads 0 bytes cannot conclude
  `k = 0` (`wire.ReadFull` gets around it with `ReadOutcome`'s "a read of m > 0 bytes returns some").
- **Proposed (general; record only).** `wp_slice_copy`'s post with `n = W64 (min …)` (or
  `0 ≤ sint.Z n` beside the existing fact).
- **Status.** Recorded only.

### Goose: the pointer method of an axiomatized value method (2026-11-15, k8s 7f-5a-P; decided by etcd-grove-81: proposal (A))

What is missing: for a named type `T` with a value method `M`, Go's method set of `*T` contains `M`,
and `(*T).M` called on `p` is `T.M` called on `*p` (the spec, "Method sets" and "Method values": an
auto-dereference). goose's `ptr_method_set` already lists `M` for `*T`, but the unfolding
`ptr_M_unfold : MethodUnfold (PointerType T) M (λ "$r", MethodResolve T M (![T] "$r"))` is emitted
only when `M` is not axiomatized (`goose/lean_types.go:322`, `if GetAction(T.M) == Axiomatize
{ continue }`). For a names-only value method the pointer call is then stuck in the model: no proof
reaches the value method's spec (an axiom at the trust boundary) from `MethodResolve (PointerType T)
M p`.

Who needs it: the etcd3 watcher's `parseEvent` calls `e.Type.String()` on the field's address
(`etcd3.lean`, `MethodResolve (PointerType mvccpb.Event_EventType.ty) "String"`); the value method
is T5-f's axiom `mvccpb.Event_EventType.String.wp_proof`. Workaround here: `parseEvent.wp_proof` takes
`mvccpb.Event_EventType.StringPtr.spec` (the pointer call returns a string) as a callee hypothesis,
unproved until the pin moves; it is needed only at the store watch's link (7f-5a-P step 7). No axiom
added.

The general change (goose only): drop the `Axiomatize` skip for the value-receiver case of the `*T`
loop, i.e. emit `ptr_M_unfold` for every value method of `T` whatever its action, keeping the skip
for pointer-receiver methods (their unfolding names `T.M.impl`, which an axiomatized method lacks;
an embedded-field method keeps its current treatment). Sound: the emitted body is the language's
rule, it names no implementation, only `MethodResolve T M` of the loaded value, which the semantics
resolves to whatever `methods T M` is (an axiomatized method stays uninterpreted). Expected diff: one
condition in `lean_types.go`; regenerated translations gain one `ptr_M_unfold` field (and its
`attribute [instance]` line) per axiomatized value method of a translated type (the `TypeAssumptions`
classes of names-only and types-only packages: `mvccpb.Event_EventType`'s `String`, `Descriptor`,
`Enum`, ...); no proof changes, since a new instance only unsticks calls. Not yet proposed upstream
(through etcd-grove-81; no Perennial edit here).

Also met (2026-11-19, k8s-authz, branch `k8s-authz-b2`): `authorizer.validateConditions` returns
`errs.ToAggregate()` on its local `errs` (a `field.ErrorList`, addressable, so Go calls it through
`*ErrorList`); `field` is names-only, so `ptr_ToAggregate_unfold` is missing and the call is stuck.
Workaround here, this time a local trust-boundary axiom (the call is on the closed theorem's path):
`field.ErrorList.ToAggregate_ptr.wp_proof` (`Proof/k8s_io/apimachinery/pkg/util/validation/field/
ErrorList__ToAggregate_ptr.lean`, spec beside it under `Spec/`), stated over the value method's spec
as a hypothesis: "load `*l` (any fraction, kept), then `ErrorList.ToAggregate.spec`", which is exactly
the omitted `ptr_M_unfold`. It becomes a lemma (like `sets.Set.wp_ptr_Has_of`) when goose takes the
change above; then delete the axiom.

### `sort.Sort`'s spec as a function of its input (2026-11-09, specs-only batch 3b)

Perennial's `sort.Sort`/`sort.Slice` specs say only that the result is some sorted permutation of
the input. Go's sort (pdqsort) is deterministic: the output is a function of the input slice and
the comparator. etcd's sorted ranges (`txn.sortRangeResults`) need the reply to be a function of the
store, so that a writing transaction's answer is fixed at commit (`notes/specs-only/batch-3b.md`,
decision 1: `Txn.goSort`, and 2c's read registry, 3a's `applyStep_fun`). The general change: state
the sort's result as `goSort less xs` for a pure, opaque-but-functional `goSort` with the
sorted-permutation law, so any client can use determinism. Not shaped by one proof: determinism is
a fact of Go's implementation every caller may rely on. Not yet proposed upstream.

### Goose leaves a `select` case's variable unbound in the `default:` branch (2026-11-09, specs-only batch 2b)

In etcd's `serverWatchStream.recvLoop` (`server/etcdserver/api/v3rpc/watch.go`), a type switch's
`default:` branch reads the switched variable `uv`; the translation leaves `uv` unbound in that
branch, so the branch is stuck in the model (a model artifact: Go runs it). Found while writing the
specs-only branch's watch-server specs, which restrict the scope to well-formed client requests
partly because of it (`notes/specs-only/batch-2b.md`). To fix in Goose (bind the switched value in
every branch, `default` included); not yet reported upstream.

### `sort.Sort`'s size premise (2026-11-03, mvcc's API, branch `mvcc-api`)

- **Missing.** Perennial's proof of `sort.Sort` (`Perennial/Proof/sort/Sort.lean`, over `pdqsort`)
  requires at most `2 ^ 62` elements (its heapsort fallback's index arithmetic), a bound no Go
  program needs (a slice that long cannot exist in memory).
- **Needed by.** etcd's `sortRangeResults` (`txn/range.go:125`), through every spec that hands it a
  range's results.
- **Workaround here.** The size bound is stated once, locally, where a range's results are produced:
  `stateOk` in mvcc's `Range` contracts (`Spec/go_etcd_io/etcd/server/v3/storage/mvcc/ApiState.lean`),
  proved from the store's whole-history receipt; not a law of the store's state (the user,
  2026-11-03: "we're going to ultimately get rid of the explicit size limit assumptions ... by
  improving perennial itself, so I want those assumptions as local as possible").
- **Proposed change.** Prove `sort.Sort` without the bound (from the slice's length being an `int`,
  or the heap indices computed without overflow), then drop `stateOk`'s length conjunct.
- **Status.** Not started.

### Contexts derived from a parent that is not an `isContext` (2026-11-08, k8s 7f; to be decided in the 7f-4 Draft)

- **Missing.** Two facts about contexts that etcd's require-leader stream handlers need, both
  general, neither settled yet (`notes/k8s-7f-scope.md`, §3, revision 2):
  - **(P-RL1)** a `Value` law for `WithCancel` over a general parent: for `k ≠ cancelCtxKeyAny`,
    `(WP parent.Value(k) {Φ}) -∗ WP child.Value(k) {Φ}`. It needs a premise that the parent's
    dynamic type is not one Go's `context.value` reads the fields of directly (`*valueCtx`,
    `*timerCtx`, `withoutCancelCtx`), or a description of such a parent's fields. As first phrased
    ("the child's `Value` is the parent's", any `isContext` parent) it was false: for
    `&cancelCtxKey` the child returns itself, and grpc's stream context is a `*valueCtx` chain
    (the 7f Scope review). `wp_WithCancel_any` already keeps the `ContextDesc`. The require-leader
    handler may need only a fact about grpc's `metadata.incomingOf`, which is this repository's
    (a reviewed trust-boundary fact), so P-RL1 may be unnecessary.
  - **(P-RL2)** derivations (`WithValue`, `WithCancel`/`WithTimeout`) over a parent with a weak
    contract: its `Done` as `isContext`'s, its `Err` any error after `Done` (etcd's
    `cancellableContext` returns `ErrGRPCNoLeader`, which `isCtxErr` excludes). Go's child takes
    `parent.Err()` on the parent's cancellation, so the child has the weak contract too. Natural
    form: `isContext` generalized over the predicate its errors satisfy.
- **Needed by.** The require-leader branch of etcd's stream interceptor, which Kubernetes' etcd3
  store reaches on every watch (`clientv3.WithRequireLeader`), and the Watch and LeaseKeepAlive
  handlers' derived contexts (`Tracer.Start`, `LeaseRenew`'s `WithTimeout`): stage 7f-4.
- **Workaround here.** Today the premise `v3rpc.runsNoRequireLeader` excludes the branch; the user
  decided (2026-11-08) to delete it, so 7f-4 needs these facts, as local lemmas until a Perennial
  change lands.
- **Status.** P-RL1 landed (2026-11-08) as `ctxValue`/`ctxValueFrom` (Perennial `ddc0f0acc`; see
  "Landed", "`Context.Value` at keys other than `&cancelCtxKey`"): `ctxValueFrom parent child`
  in `WithCancel`'s and the deadline constructors' posts, for any parent with a `ctxValue`; a
  `*valueCtx` parent (grpc metadata) through `ctxValue_valueCtx` from its fields, which this
  repository's `WithValue` spec would have to state. P-RL2 not started; the 7f-4 Draft states it.
  For 7f-4 (`notes/k8s-7f4-rebaseline.md`, R-1): grpc's run context gives its library facts only in
  the WP form (`grpcRunCtx`), which does not cross `WithCancel`; the re-baseline proposes the chain
  form in grpc's model.

### The context model over an error predicate (2026-11-13, k8s 7f-4 Addendum T-h; option (a) of P-RL2)

- **Missing.** Perennial's `*cancelCtx` model (`Perennial/Proof/context/Base.lean`: `cancelCtxInv`'s
  `Herr`, `childCancelSpec`, `isContextDef`'s `#HErr`/`#HErrDone`; `cancelCtx.cancel.spec`,
  `timerCtx.cancel.spec`; about 45 uses of `isCtxErr` in 12 files) fixes a context's error to
  `isTypedErr ∧ isCtxErr` (`Canceled` or `DeadlineExceeded`). Go's derived contexts store whatever
  their parent's `Err()` returns (`propagateCancel`'s already-done arm, `context.go:487`), so a child
  of a context whose `Err` returns another error (etcd's require-leader wrapper: `ErrGRPCNoLeader`)
  is outside the model. The general form: `isContext` and the cancelCtx invariants parametrized by
  the predicate `E` the errors satisfy (`isCtxErr` by default), `WithCancel`/`WithDeadline`/
  `WithTimeout` over a parent at `E` giving a child at `E ∨ isCtxErr`, and a `Value` clause that
  speaks of the found `*cancelCtx` at `E`.
- **Needed by.** `LeaseRenew`'s `WithTimeout` over the keep-alive stream's context (k8s 7f-4).
- **Here.** `v3rpc.wp_WithTimeout_srv` and `v3rpc.wp_WithTimeout_background` (`WithTimeoutWeak.lean`) and
  `v3rpc.ctxCauseOk_cc` (`CancellableLaws.lean`) are theorems over it; until 2026-12-28 they were the axioms
  `v3rpc.wp_WithTimeout_weak` and `v3rpc.ctxCauseOk_cancellable`, and `v3rpc.ctxCauseOk` an opaque.
- **Status.** Written (2026-12-28), not landed: Perennial branch `ctx-errs/2026-12-28` (`4d42e7ae5`), with the
  errors and the causes a parameter (`CtxErrs`, `isParentX`, `isContextX`).

### Fatal runtime errors are not in the model: `netpollinit` on file-descriptor exhaustion (2026-11-07, the review of `os-init-lean`)

- **Missing.** Go has failures that are neither a panic nor an error result: `fatal error: ...`
  ends the process (not recoverable). The first file `os` opens (`os.OpenFile` → `newFile` →
  `poll.FD.Init`) starts the runtime's netpoller; if its `epoll_create1` or `eventfd` fails, e.g.
  for lack of file descriptors (`ulimit -n` 5 or 6 with soft = hard, so `syscall`'s rlimit raise
  does not help), Go dies with `fatal error: runtime: netpollinit failed`. This repository's
  osFsExt `Open` (`GooseLang/Ext/OsFs/Impl.lean`) returns a file or an errno, so a program that
  opens a file has a proof though Go may die at that call (the adversary's program:
  `$CLAUDE_JOB_DIR/tmp/rv7/adv/t2/main.go` of session 0d784765). On `lean` before `os-init-lean`
  too.
- **Workaround here.** None yet; recorded in the extension's "Soundness discipline" docstring.
- **Proposed change.** A run-ending outcome a model can take (the model's `Open` may end the run
  where Go's runtime aborts), and Perennial's docs (`docs/KNOWN_LIMITATIONS.md`) listing the class of
  fatal runtime errors (`netpollinit`, out of memory, concurrent map writes detected, ...) and how
  each is modelled. For osFsExt alone: `Open`'s first call may exit the program.
- **Status.** Open.

### Struct field locations of different struct types at one base address (2026-11-04, bbolt, batch 14)

- **Limitation.** `structFieldRef` is an abstract function of `go.Semantics`
  (`GoSemanticsFunctions`); only `structFieldRef_plain` ties a field of a *plain* struct to
  `base + offset`. For a non-plain struct (any with pointer, slice, map or interface fields) nothing
  relates `l.[T, f]` to `l` or to `l.[T', g]` of another struct type `T'`. So holding `l ↦ v` for a
  fresh `&node{…}` does not show that `l` is not the location of an object of another struct type
  whose fields one owns separately (`l.[Bucket, "InBucket"] ↦ …`).
- **Needed by.** bbolt's writer heap (`Inv/WtxHeap`): one map of objects keyed by location, nodes
  (owned as whole struct points-tos) and buckets (owned field by field, the root bucket being
  `tx.root`, a field of `Tx`); a fresh node's location could not be shown to be no bucket's.
- **Here.** Planned (batch 14 of `notes/bbolt-proof-plan.md`, not yet applied): the heap's objects per kind, nodes
  and buckets in separate maps, liveness per kind, so a fresh node needs only "no node object at
  `l`", which the points-to conflict gives.
- **Proposal.** A law of `go.Semantics` that field locations are tied to their base for every
  struct type (each field of `T` at `l` is `l + off_T(f)` for some layout offset, offsets of
  distinct fields distinct, and the first field at `l` itself), or at least that
  `structFieldRef T f l ≠ structFieldRef T' g l'` unless `l = l'` and the offsets agree; then a
  whole points-to at `l` excludes every field points-to at `l` of another type with a field at
  offset 0. Needs a semantics review (trusted base): it constrains every model of `go.Semantics`.
- **Status.** Not started (proposal only).

### `|==>` binds tighter than `∗` in iris-lean's notation (2026-11-04, bbolt, U5)

- **Limitation.** In Lean's Iris notation `|==> A ∗ B` parses as `(|==> A) ∗ B`, unlike Rocq Iris
  (where the update extends to the right); `|={E}=>` is not affected. A statement written the
  Rocq way silently means something weaker.
- **Needed by.** Every Iris statement here; U5 found one (`Inv/State`'s `st_update`, fixed by
  parentheses). A grep of bbolt's `Inv/`, `Model/` and `Spec/` finds no other.
- **Here.** Parenthesize `|==> (A ∗ B)`.
- **Proposal.** iris-lean: give `|==>` the precedence of Rocq's (or of `|={E}=>`), or a linter
  warning on `|==> A ∗ B`; a note in Perennial's `IRIS_PROOF_MODE.md` meanwhile.
- **Status.** Not started.

### `sort.Search`'s spec does not name the evaluated indices (2026-11-04, bbolt's read path, U6)

- **Limitation.** Perennial's `sort.Search` spec gives the result's position (the first index
  where the predicate holds) but not that a result `< n` was one of the indices the closure was
  evaluated at, so a closure with a side effect on the evaluated indices (bbolt's `searchPage`
  sets a captured `exact` flag when the key at the evaluated index equals the sought one) cannot be
  reasoned about.
- **Needed by.** bbolt's `Cursor.searchPage`/`search_r` (U6).
- **Here.** U6 proved a stronger spec from Perennial's translated `sort.Search`
  (`Proof/go_etcd_io/bbolt/Read/SearchEv.lean`: an invariant indexed by the evaluated indices).
- **Proposal.** Perennial's `sort.Search` spec with the closure's invariant indexed by the
  evaluated indices (the result `< n` among them), as U6's.
- **Status.** Not started.

### `delete` on a named map type has no semantics (2026-11-04, bbolt's freelist, U2)

- **Limitation.** `MapSemantics.delete_map` unfolds `go.delete` only at a literal map type
  (`[go.MapType key_type elem_type]`), while `len_map` takes any type whose underlying type is a
  map (`[t ↓u go.MapType ..]`). Goose emits `delete [pidSet.ty]` for `delete(f.freemaps[size],
  start)` (`pidSet` is `map[common.Pgid]struct{}`), which therefore has no WP.
- **Needed by.** bbolt's hashmap freelist (`hashMap.delSpan`; `shared.Allocate`, `mergeSpans`).
- **Here.** `PidSetDeleteUnfold` (`Proof/go_etcd_io/bbolt/internal/freelist/Lemmas/HashDelete.lean`):
  the literal map type's rule at `pidSet`, taken as a hypothesis by the proofs that need it (an
  assumption on the semantics, to be discharged by the Perennial change).
- **Proposal.** Generalize `delete_map` as `len_map` was: any type whose underlying type is a map.
- **Status.** (2026-11-04) Branch `delete-map-named` of Perennial (`6e6b05af3`, off `lean`
  `4c8617a9e`, pushed): `delete_map {t ..} [t ↓u go.MapType ..]`, `wp_mapDelete_underlying` (the
  literal-type `wp_mapDelete` unchanged, derived), test `MapWrapper_delete` in unittest's
  `NamedMapAssignment.lean`; the touched modules build. Not landed: it changes the trusted
  semantics (`Perennial/Golang/Defn`), which Perennial's workflow (`AGENTS.md` item 4,
  `fix-semantics` skill) lands only with the user's sign-off and the trusted-base review. Once it
  lands: bump the pin and drop `PidSetDeleteUnfold`.

### `strings.ToLower` has no spec (2026-11-04, bbolt's `internal/common`) -- DONE (pin `6f0616c0b`, 2026-12-28)

- **Done.** Perennial #790 translates `strings.ToLower` (`strings.mapRunes unicode.toLower s`); the axiom here is a theorem
  (`Proof/strings/ToLower.lean`, `LowerRunes.lean`).

- **Limitation.** `strings.ToLower` is names-only in Perennial, with no spec.
- **Needed by.** bbolt's `common.Verify` (`getEnvVerify` is `strings.ToLower(os.Getenv(...))`,
  `IsVerificationEnabled` compares with `strings.ToLower(verification)`).
- **Here.** (2026-11-05, bbolt final wave D, the user approved the new trust) a local
  trust-boundary axiom, `Spec/strings/ToLower.lean` / `Proof/strings/ToLower.lean`:
  `{{ True }} strings.ToLower s {{ (r : GoString), RET #r; True }}` (any `hlc`, like
  `os.Getenv`'s): it returns, without panicking, some string. `Verify` is proved over it and
  `os.Getenv`'s (`Proof/go_etcd_io/bbolt/internal/common/Lemmas/VerifyNP.lean`).
- **Proposal.** Perennial provides a translated or specified `strings.ToLower` (pure Go; its ASCII
  fast path and its `strings.Map(unicode.ToLower, s)` path), at least "returns some string"; then
  drop the local axiom.
- **Status.** Landed, see above.

### `sort.SliceIsSorted` and `reflect.DeepEqual` have no spec (2026-11-05, bbolt's `internal/freelist`)

- **Limitation.** Both are names-only in Perennial (they work through reflection: `SliceIsSorted`
  takes the slice's length with `reflectlite.ValueOf(x).Len()`, `DeepEqual` walks its arguments'
  dynamic types).
- **Needed by.** bbolt's hashmap freelist: `hashMap.Init` panics unless its page ids are
  `sort.SliceIsSorted`; `hashMap.mergeSpans`' `Verify` check panics unless `reflect.DeepEqual`
  finds its free maps equal (two `map[Pgid]struct{}`).
- **Here.** (2026-11-05, the user approved the new trust; until then hypotheses of bbolt's
  `links_pending`) local trust-boundary axioms: `Spec/sort/SliceIsSorted.lean` /
  `Proof/sort/SliceIsSorted.lean` (on a slice, with a `less` that answers `lt` on indices of the
  slice and keeps a resource: returns whether no `less(i, i-1)`, calling `less` only on such
  indices), and `Spec/reflect/DeepEqual.lean` / `Proof/reflect/DeepEqual.lean`
  (`spec_pgidSet`: on two `map[Pgid]struct{}` held by map points-tos, which are non-nil, returns
  whether they have the same keys; stated at that one type, as the map points-to is not indexed by
  the Go type). Each file header says why it is true of Go.
- **Proposal.** Perennial proves `sort.SliceIsSorted` over a model of `reflectlite.Value.Len` on
  slices (its loop is plain Go), and gives `reflect.DeepEqual` a spec for maps of comparable
  scalar keys and `struct{}` values; then drop the local axioms.
- **Status.** Not started in Perennial; local axioms in place.

### `wp_load`/`wp_store` through a whole-struct points-to (2026-11-04, bbolt's `internal/common`, U1)

- **Limitation.** With `l ↦ v` for a whole struct `v`, `wp_load`/`wp_store` of one field
  (`l.[S, "f"]`) do not find the field's points-to: the struct points-to must be split by hand
  (`iStructNamed`) first and recombined after (`typedPointsto_combine`).
- **Needed by.** U1's accessor proofs (`Proof/go_etcd_io/bbolt/internal/common/`), and every
  proof that loads one field of a struct it owns whole (U8's `node.childAt`).
- **Here.** Split and recombine by hand.
- **Proposal.** An `IntoField`-style search in `wp_load`/`wp_store` that opens a whole-struct
  points-to at the field and closes it again.
- **Status.** Not started.

### General lemmas to move to Perennial (2026-11-04, bbolt)

- **U1's `Proof/go_etcd_io/bbolt/internal/common/Lemmas/Bytes.lean`**: byte points-to bounds,
  byte slices over a byte points-to, persistence; copied from Perennial's
  `unsafememory/Pages.lean`, an example's module that cannot be imported.
- **U2's `Proof/go_etcd_io/bbolt/internal/freelist/Lemmas/SliceLen.lean`**: an owned slice of
  `w64`s has fewer than `2^44` elements (its bytes lie below `maxAddr`).
- **Proposal.** Move both into Perennial's `Golang/Theory` (with the `Pages.lean` copies'
  origin), then drop the local copies. **Status.** Not started.

### Heap: allocation returns a meta token (2026-11-03, bbolt's invariant design)

- **Limitation.** GooseLang's allocation specs give the points-to of a fresh location but no
  `metaToken l ⊤` (iris-lean's `GenHeap` has `metaToken`/`metaInfo`; Iris HeapLang's `wp_alloc`
  hands out the token). Without it a library cannot attach ghost data to an object it allocates
  (`metaInfo l N x`: timeless, persistent, agreeing), so a predicate keyed by the object alone
  (`txBytes tx s b`, `boltBkt tx b n g`) cannot be tied to the ghost names of the object's owner
  in a pure law; a package fact cannot carry such a registry either (a fixed proposition: a ghost
  name inside it does not agree between two copies).
- **Needed by.** bbolt's API (`Spec/go_etcd_io/bbolt/Api.lean`): `txBytes_acc`, `boltTx_fill`,
  `boltCur_timeless` (the design `bbolt-inv/design.md`, D-C).
- **Here.** The γ-free predicates take the database's ghost name instead (`txBytes tx γ s b`,
  `boltBkt tx γ b n g`, `boltCur tx γ c …`, `curAt tx γ …`; decided by the coordinator, 2026-11-03;
  `notes/decisions.md`, "bbolt's API spec"). The backend carries `γ.db` already.
- **Proposal.** Every GooseLang allocation spec (`wp_alloc`, `GoAlloc`, composite literals'
  addresses) also gives `metaToken l ⊤`, as HeapLang's does; a general change, not shaped by
  bbolt. With it the extra `γ` could be dropped again (an API change then).
- **Status.** Not started.
### Thread tokens by level: a goroutine of a counted wait group has no token (2026-11-04, lease-expiry P1)

etcd's `EtcdServer.GoAttach` counts its goroutines in a wait group whose counter bound is the
thread bound: `Add` deposits the caller's `threadTok` in the group's invariant
(`Proof/.../etcdserver/InvGoAttach.lean:171-192`), and `fork` makes exactly one token for the new
thread (`wp_fork_tok`, `GooseLang/Lifting.lean:1806`). So a goroutine started by `GoAttach` holds no
token, and cannot itself `GoAttach` or call anything that takes `threadTok`, though Go does both:
`revokeExpiredLeases` (`server.go:860`) calls `ensureLeadership` and `GoAttach`es one goroutine per
expired lease, round after round. No pool inside this repository fixes it (three tokens for two
threads; `notes/lease-expiry-plan.md`, review round 2). Proposed general change
(`notes/bounds-plan.md` D2(b)): split a thread token by level, `threadTok ⊣⊢ [∗ l < L] levelTok l`,
`fork` giving the new thread all levels; a counted wait group then takes `levelTok 0` (bound `k + p <
2·threadBound`), and the goroutine keeps levels `≥ 1` to borrow from pools (lock order gives the
levels). Local workaround: `EtcdServer.revokeExpiredLeases.wp_proof` a marked `sorry` (the user's
approval, 2026-11-04). Not yet proposed on a Perennial branch.

### Adequacy that hands the program its extensions' start resources (2026-10-31, kvdurable)

- **Limitation.** None in Perennial: `goose_adequacy` already gives the WP proof
  `extsGlobalStart`/`extsLocalStart`; this repository's `init_adequate`
  (`examples/lib/etcdstart/Adequacy.lean`), the proposed generic closed theorem, dropped them.
- **Here.** `init_adequate_start` (`examples/lib/etcdstart/AdequacyStart.lean`), any extension list, the
  body's WP taking both start resources; `durable_init_adequate` (`examples/lib/etcdstart/DurableExt.lean`)
  for `[durableExt]`.
- **Proposal.** Land it in Perennial with `init_adequate` (one theorem, `init_adequate` its
  corollary for resources dropped).

### Slices: an empty slice literal is not nil (2026-10-29, authkv G2)

- **Limitation.** `wp_slice_literal` gives an arbitrary pointer for an empty literal, so a proof
  cannot show that `[]byte{}` is not `nil` (in Go it is not; `testCompareSliceToNil` shows it at the
  semantics level). etcd's watch server sends a from-key watch's range end as `[]byte{}`
  (`recvLoop`), so `createRangeOk` has two readings for the end `"\x00"`: "from the key on" or "the
  key alone" (`v3rpc/InvWatchStream.lean`; `notes/status-history.md`, the watch slice).
- **Needed by.** `watcher.Watch.spec`'s from-key watches (its premise `rangeEnd ≠ [W8 0]` excludes
  them today): authkv's root watch of every key (`Watch("", WithPrefix())`, G2,
  `notes/authkv-main-plan.md`).
- **Workaround here.** None; the user chose to wait for the general fix (2026-10-29).
- **Proposed.** `wp_slice_literal_nonnull` (`Perennial/Golang/Theory/Slice.lean`): the literal's
  pointer is non-null, from the backing array's typed points-to (`typedPointsto_not_null`, which
  holds at length zero too); `wp_slice_literal` unchanged, its corollary. A proof, not a semantics
  change: no trusted-base delta.
- **Status.** Landed on Perennial `lean` 2026-10-30 (`6da88b280`), in the pin with this bump
  (branch `pin-6da88b2`, `notes/STATUS.md`, "Perennial pin `6da88b280`"). `#print axioms`: Lean's
  three only.

### Context model: `WithCancel` keeps its parent's values (2026-10-30, authkv G2)

- **Limitation.** Perennial's `WithCancel` specs say nothing of the new context's `Value`: a
  `*cancelCtx` answers every key but its own `&cancelCtxKey` with its parent's value
  (`context.go`, `cancelCtx.Value`), so grpc's outgoing metadata (key `mdOutgoingKey{}`) is the
  parent's. The model cannot state it (`isContext`'s `Values` are unused, the entry below).
- **Needed by.** G2's watch (`notes/g2-watch-auth.md`, row (h)): the watcher's stream runs on
  `WithCancel(&valCtx{inctx})`, and the stream's metadata must be `inctx`'s.
- **Workaround here.** The local trust-boundary axiom `context.WithCancelValCtx.wp_proof`, strengthened
  in place with `⌜metadata.outgoingOf ctx' = metadata.outgoingOf inctx⌝` (the user's choice,
  2026-10-30).
- **Proposed.** A `Value` contract for `WithCancel`/`WithTimeout`/`WithDeadline` (delegation to the
  parent at every key but the context's own), on a Perennial branch by its own workflow, together
  with the `Values` clause below. (h) is retired when it lands.
- **Status.** Open.

### Context model: a descriptor's `Values` constrain nothing (2026-10-29, authkv round 1)

- **Limitation.** `isContext c d` never reads `d.Values` (its docstring: "unused"), so
  `isContext c d ⊢ isContext c { d with Values := ∅ }` and a spec's "no values" says nothing of what
  `c.Value(k)` returns. A law "a context with no values has no value at grpc's metadata key" is then
  false of every context; it was inconsistent with `AppendToOutgoingContext`'s axiom
  (`notes/axiom-review/outgoingOf-noValues.md`, branch `axiom/outgoingOf-noValues`).
- **Needed by.** authkv's `reqCtx` (its `anon` principal sends no token: `WithTimeout(Background())`
  has no outgoing grpc metadata); the same gap as the `WithCancel` entry below (the trace key).
- **Workaround here.** The trust-boundary axiom `context.WithTimeoutBackgroundMd.wp_proof`
  (`WithTimeoutBackground`'s post with `metadata.outgoingOf (ok ctx') = none`), for authkv's callers
  only; `WithTimeoutBackground.wp_proof` stays proved.
- **Proposed.** `isContext`'s `Value` clause at every key: `c.Value(k)` returns `d.Values !! k` (or
  nil), with the derived contexts' specs saying their `Values` (a `cancelCtx`/`timerCtx` the
  parent's, a `valueCtx` the parent's with one more). Then "no values" is meaningful, the `Md`
  spec is proved, and the outgoing-metadata fact a law over grpc's key.
- **Status.** Open.

### Sync: locking a fresh mutex at any invariant (2026-10-30, kvreconf-final)

`sync.init_Mutex` takes `▷ R`, the lock invariant, when the mutex is made. A goroutine that allocates
a mutex and locks it before the invariant holds cannot use it: kvreconf's `StartCluster` locks
`c.mu` and then inserts the founders, and `clusterLockInv` holds only at the `Unlock`. The lock is
needed because the replicas' `run` goroutines, started inside the loop, call `c.replica`. The
workaround here is `wp_Mutex_Lock_fresh` in `Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvreconf/MutexFresh.lean`.
It is proved, with no axiom, from Perennial's exported unsealing equations and `lock.lock`'s code:
`Lock` of a wholly owned zero mutex gives `isMutex m R ∗ ownMutex m` for any `R`, and the
first `Unlock` establishes `R`. Since Perennial d648cfe22 (`sync.Mutex` a struct over a trusted
`internal/sync.Mutex`) it goes through `Proof/sync/MutexOwned.lean` (`wp_Mutex_Lock_owned`,
`wp_Mutex_Unlock_owned`, `init_Mutex_locked`: an owned mutex locked and unlocked, a locked one made
a held lock), which the backend's, bbolt's and mvcc's owned-mutex lemmas use too. Proposed: those
lemmas next to `init_Mutex` in Perennial's `Proof/sync/Base.lean`, after which the local copies go.
Status: not yet proposed.

### Tactics: `wp_auto` and `iunfold` unfold a `token` hypothesis to its model (2026-11-01, kvdurable)

- **Limitation.** In `Cluster.Crash`'s proof, a spatial hypothesis `crasher γ` (kvdurable's
  `def crasher γ := token γ.crt`) came out of `try wp_auto` unfolded past `token` and `own`, down to
  the `UPred` structure (`{ holds := fun n x => iSingleton … ≼{n} x.val, … }`). After that no spec
  can frame it and `iexact` cannot unify it with `crasher γ`. `iunfold isClusterC at Hc'` did the
  same to it, although it unfolds another hypothesis. A `curRep` hypothesis (`ghostMapElem`) in
  `Cluster.restart`'s proof went through `wp_auto` unchanged. Unconfirmed guess: something reduces
  the hypotheses' types to weak head normal form, and `token`/`own` unfold all the way there.
- **Needed by.** `Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvdurable/Cluster__Crash.lean`.
- **Workaround here.** `attribute [local irreducible] crasher in` on the theorem. The package
  init comes from `isClusterC` in a subgoal with only that hypothesis.
- **Proposed.** First a minimal reproduction (a `token` hypothesis through `wp_auto`), then keep
  the tactics from changing hypotheses they do not use.
- **Status.** Open.

### Tactics: `wp_if_destruct` on a loop condition left as `#(decide P) = #true` (2026-10-27)

- **Limitation.** After a `wp_for`, `wp_if_destruct` sometimes splits on `#(decide P) = #true`
  without peeling it to `P`, and `cleanup_bool_decide` (and `simp only [decide_eq_true_iff]`)
  makes no progress on it; unconfirmed guess: `P`'s `Decidable` instance is the one of a Lean
  `if` inside it. Elsewhere `cleanup_bool_decide` between `wp_for` and `wp_if_destruct` suffices.
- **Needed by.** `v3rpc/checkIntervals.lean`'s third loop (found in the pin bump to `edcadb1e5`).
- **Workaround here.** Convert the hypothesis by hand in each branch (`Decidable.byContradiction
  fun h => by simp [h] at Hif`).
- **Proposed.** Make `wp_if_destruct` (or `cleanup_bool_decide`) normalize `#(decide P) = #true`
  whatever `P`'s instance; first a minimal reproduction.
- **Status.** Open.

### Lemmas: `strings.split` of `strings.Join` (2026-10-27, D22 J-T)

Perennial's `Proof/strings/Base.lean` has `intercalate_split` (joining the fields of a split gives
the string back) but not the converse. J-T proves it locally for a one-byte separator no field
contains (`split_intercalate1`, with `splitAux_field`, in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Pipe.lean`: the `X-PeerURLs` header,
`setPeerURLsHeader`'s `Join` read back by the handlers' `Split`). Proposed: the general lemma (any
non-empty separator that is no infix of a field and does not overlap them) in Perennial's
`strings` proofs, and this repository's local copy removed.

### Channels: `recvAu_wand` with a fancy update in the wand (2026-10-27, branch `raft-api`)

- **Missing.** `recvAu_wand` (`Chan/AuSpec/ChanAuBase.lean`) turns a receive's update for `Φ1`
  into one for `Φ2` with a plain wand `Φ1 -∗ Φ2`; every commit of a receive ends at `⊤`
  (`={∅,⊤}=∗ Φ`), so a wand `Φ1 ={⊤}=∗ Φ2` is as sound, and is what a client needs that opens an
  invariant after the receive (raft's `isReadyChan_recvAu`: the `Ready`'s facts become the node
  API's under the cluster's invariants).
- **Workaround here.** `recvNestedAu_wand_fupd`/`recvAu_wand_fupd` in
  `Proof/go_etcd_io/raft/v3/NodeApiImpl.lean` (the same proofs, `iapply Hw` after the commit
  instead of `imodintro`).
- **Proposed change.** The two lemmas in Perennial beside `recvAu_wand` (and the same for the
  send and close updates), then the local copies go.
- **Status.** Open.

### Translation: `sort.StringSlice`'s methods (2026-10-25, leases T3, branch `leases-t3`)

- **Missing.** Perennial's `sort` declares the type `sort.StringSlice` but none of its methods
  (`Len`, `Less`, `Swap`, `Sort`, `Search`), so `sort.StringSlice(keys).Sort()` does not resolve.
- **Needed by.** `lessor.Revoke` (`server/lease/lessor.go`): it sorts the lease's keys before
  deleting them (`notes/leases-plan.md`, L2d).
- **Workaround here.** A trust-boundary spec, `Spec/sort/StringSlice__Sort.lean` (the statement
  of Perennial's `sort.Strings.spec`), an axiom.
- **Proposed change.** Translate the methods in Perennial's `sort` and prove `Sort` as
  `sort.Strings` is proved; then the axiom here goes.
- **Status.** Done (2026-11-20, Perennial `e9988b5cd`): `Len`, `Less`, `Swap`, `Sort` translated and
  proved; `sort.StringSlice.Sort.wp_proof` here is a theorem over `sort.StringSlice.wp_Sort`.

### Tooling: incremental proof checks, and long `·` blocks as auxiliary theorems

- **Missing.** A way to check a proof after an edit without elaborating the whole file
  (`lake build` and `lake env lean` start over each time; Perennial's tutorial checks a file
  with `lake build`), and a way to keep the once-per-declaration work of a long Iris proof
  (instantiation, sharing, the kernel's check of one huge term) from being redone on every edit.
- **Needed by.** Every proof here and in Perennial; most for the longest
  (`watchGRPCStream.run`, 3368 lines: an edit near its end costs about its fresh time).
- **Workaround here.** `etc/lean-check.py` (a kept Lean server; `--fast`, `-e`, `--goal`,
  `--split`) and `Proof/AbstractBullets.lean` (option `abstractBullets`), both generic: the
  script names no project, the tactic module nothing of this repository's.
- **Proposed change.** Move both to Perennial (`etc/lean-check.py`, the tactic in its
  `PerennialMeta` library), document the loop in `docs/PERENNIAL_PROOF_TUTORIAL.md` beside
  `lake build`; `lean-check.py` here then imports nothing of its own (`SPLIT_MODULE`).
- **Status.** Open (2026-10-26, `notes/STATUS.md`, "Checking proofs while editing them").
- **Concurrent clients (2026-10-27).** With eight agents checking files through one server (the
  pin bump to `edcadb1e5`), the server stopped answering twice (its log silent, `Watchdog error:
  Cannot read LSP message: Stream was closed`), kept 33 files open past `--max-open 12`, and once
  reported a file as passing that `lake env lean` showed broken (`checkParallel`). The fallback was
  `lake env lean FILE`. To fix before it moves: eviction under load, and a client timeout.

### Specs: `(*Time).After`

- **Missing.** The pointer-receiver form of `time.Time.After` (Perennial's `Proof/time/PtrMethods.lean`
  has `Add`, `Before`, `Sub` only).
- **Needed by.** etcd's TTL keeper (`simpleTokenTTLKeeper.run`: `nowtime.After(tokenendtime)` on an
  addressable `Time`; the auth plan's S5e, 2026-10-25).
- **Workaround here.** `auth/TokenKeeperRun.lean`'s `time_wp_ptr_After`, the shape of
  `Time.wp_ptr_Before_of`.
- **Proposed change.** `Time.wp_ptr_After_of`/`Time.wp_ptr_After` beside `Before`'s.
- **Status.** Open.

### Specs: `sort.Search` without monotonicity

- **Missing.** A spec of `sort.Search(n, f)` for a predicate that need not go from false to true:
  Perennial's (`Perennial/Spec/sort/Search.lean`) takes `IsMonoPred f n`; without it, the binary
  search still returns an index in `[0, n]` (its loop keeps `0 ≤ i ≤ j ≤ n`).
- **Needed by.** `authStore.RoleGrantPermission` (`server/auth/store.go`): it searches a role's
  permissions by key, and nothing records that a role record's permissions are sorted (the auth
  plan's S4d, 2026-10-24).
- **Workaround here.** `auth.wp_Search_any` (`Proof/go_etcd_io/etcd/server/v3/auth/SearchAny.lean`),
  a proof of that weaker fact over Perennial's translation of `sort.Search`.
- **Proposed change.** `sort.wp_Search_any` (or a spec whose monotonicity premise is optional)
  in Perennial's `Proof/sort`, general; then the local copy goes.
- **Status.** No longer needed here (2026-10-27): the auth plan's E3z fork fix
  (`issues/etcd-auth-grant-permission-same-key.md`) replaced the search by a filter, and
  `SearchAny.lean` is gone (in git history). The general spec is still a reasonable Perennial
  change, with no client here.

### Goose: a parenthesized untyped constant expression in a bitwise operation

- **Missing.** Goose translates `c | ('x' - 'X')` (`internal/strconv.lower`) as an untyped
  subtraction the semantics cannot step, whereas a lone constant (`c | 0x20`) comes out as
  `#(W8 32)`: an untyped constant expression is not folded before it meets a typed operand.
- **Met by.** Perennial's `strconv` change (`c022dbe42`, 2026-10-25): `lower` is a trusted model,
  goose's translation of `return c | 0x20`.
- **Proposed change.** Fold untyped constant expressions in goose (Go's `go/constant` gives their
  values), under Perennial's semantics-change workflow; then `lower`'s model goes.
- **Status.** Open.

### Tactics: `word`'s caches shared between parallel declarations

- **Missing.** Deterministic elaboration under a parallel build. `word`'s caches
  (`Perennial/Std/Word/Cache.lean`: `wordCache` and `failCache`, process-global `IO.Ref`s) are
  shared between the declarations Lean elaborates in parallel within one module, so whether a
  `word` call hits the cache, and hence the heartbeats a proof uses, depends on which declaration
  ran first. A proof near its heartbeat limit then fails on some runs only (and a cached failure
  could in principle leak between contexts). The same class as the flaky `stepLeader.lean` build
  (`notes/flaky-stepleader-build.md`, fixed in Perennial `fb1ecb030`, "no global mutable state
  shared between parallel declarations").
- **Needed by.** `Proof/go_etcd_io/raft/v3/raft__Step/MsgStorageAppendResp.lean`'s
  `wp_Step_MsgStorageAppendResp_snap` (D22 S-d3b): it ran out of 1000000 heartbeats once under a
  parallel full build (2026-10-21) and passes alone, on the same tree. Any proof near its limit.
- **Workaround here.** That theorem's limit raised to 4000000, with a comment citing
  `notes/STATUS.md`, "`word`'s shared cache" (what is proved is unchanged).
- **Proposed change.** The caches keyed per declaration, or held in the tactic's own state
  (`MetaM`/`TacticM` state, or an environment extension reset per declaration), so that a
  declaration's elaboration does not depend on its siblings'.
- **Seen again, within one declaration** (2026-10-27, the compactor pilot): in
  `v3compactor.Periodic.getCompactInterval`/`getRetryInterval`'s proofs, `word` in the two sibling
  branches of one `if` (hypotheses `h < pd` and `¬ h < pd`) gave a proof the kernel rejected
  ("application type mismatch": the second branch's goal closed by the first branch's cached term,
  built over the other hypothesis). So a cached proof does leak between contexts, as the paragraph
  above feared, and fails at the kernel rather than silently. Workaround there: no `word` in sibling
  branches (`rfl`/`omega` and `BitVec.toInt_sdiv_of_ne_or_ne` instead), with a comment.
- **Seen again** (2026-11-01, kvdurable's `openStorage`): `word` in a `prev = 0` branch of a
  `wp_if_destruct` (hypothesis `¬ 0 < prev`) gave a proof the kernel rejected, built over the
  sibling branch's `0 < prev`; and a `word` side goal later in the same proof failed with "unknown
  free variable" (a cached term over a hypothesis of another goal). Workaround there: `omega` on
  `BitVec.toNat` for the first, the `word` fact proved at the top of the proof for the second.
- **Seen again** (2026-11-21, `sort.Stable`'s proofs, branch `prove-stdlib4-stable`): "unknown free
  variable" from `word` in `rotate`'s, `symMerge`'s and `stable`'s proofs, each time with a hypothesis
  holding an `if` (or a loop condition `#!decide (i = j) = #true`) in the context, and gone once that
  hypothesis was cleared, kept in the Iris context (`symMerge`'s `Hsr0`), or introduced after the
  `word`s; once it was a false goal (`stable`'s invariant `bs ≤ 2^62`), so the error can hide a
  plain failure. Workaround there: those hypotheses kept out of `word`'s context.
- **Status.** Not started (found 2026-10-21, `raft-retarget`, now on `lean`).

### Specs: a law for `Done()` of an `isContext` context (2026-10-27, the compactor pilot)

- **Missing.** `isContext` (an `abbrev` of `isContextDef`) has no law for calling `Done()`: clients
  `iunfold context.isContextDef` and take its `#HDone` field (the compactor's `Run` proofs, the
  client's `lessor`/`watchGRPCStream` proofs, leasing's).
- **Needed by.** The spec-first recipe's rule that a client does not unfold another package's
  definitions (`notes/spec-first-plan.md`, phase 3); the freeze of the compactor's specs.
- **Workaround here.** The unfold, kept until the law lands.
- **Proposed change.** `context.isContext_Done : isContext c s ⊢ {{ True }} c.Done() {{ ch γch,
  RET #ch; isContextDone s ch γch }}`, next to `isContext_pers`: branch `context-done-law` of
  Perennial (`3c384b081`, off `lean` at `edcadb1e5`; worktree `/shared/perennial-ctxdone`), checked
  against the pinned `6b58510f9` (the same `isContextDef`), not yet built or landed there.
- **Status.** Landed on Perennial's `lean` (`3c384b081`, 2026-10-27), just past the pin `edcadb1e5`
  (2026-10-27), which did the uniform-function-results migration: the next pin bump brings it, and
  the compactor's `Run` proofs switch to the law then.

### Specs: a law for calling a `cancelSpec` cancel function (2026-10-27, the compactor pilot's phase 4)

- **Missing.** `context.cancelSpec cancel γ P` (a `def`: `□ ∀ Φ, □ P -∗ ▷ (ContextClosed γ -∗ Φ #()) -∗
  WP cancel #() {{ Φ }}`) has no law for the call: clients `iunfold context.cancelSpec` and apply it
  (the compactor's `Periodic.Stop`/`Revision.Stop`, the client's `newClient`, `lessor.resetRecv`).
- **Needed by.** The spec-first recipe's rule against cross-package unfolds (`notes/spec-first-plan.md`,
  phase 3).
- **Workaround here.** The unfold, justified at the compactor's freeze with `isContextDef`'s
  (`notes/decisions.md`, "The compactor pilot's freeze").
- **Proposed change.** `context.cancelSpec_call : cancelSpec cancel γ P ⊢ {{ □ P }} cancel #() {{ RET #();
  ContextClosed γ }}`, next to `cancelSpec_weaken`.
- **Status.** Not started; to land with the next Perennial change (the compactor's proofs switch at the
  pin bump that brings `isContext_Done`).

### Specs: `context.WithCancel`'s cancel function not `nil`

- **Missing.** `context.WithCancel`'s specs (`context.WithCancel.spec`, `wp_WithCancel_Background`,
  `wp_WithCancel_gen_of`, ...) return the cancel function with its triple (`cancelSpec`) but not
  that it is not `nil`, which is true (it is the closure `func() { c.cancel(true, Canceled, nil) }`,
  a `func.mk`; the proof's `simp only [recv_eq_func_mk]` sees it) and which a caller that tests the
  function against `nil` needs.
- **Needed by.** `pkg/v3/schedule`'s `fifo.Schedule` (2026-10-22, branch `fifo-sched`): it panics
  when `f.cancel == nil`, and before `Stop` `f.cancel` is the context's cancel function.
- **Workaround here.** `Proof/go_etcd_io/etcd/pkg/v3/schedule/WithCancel.lean`: local copies of
  `wp_WithCancel_gen_of` and `wp_WithCancel_Background_of` with `⌜cancel ≠ func.nil⌝` added
  (`wp_WithCancel_Background_nn`); no axiom.
- **Proposed change.** `⌜cancel ≠ func.nil⌝` in the postconditions of `WithCancel`'s specs (and of
  `WithTimeout`/`WithDeadline`'s, whose cancel functions are closures too).
- **Status.** Not started (found 2026-10-22).

### Proof idioms: a closed theorem from a program's initializer and body

- **Missing.** A form of `goose_adequacy` for the usual closed theorem: a program
  `init #() ;; body` run from a fresh state (`IsInit`) with one thread, the receipt and thread
  bounds `n + 1`, `n + 2` of an `n`-step execution, the right to initialize (`ownInitializing`)
  from the empty package state, and the conclusion with `v.isPanic = false` for each final value
  (from `UnrecoveredPanic`'s exclusion). Every closed theorem repeated these steps.
- **Needed by.** The examples' closed theorems (2026-10-22, D36): kv's, the counter's and
  kvwitness's over `goose_adequacy`; the etcd examples' over this repository's
  `goose_adequacy_start` (`Proof/runtime/Start.lean`), which stays here.
- **Workaround here.** `Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/Adequacy.lean`:
  `init_adequate` (over `goose_adequacy`, its WP obligation `progOk0`: the initializer's triple
  and the body's WP from the package's predicate and the main thread's token, at every ghost-state
  instance at the state's local context), `adequate_of_unrecovered`, `ownInitializing_of_empty`;
  no axiom. (`etcd_adequate`, the same over `goose_adequacy_start`, is this repository's.)
- **Proposed change.** `init_adequate`, `adequate_of_unrecovered` and `ownInitializing_of_empty`
  in `Perennial/GooseLang/Adequacy.lean` (or beside `IsInit` in `Perennial/Golang/Theory/Pkg.lean`).
- **Status.** Not started (2026-10-22).

### Goose: field selection through a type alias of a struct

- **Missing.** `getStructInfo` (`goose/types.go:358`) matches `*types.Named` without
  `types.Unalias`, so a selector on a value of an alias type (`clientv3.Event = mvccpb.Event`) is
  rejected (`[impossible(go)]: expected (pointer to) struct type for base of selector`).
- **Needed by.** The k8s etcd3 watcher (`parseEvent`, `event.go:80`; `watchChan.startWatching`,
  `watcher.go:516`) and compactor (`compactor.fromWatchResponse`, `compact.go:308`). Not the
  store's unary methods.
- **Workaround here.** The three functions names-only (survey branch's `etcd3.toml`); the
  compactor configured off.
- **Proposed.** `types.Unalias` on the type and on a pointer's element in `getStructInfo`. Tried
  in a scratch copy of the pinned translator: the three translate and their `Code` and
  `GeneratedProof` elaborate; nothing else changes.
- **Status.** Landed (2026-11-04, the user's sign-off on the plan, G1 of
  `notes/k8s-compactor-plan.md`): Perennial `898c0ddc5` (`fix-semantics` Case 31), pinned here
  since 2026-11-04 (branch `pin-898c0ddc5`). The two lines, with tests of a value, a pointer to an
  alias and an alias of a pointer, and the semantics test `testStructFieldThroughAlias`, proved.
  No translation here changed at the pin; its first user is the compactor's watch loop (Q1 (b)).
  `etcdstart.Collect`'s workaround (`mvccpb.Event` for `clientv3.Event`) is gone (2026-11-04): it
  ranges over `wresp.Events` directly, its proof unchanged.

### Goose: imports of packages whose types a body names, and same-named packages

- **Missing.** When a body uses a method or value whose type belongs to a package the Go file
  does not import, Goose adds no import for it, and `pkgRef` (`goose/goose.go:2967`) refers to it
  through an imported package of the same name if there is one. The second is a silent
  mistranslation: `storage.InvalidError.Error` calls apimachinery's `utilerrors.Aggregate.Error`,
  emitted as the standard library's `errors.Aggregate`.
- **Needed by.** The k8s etcd3 store: `utilfeature.DefaultFeatureGate.Enabled` names
  `featuregate.FeatureGate` (`New`, `store.Delete`, nine functions in all);
  `storage.InvalidError.Error`.
- **Workaround here.** `util/feature.toml` imports `featuregate` names-only, so the name reaches
  importers; `InvalidError.Error` names-only (unreached by the store's paths).
- **Proposed.** Import the Lean module of every package whose types a translated body names, and
  make `pkgRef` an error, never a substitution, when the package is not imported under its own
  name.
- **Status.** The substitution is fixed in the pin `ad74ee4f6` (`e5e31069a`: `pkgRef` names a package by
  its own path). The workarounds here remain: the DaemonSet's D2 exclusions (their bodies are named
  hypotheses, `Spec/**/*_body.lean`, of the unlinked phase-5 proofs), `util/feature.toml`,
  `cacher.toml`. Next: drop the D2 exclusions and discharge the body hypotheses by the generated
  unfolds; the missing imports (the first half) are not checked yet.
- **Also the watch cache (2026-10-26, branch `kep-6404`, `notes/kep-6404-plan.md`).** The cacher's
  `processEvent`, `UpdateResourceVersion` and `waitUntilFreshLocked` use the cacher's `metrics`
  variables, of component-base's `metrics` types (`CounterVec`, `HistogramVec`), which the cacher
  does not import: the substitution names them `cacher.metrics.CounterVec` (`Unknown identifier`).
  Workaround here: `cacher.toml` drops its import of the cacher's `metrics` (both are then named
  by their paths) and the names arrive through `consistency`'s public import of the cacher's
  `metrics` and its of component-base's (names only). Its cost: `watchCacheEvent`, whose
  `timeline` field is a `metrics.DispatchTimeline`, is axiomatized (`translate_types` skips a type
  naming a package not imported), so `processEvent` and `UpdateResourceVersion`, which build one,
  cannot be proved until the general fix.
- **Also the DaemonSet controller (2026-10-27, branch `k8s-daemonset-proof`; gap D2 of
  `notes/k8s-daemonset-goose.md`).** Kubernetes names nearly every API and client package `v1`, so
  the substitution hits the controller's main path: `syncDaemonSet` (component-base's
  `metrics.CounterMetric` named as the controller's `daemon/metrics`), `RealPodControl.createPods`
  and `DeletePod` (client-go's typed `PodInterface` named as `k8s.io/api/apps/v1`'s), `ComputeHash`
  (the standard library's `hash.Hash32` as `pkg/util/hash`'s), the node-affinity `Match`es
  (metav1's `ObjectMeta` as core/v1's); ten functions names only. **Tried**: `pkgRef` returning the
  package's own path always (the substitution loop deleted) in a scratch copy of the pinned
  translator: all ten translate and their modules elaborate (the interfaces' modules are in scope
  through public imports), and no other file of the project changes. Now the most needed of the
  open Goose changes for the DaemonSet proof.

### Specs: the builtin `max` (2026-10-26, branch `kep-6404`)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `320a26e12` (etcd-grove#93): `Theory/MinMax.lean`, `wp_min_<T>`/`wp_max_<T>` at every integer type (and named types over them); the identical copies (tracecheck `Own.lean`'s `wp_max_int`/`wp_min_int`, `cacher/store/DefsWCS.lean`'s `wp_max_uint64`, `etcd3/compactor`'s `wp_max_int64`) deleted. Kept, with a different post: raft's `wp_max2_uint64`, mvcc's `sw_wp_max_int64`, `bufio.wp_max_int`, `grpc.internal.mem.wp_max_int`, k8s `HView`'s `wp_max_u64`.

- **Missing.** No spec of the predeclared `max` (`functions go.max [t, t]`): each proof proves its
  own: raft's `wp_max2_uint64` (`raft/v3/InvTracker.lean`), mvcc's `sw_wp_max_int64`
  (`watchableStore__syncWatchers.lean`), the watch cache store's `wp_max_uint64` (`cacher/store/
  DefsWCS.lean`).
- **Proposed.** A spec of `max`/`min` on the integer types in Perennial's predeclared theory.
- **Status.** Not started.

### Goose: a constraint interface's `comparable` term (2026-10-26, branch `kep-6404`)

- **Done in Perennial (pin `f7f22b5e0`, 2026-12-12).** Perennial `c47e05c3c` (#737) defines `go.comparable`; `client_go/tools/cache.toml` still lists its types by name.

- **Missing.** `translate_types` accepts an interface that embeds `comparable`
  (client-go's `tools/cache.Object`: `interface { GetName() string; GetNamespace() string;
  comparable }`) and emits `go.type_term.TypeTerm go.comparable`, which Perennial does not define
  (`Unknown identifier go.comparable`).
- **Needed by.** Nothing yet: the watch cache's store names `tools/cache`'s indexer types only;
  (2026-10-26) the local half of `tools/cache` (store, thread-safe map, indexers) does not use
  `Object`; the typed informers (`TypedResourceEventHandler[T Object]`, DaemonSet plan phase 4) will.
- **Workaround here.** `client_go/tools/cache.toml` without `translate_types`: the types it
  translates are listed by name (2026-10-26, `notes/k8s-clientgo-goose.md`, C6), `Object` stays
  axiomatized.
- **Proposed.** Either a `go.comparable` type set in Perennial's semantics, or Goose rejecting
  (axiomatizing) such an interface under `translate_types`, as it does other unsupported types.
- **Status.** Not started.

### Goose: an axiomatized type alias is declared under another name than its uses (2026-10-26, client-go survey C3)

- **Missing.** An axiomatized alias is declared `axiom X : go.GoType` (`goose/types.go:65`) but
  referred to as `X.ty` like every type.
- **Needed by.** client-go's workqueue (`klog.Logger = logr.Logger` in its configs).
- **Workaround here.** klog's config imports `github.com/go-logr/logr` (names only), so the alias
  translates.
- **Proposed.** Declare the axiomatized alias as `X.ty`.
- **Status.** Not started.

### Goose: `min`/`max` of a named integer type (2026-10-26, client-go survey C4)

- **Missing.** `min(a, b)` on `time.Duration` is rejected (`comparison between non-assignable
  types`): `goose.go:926` joins the first parameter's underlying type with the others' types.
- **Needed by.** client-go's `flowcontrol.Backoff.Next` and `tools/cache`'s
  `threadSafeMap.Transaction` (names only here).
- **Workaround here.** The two names only.
- **Proposed.** Emit `go.min` at the parameters' (named) type and let its semantics take the
  underlying type (type choices are the Lean semantics', Perennial's `AGENTS.md`); joining the
  underlying types in Goose also works (tried in a scratch copy: both translate and elaborate) but
  makes that choice in Goose.
- **Status.** Fixed in the pin `ad74ee4f6` (`0227e444b`: `min`/`max` take the type `go/types` reports);
  the two functions are still names only here.

### Goose: a struct field named like a type of its package (2026-10-26, client-go survey C5)

- **Missing.** In `S.TypeAssumptions` (in `S`'s namespace), a field type that is a package type of
  the same name as a field (`intstr.IntOrString`'s field `Type` of type `Type`) resolves to the
  field's projection (`(y : Type')` is `IntOrString.Type'`).
- **Needed by.** `k8s.io/apimachinery/pkg/util/intstr.IntOrString` (the DaemonSet's rolling-update
  fields). Since 2026-11-18 also the deep copies of `Pod` and `DaemonSet` (`etc/gen-k8s-deep.py`):
  `ProbeHandler`/`LifecycleHandler` copy an `*HTTPGetAction`/`*TCPSocketAction` (an `IntOrString`
  inline) and `RollingUpdateDaemonSet` its `*IntOrString`s, which are never owned while the type is
  axiomatized; their `DeepCopyObject.wp_proof` stay axioms. Still there at the pin `f551a1b46`
  (2026-11-18: dropping `translate_types_except_structs` gives `set_Type : ∀ (x : IntOrString)
  (y : Type')`, which fails to elaborate: "type expected, got (Type' : IntOrString → intstr.Type')").
- **Workaround here.** `intstr`'s structs axiomatized (`translate_types_except_structs`).
- **Proposed.** Qualify package-level types in the generated lemmas (`_root_.Perennial.<pkg>.T'`);
  the binder is written in `structFieldAssumptions` (`goose/lean_types.go`, `set_<field>`), from
  `toLeanTypeP`, which names a type of the package unqualified.
- **Status.** Not started.

### Goose: range over a string (2026-10-26, client-go survey C1)

- **Missing.** `for i := range s` over a string (`[unsupported]: range over string`).
- **Needed by.** apimachinery's `resourceversion.isWellFormed` (the consistency store's
  comparisons).
- **Workaround here.** `isWellFormed` names only (a trust-boundary spec, or a trusted model as the
  byte loop, which computes the same result).
- **Proposed.** Range over a string, stepping by `utf8` decoding (needs a model of
  `utf8.DecodeRuneInString`).
- **Status.** Fixed on Perennial's `lean` (`474911152`, with `wp_string_for_range`; in the pin since
  `edcadb1e5`); `isWellFormed` is translated and proved here since 2026-11-21 (#25).

### Tactics: `wp_apply` after an atomic spec applied with `iapply` (2026-10-27, client-go consistency)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Already fixed by Perennial #680; regression tests `t_afterAtomic`, `t_atomic` in `481915e00` (etcd-grove#93).

- **Missing.** In a proof that applies a logically atomic spec (the `<<{ … }>>` triples of
  `Perennial/ProgramLogic/AtomicFupd.lean`) with `wp_bind; iapply spec $$ [...]`, a later
  `wp_apply lem $$ [...]` in the continuation (after the atomic update is closed) silently does
  nothing: no error at the tactic, the declaration reports only "unsolved goals" at its `by`, and
  `wp_apply_core` there fails with "unknown free variable" and "declaration has metavariables".
  Seen in `Proof/k8s_io/client_go/util/consistency/consistencyStore__WroteAt.lean` (the call of
  `ownerRecord.WroteAt` after `ensureWrittenRecord`'s atomic spec). `wp_apply` directly on the
  atomic spec has the same symptom.
- **Workaround here.** `wp_bind; iapply lem $$ [...]` for the later call too, then `inext; iintro`
  its postcondition.
- **Proposed.** Find the metavariable `wp_apply` leaves (probably the continuation `Φ` of the
  atomic spec, instantiated late, whose context then loses a local cleared by `wp_auto`), and make
  `wp_apply` support atomic specs directly.
- **Status.** Not started.

### Specs: `fmt`'s `ArgWf` for named non-integer basic types (2026-11-05, k8s etcd3 stage 7b)

- **Missing.** `fmt.wp_Sprintf` admits a named type's argument only when its underlying type is an
  integer (`IsIntArgType`, with `fmt.NoFmtMethods`); `types.UID` (`type UID string`, no methods) is
  formatted by `storage.Preconditions.Check` with `%v`.
- **Workaround here.** `types.UID` added to `fmt.methodlessNamedTypes`, the list of the trust-boundary
  axiom `fmt.SprintfNamed.wp_proof` (`Spec/fmt/SprintfNamed.lean`), next to `LeaseID`.
- **Proposed.** `ArgWf` admits a named type with `fmt.NoFmtMethods` whatever its basic underlying
  type (the output of a non-integer one arbitrary from its directive on, as `SprintfOut.other`); with
  `NoFmtMethods` from goose's method sets, the list and the axiom go.
- **Status.** Done in Perennial (`ArgWf`'s `IsStrArgType`: a named string type without formatting methods, holding a
  string; `ArgsWf.cons_named_string`); `fmt.SprintfNamed` and `fmt.methodlessNamedTypes` retired (prove-reflectfmt,
  2026-11-20): `Preconditions.Check`, `Mutex.tryAcquire` and `Election.Campaign` call Perennial's `fmt.wp_Sprintf`.

### Specs: `fmt`'s `ArgWf` for a method-less map argument (2026-10-27, client-go informers)

- **Missing.** Perennial's `fmt.Errorf` spec requires each argument well formed (`ArgWf`), which
  has no case for a value of a named map type without a `String`/`Error` method (`sets.Set[string]`,
  printed with `%v`). client-go's `AddIndexers` passes two.
- **Workaround here.** `Proof/k8s_io/client_go/tools/cache/ErrorfSet.lean` proves
  `wp_Errorf_setArgs` from the model with the faithfulness of that case as its premise.
- **Proposed.** An `ArgWf` case for maps whose type has no formatting method (the value printed
  structurally; the spec needs only that `Errorf` returns a non-nil error).
- **Status.** Not started.

### Specs: `fmt`'s `ArgWf` for `[]string` and `fs.FileMode` arguments (2026-11-14, `wal-leaf5`)

- **Missing.** Perennial's `fmt.Errorf` spec admits only basic arguments and arguments whose
  `Error()`/`String()` has a spec: etcd's `fileutil.CreateDirAll` formats a `[]string` (`%q`) and
  `CheckDirPermission` two `fs.FileMode`s (`%q`, `String()`, untranslated).
- **Workaround here.** `LinuxFs/Spec/fmt/ErrorfStrs.lean` (`fmt.ErrorfStrs.spec`), proved over the model
  (`LinuxFs/Proof/fmt/ErrorfStrs.lean`), the faithfulness argued in its header (as `fmt.ErrorfErrs`).
- **Proposed.** `ArgWf` cases for a slice of basic values (printed structurally, its contents read: a
  fraction held) and for a type whose `String()` is translated and specified (`FileMode.String`).
- **Status.** Not started.

### Tactics: `wp_load` misses a field of a whole-struct points-to with a generic-struct field (2026-10-27, client-go listers)

- **Missing.** With `s ↦{dq} (⟨ri⟩ : daemonSetLister)` in context (a struct whose one field is the
  generic `listers.ResourceIndexer[T]`), `wp_load` of `s.[daemonSetLister, "ResourceIndexer"]`
  reports "could not find a points-to in context covering the address", although the generated
  `AccessStrict` instance `daemonSetLister_access_load_ResourceIndexer` exists and applies when
  used by hand.
- **Workaround here.** Specs state the field points-to (`s.[daemonSetLister, "ResourceIndexer"] ↦
  ri`); constructors split the allocation with the instance's `access_strict`
  (`Proof/k8s_io/client_go/listers/apps/v1/NewDaemonSetLister.lean`).
- **Status.** Not investigated.

### Tactics: `iframe` leaves persistent hypotheses unframed after `iapply` of an atomic spec (2026-10-27, client-go listers)

- **Missing.** After `iapply (atomicSpec ...) $$ [Hr] HAU`, the precondition goal
  `isPkgInit ∗ isCache … ∗ typedOK …` (all available as `□` hypotheses) is not closed by `iframe`;
  `isplitr; iexact H` per conjunct is needed. Similarly after `wp_apply (wp_Pop …) $$ [Hpop Hdn]`
  for `isFIFO`/`processOk` in `controller__processLoop.lean`.
- **Status.** Not investigated.

### Semantics: `sync.Mutex{}` (2026-10-26, client-go workqueue)

- **Missing.** `sync.Mutex`'s model has underlying type `go.bool` (`TrustedCode/sync.lean`), and a
  composite literal at a named type steps at its underlying type, so `&sync.Mutex{}` reaches
  `CompositeLiteral go.bool (LiteralValueV [])`, which has no step (composite literals step at
  structs, arrays, slices, maps and pointers only).
- **Needed by.** client-go's `newQueue` (`sync.NewCond(&sync.Mutex{})`); the backend's
  `backend.wp_mutexLit` (`storage/backend/MutexLit.lean`) states the same gap as an axiom.
- **Workaround here.** A hypothesis class, `EtcdGrove.MutexLitSemantics`
  (`Proof/sync/MutexLitSemantics.lean`, in `SEM_PREMISES`): the empty literal of `go.bool` is
  `false`.
- **Proposed.** An empty composite literal of a type whose underlying type is not a struct (and
  has no literal rule) is its zero value; or `sync.Mutex`'s model as a struct.
- **Status.** PR https://github.com/mit-pdos/perennial/pull/649 (pgaps, 2026-11-21: a step rule for the empty
  literal at `go.bool`) closed after review: Upamanyu Sharma asked for `sync.Mutex` modeled as a struct with one
  `bool` field instead (no new trusted rule); his session writes that change and retires `backend.wp_mutexLit`
  (etcd-grove#16).
  The struct model landed in Perennial (#652/#653, pin d648cfe22, 2026-11-21: `sync.Mutex{}` steps
  through the struct rules). `newBackend` no longer applies `backend.wp_mutexLit` (whose `RET #false` is
  now false of the struct literal: unused, declared still) and `newQueue` no longer needs
  `MutexLitSemantics`'s step (still taken as an instance); #16 deletes both.

### Semantics: `float64(c)` of an untyped integer constant (2026-10-27, client-go workqueue) -- DONE (Perennial `680fbbc03`, perennial#682; class deleted on `prove-ps2-metrics/2026-11-22`)

- **Missing.** `backoff > math.MaxInt64` with `backoff : float64` is emitted as `Convert
  go.untypedInt go.float64 #c` at run time, and `UntypedIntSemantics` converts untyped integers to
  the integer types only.
- **Needed by.** client-go's `TypedItemExponentialFailureRateLimiter.When`.
- **Workaround here.** A hypothesis class, `EtcdGrove.UntypedIntToFloat64Semantics`
  (`Proof/k8s_io/client_go/util/workqueue/UntypedIntToFloat.lean`, in `SEM_PREMISES`): it steps to
  an uninterpreted float of the integer, as `float64(n)` of a typed integer does.
- **Proposed.** Goose folding the constant conversion, or the step in `UntypedIntSemantics`.
- **Done.** mit-pdos/perennial#682 (`680fbbc03`): the step, to `ratToFloat64 c` (one rounding, #676's).
  The local class and `UntypedIntToFloat.lean` are deleted (branch `prove-ps2-metrics/2026-11-22`, with the
  pin that brings it): `When.wp_proof` and the work queue's Links lose the instance premise (a stronger
  statement).

### Specs: `container/heap` (2026-10-27, client-go workqueue)

- **Missing.** No specs of `container/heap` in Perennial. This repository states `heap.Push`,
  `heap.Fix` (the lessor's), `heap.Init`, `heap.Pop` (the work queue's) as trust-boundary axioms
  over the contract `heap.heapIface` (`Proof/container/heap/Defs.lean`); `Init` and `Pop` are
  stated up to a permutation (no heap order).
- **Proposed.** Proved specs in Perennial (the package is plain Go over `heap.Interface`).
- **Status.** Not started.

### Specs: `reflect`

- **Missing.** Perennial translates `reflect` (`Perennial/Code/reflect.lean`) but has no specs.
- **Needed by.** The k8s etcd3 store's unary methods: apimachinery's `conversion.EnforcePtr`
  (`reflect.ValueOf`, `Kind`, `Elem`) and `reflect.New(v.Type())` in `Delete` and
  `GuaranteedUpdate`; lists add `MakeSlice`, `Append` and `Value`'s methods (`growSlice`,
  `getNewItemFunc`). Plan phase 1.
- **Workaround here.** None yet; local trust-boundary specs if the Perennial change is not ready
  by phase 1.
- **Proposed.** Specs of the `reflect` subset generic code uses on pointers and slices: `ValueOf`,
  `TypeOf`, `Kind`, `Elem`, `New`, `Indirect`, `MakeSlice`, `Append`, `Len`, `Cap`, `Set`,
  `Interface`, over Perennial's model of interface values and types.
- **Status.** Not started.

### Standard library: packages not translated, and functions without specs

- **Missing translations.** `encoding/json`, `encoding/base64`, `path` (Perennial translates
  none of them; `iter` is Perennial's since the pin `edcadb1e5`, 2026-10-27).
- **Missing specs.** (2026-10-26) client-go's leaf libraries add `sync.WaitGroup.Go`,
  `container/heap.Init`/`Pop`, `math.Pow`, `os.LookupEnv`, `time.Time.Add/Before/Sub`,
  `math/rand.New`/`Rand.Float64` (the full list per package: `notes/k8s-clientgo-goose.md`).
  Earlier: `strconv.ParseInt`, `ParseUint`, `FormatInt`, `FormatUint`, `ParseBool`;
  some of `strings`; `fmt.Sprint`, `Sprintln`, `Fprintf`; `os.Getenv`; `json.Marshal`,
  `Unmarshal`; `base64.RawURLEncoding`'s methods; `path.Join`, `Clean`. (2026-10-24, rafthttp stage 7d)
  `io.MultiReader` (names-only: an axiom here, `Proof/io/MultiReader.lean`, stated over the
  snapshot pipe's `readerStreams`); `bytes.Buffer`'s methods (a struct without method bodies: the
  k8s-etcd3 axioms `ownBuffer_new` and `Buffer.Write`, which the snapshot sender also uses). (2026-10-25,
  rafthttp stage 7e) `fmt.Sprintf` of non-basic arguments (`fmt.SprintfArgs`, over `fmt.argsOk`, as
  `Printf`/`Errorf`: Perennial's `wp_Sprintf` takes basic types only); `(*time.Duration).String`
  (`time` is translated without `Duration.String`, so its pointer wrapper is missing too).
- **Needed by.** The k8s etcd3 store and `k8s.io/apiserver/pkg/storage`: continue tokens (JSON in
  base64), `prepareKey` (`path`), resource versions (`strconv`), `GetList`'s iterators (`iter`).
  (2026-11-20, auth-mediation M2) etcd's membership operations: `json.Marshal` of a
  `membership.Member` and of a `ConfigChangeContext` (`EtcdServer.AddMember`, `UpdateMember`,
  `promoteMember`), local trust-boundary specs in the smallest form (no error, some fresh bytes:
  `Spec/encoding/json/MarshalMember.lean`, `MarshalConfigChangeContext.lean`); the general fix is a
  model of `encoding/json`'s encoder for structs of basic fields and string slices.
- **Workaround here.** The three packages names-only in this repository's configuration (survey
  branch: `Code/encoding/{json,base64}.toml`, `Code/path.toml`); specs as
  needed, local until proposed.
- **Proposed.** Translations (or trusted models) of the three in Perennial's standard library, and
  the specs above, each with the subset proofs use.
- **Status.** Not started. (2026-10-22) Local trust-boundary specs here for `strings.HasSuffix`,
  `strings.Contains` (`Spec/strings/`). (2026-10-23) Also `strings.TrimSuffix` (`Spec/strings/TrimSuffix.lean`: Perennial's
  `strings` has no body for it) and `path.Join` for the one case `etcd3.New` uses
  (`Spec/path/Join.lean`: `Join(["/", p])` of a clean absolute `p` is `p`, `PathCleanAbs`).
  (2026-10-24, the auth plan's A3) The server's `UserAdd`/`UserChangePassword` call
  `base64.StdEncoding.EncodeToString`: a package *variable* of the names-only package, whose load
  needs a points-to the package's fact (`True`) does not give; they stay names only until a model
  of `encoding/base64` (and of `golang.org/x/crypto/bcrypt`'s `GenerateFromPassword`) exists.

### `reflect.Type` in a struct field: the struct's instances rest on a `sorry` (2026-10-27, client-go reflector)

- **Limitation.** `reflect` is names-only (`Perennial/Code/reflect.toml`: `translate = ["!*"]`), so
  `reflect.Type` (a Go *interface* type) is an axiomatized Lean type whose generated instances
  (`GeneratedProof/reflect.lean`: `Type'_typed_pointsto`, `Type'_into_val_typed`) are
  `sorry -- axiomatized type`. A translated struct with a `reflect.Type` field gets its own
  instances from them when it is generated, so every proof that touches such a struct's fields
  reaches the `sorry`s; a later higher-priority instance (as `Proof/reflect/Values.lean` does for
  `reflect.Value`) does not help, the struct's instance is already elaborated.
- **Needed by.** client-go's `Reflector` (`expectedType reflect.Type`): the reflector's proofs
  (`Proof/k8s_io/client_go/tools/cache/Reflector__*.lean`, phase 4 of
  `notes/k8s-daemonset-plan.md`) rest on the two `sorry`s (in `etc/tcb-baseline.txt` and the
  client-go collections since 2026-10-27).
- **Proposed.** Translate `reflect`'s type declarations (`translate_types`, or `Type` alone: an
  interface type, whose values Perennial represents as any interface's), keeping its functions
  names only. A Perennial change, designed and reviewed on its own.
- **Two incoherent instances (2026-11-10, k8s 7e-2).** `Proof/reflect/Values.lean` now gives
  `reflect.Type'` a higher-priority `TypedPointsto` (`type_typed_pointsto`: `heapTypedPointsto` from
  the axiom `type_intoVal_inj : go.IntoValInj reflect.Type'`, so it depends on `hG` and `intoVal`) and
  an `IntoValTypedUnderlying` axiom (`type_into_val_typed`), so that `getNewItemFunc` (which
  allocates a `reflect.Type` cell) no longer reaches the generated `sorry`s. The generated
  `Type'_typed_pointsto`/`Type'_into_val_typed` still exist, and the reflector's
  `Reflector.expectedType` field was elaborated against them: the two instances are incoherent
  (a proof that mixes a struct's `Type'` field with a `Type'` cell would not connect them). Not
  unsound, but only a fix at the source (above) gives one instance.
- **Status.** Done (2026-11-20, group `reflecttype`, Perennial `090fdac23`): `Perennial/Code/reflect.toml`
  translates `Type` (`translate = ["!*", "Type"]`), so `reflect.Type'` is `GoInterface` with the
  interface's method list as its underlying type, and Perennial's interface instances apply; the
  generated `sorry`s are gone, and with them this repository's `type_intoVal_inj`,
  `type_typed_pointsto` and `type_into_val_typed` (`Proof/reflect/Values.lean`): one instance.

### Goose: a names-only package's constants are values of unknown shape

- **Need.** A names-only package's constants are axiomatized `val`s
  (`k8s.io/apiserver/pkg/features.AllowUnsafeMalformedObjectDeletion`). Binding one (`let x :=
  features.F`, as Goose translates a call argument) is a beta step whose premise is that the value
  is not a panic (`pure_beta`), which nothing says of an axiom.
- **Workaround here.** `Proof/k8s_io/apiserver/pkg/features/Values.lean`: a trust-boundary axiom
  that this constant is not a panic value, used by `store.Delete`'s proof (`wp_pure` with it in
  the context).
- **Proposed fix.** Goose could translate a names-only package's constants (their values are
  constant expressions, never code), or emit with each axiomatized constant the fact that it is a
  value of its Go type (`#(c : V)` for a Lean type `V` of the constant's type), from which
  `isPanic_intoVal` gives the premise.
- **Status.** Not started.

### Goose: interface types whose methods name an alias stay axiomatized (G1)

- **Limitation.** Goose's `getStructInfo`/type translation does not see through type aliases
  (`notes/k8s-etcd3-goose.md`, G1): a type naming an alias is skipped by `translate_types`, so it
  is axiomatized. (2026-10-23) `k8s.io/apiserver/pkg/storage/feature.FeatureSupportChecker`
  (`CheckClient(ctx, client, storage.Feature)`, `storage.Feature = string`) stays axiomatized even
  with its imports configured (G4's fix made `client` concrete).
- **Needed by.** `etcd3.New` calls `feature.DefaultFeatureSupportChecker.CheckClient(...)`.
- **Workaround here.** The `storage/feature` package's fact (`checkerInit`,
  `Proof/k8s_io/apiserver/pkg/storage/etcd3/Base.lean`) is the call's own WP, the variable's load
  included, so no proof touches the axiomatized type's `sorry` instances.
- **Proposed fix.** `types.Unalias` in Goose where it resolves a named type (G1).
- **Status.** Not started. G1's fix (`getStructInfo`, Perennial `898c0ddc5`) covers field
  selection only: at that pin `feature.FeatureSupportChecker` is still axiomatized.

### `≤u` has no transitive instance (conversion to a defined type of a named interface)

- **Limitation.** `InterfaceSemantics.convert_to_interface` needs `to ≤u go.InterfaceType elems`;
  `≤u` (`UnderlyingEq`) is found from one `<u` step only (`unfold_to_underlying_eq`,
  `Golang/Theory/PostLifting.lean`), and `UnderlyingDirectedEq`'s docstring mentions a transitive
  instance that does not exist. A defined type of a named interface (`type Codec Serializer` in
  `k8s.io/apimachinery/pkg/runtime`: `Codec <u Serializer.ty <u interface{Encoder; Decoder}`) then
  has no conversion step.
- **Needed by.** The k8setcd3 driver's `Main` (`etcd3.New(..., codec{}, ...)`, 2026-10-23).
- **Workaround here.** A local instance proved from the two `TypeAssumptions` (`haveI` in
  `Proof/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/Main.lean`); no axiom. Also met by
  client-go's pager (2026-10-28, `k8s-daemonset-proof`): `meta.List` (`type List
  metav1.ListInterface`), two named types deep; a local instance `metaList_underlying`
  (`Proof/k8s_io/client_go/tools/pager/Defs.lean`), no axiom.
- **Proposed fix.** An instance `[t <u t'] [t' ≤u t''] : t ≤u t''` (in place of
  `unfold_to_underlying_eq`, terminating since `<u` is directed), or the docstring corrected.
- **Status.** Not started.

### `time.Time.IsZero` has no model

- **Missing.** Perennial's `time` translation at the pin has no `(*Time).IsZero` method, so a
  call to it does not step.
- **Needed by.** client-go's `retryWithDeadlineImpl.After` (`tools/cache/retry_with_deadline.go`:
  `if r.firstErrorTime.IsZero() ...`), called by `Reflector.watch` on every watch error
  (2026-10-28, `k8s-daemonset-proof`, phase 4 fifth round).
- **Workaround here.** `retryWithDeadlineImpl.After`'s spec is a named hypothesis (`?` in
  `etc/link-lean-first-k8scache.txt`, `links_pending`): it updates the retry's own fields and
  returns; no axiom.
- **Proposed change.** `Time.IsZero` in Perennial's `time` model (true exactly of the zero value)
  with its spec beside `Time.Sub`'s.
- **Status.** Not started.

### The type set of an interface with an embedded interface

- **Limitation.** `typeSetTermContains t (TypeTerm t')` is `t = t'`
  (`Golang/Defn/Interface.lean`), and Goose translates an embedded interface (`type Serializer
  interface { Encoder; Decoder }`) as `TypeElem [TypeTerm Encoder.ty]`. Go's type set of a term
  that is an interface is that interface's type set, so in the model no concrete type is in
  `Serializer`'s (or `Codec`'s) type set: a type assertion to such an interface panics where Go
  succeeds (the model is less defined, so proofs stay sound, but such an assertion cannot be
  verified).
- **Needed by.** Nothing yet (found 2026-10-23 while converting the driver's codec to
  `runtime.Codec`; conversions and method calls do not consult type sets).
- **Proposed fix.** In `typeSetTermContains`, a term whose underlying type is an interface
  contributes that interface's type set (`typeSetContains t t'`); a semantics change, through
  Perennial's `fix-semantics` workflow.
- **Status.** Not started.

### `os.Getenv`, `strconv.ParseBool`, `strconv.ParseInt` have no specs

- **Limitation.** All three are names-only in Perennial (no body, no spec).
- **Needed by.** `k8s.io/apiserver/pkg/storage/etcd3`'s `init` (`watcher.go`: whether
  `KUBE_PANIC_WATCH_DECODE_ERROR` parses as true), which the driver's initialization runs.
  (2026-10-27, branch `k8s-leaf-cache`) `ParseInt`: client-go's thread-safe store
  (`tools/cache`, `parseRVForMetricsWithTruncation`, the resource-version metric).
- **Workaround here.** Trust-boundary specs (`Spec/os/Getenv.lean`, `Spec/strconv/ParseBool.lean`,
  `Spec/strconv/ParseInt.lean`, axioms in `Proof/`): each returns some value.
- **Proposed fix.** Specs in Perennial (`ParseBool` can be translated: it is pure).
- **Status.** Not started.

### Goose: a type defined over a type of a package the file does not import (G3)

- **Limitation.** `grpclog.LoggerV2` is `type LoggerV2 internal.LoggerV2`; `grpclog/internal` is
  not translated, so `LoggerV2` is axiomatized and a conversion to it does not step.
- **Needed by.** `etcd3`'s `init` (`logger.go`: `grpclog.SetLoggerV2(klogWrapper{})`).
- **Workaround here.** `etcd3`'s `klogWrapper_toLoggerV2` (generated into its `Init.lean` from
  `etc/gen-init.py`): the conversion returns some interface value.
- **Proposed fix.** Translate `grpclog/internal` names-only (configuration here), or G3's general
  fix in Goose (`notes/k8s-etcd3-goose.md`).
- **Status.** Not started.
- **Also `hash` (2026-10-22, branch `kvhasher`).** Perennial does not translate `hash`, so mvcc's
  `kvHasher` (a `hash.Hash32` field) was an axiomatized type with `sorry` instances, the
  repository's last two `sorry`s. Workaround here: `hash` types-only in this repository
  (`Code/hash.toml`, `-lean-root hash=`, as `encoding/hex`), which makes Goose translate
  `kvHasher` as a struct. Proposed: `hash`'s interfaces in Perennial's standard library (and
  `hash/crc32`'s model, which would make `newKVHasher`, `kvHasher.WriteKeyValue` and `Hash`
  provable); then this repository's `hash` translation goes. (2026-11-21: the three are proved, over this repository's
  local `hash/crc32` model; the upstream proposal stands.)

### `encoding/binary`'s `Write`/`Read`, and protobuf at the bytes (2026-10-22, rafthttp stage 3, branch `rafthttp-plan`)

- **Missing.** Perennial translates `encoding/binary`'s byte orders but not `Write`/`Read`
  (names-only: they go through `reflect`); and `google.golang.org/protobuf` is names-only, so its
  `Size`/`Marshal`/`Unmarshal` have no spec there.
- **Needed by.** rafthttp's message codecs (`messageEncoder.encode`, `messageDecoder.decodeLimit`,
  the msgappv2 pair next): a length prefix written with `binary.Write` and read with `binary.Read`,
  and raft's messages marshalled.
- **Workaround here.** Trust-boundary axioms: `Spec/encoding/binary/{WriteUint64,WriteUint8,
  ReadUint64}.lean` (Go's fast path of an integer, stated over the writer's `Write` / the reader's
  `io.ReadFull`), and generic protobuf specs over a per-type wire model (D38a:
  `Proof/google_golang_org/protobuf/proto/InvProto.lean`'s `PbType`, `Spec/google_golang_org/
  protobuf/proto/{Size,Marshal,Unmarshal}Pb.lean`).
- **Proposed.** Specs of `binary.Write`/`Read` of fixed-size integers in Perennial (or a trusted
  model of their fast path); and, if the generic vocabulary proves itself across the codecs and
  the older per-type specs move onto it, `PbType` and its three specs as Perennial's protobuf
  boundary.
- **Status.** Not started.

### The `WaitGroup` join idiom's `Add(n)`, and `Sprintf` of a `Stringer` (2026-10-23, rafthttp stage 4d, branch `rafthttp-plan`)

- **Missing.** (1) `sync.join.WaitGroup.wp_Add_of` (and `sync.tokJoin`'s) covers `Add(1)` only,
  though `sync.WaitGroup.Add.spec` takes any delta. (2) `fmt.wp_Sprintf` admits arguments of
  predeclared basic types only (`fmt.ArgsWf`): an argument with a `String` method (a
  `types.ID`) is outside it, though Go's formatting then only calls that method.
- **Needed by.** (1) rafthttp's `pipeline.start`, `p.wg.Add(connPerPipeline)` (`4`). (2) rafthttp's
  `peerStatus.deactivate`, `Sprintf("failed to %s %s on %s (%s)", action, s.id, source, reason)`.
- **Workaround here.** (1) `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/
  WaitGroupAdd.lean`, `wgJoin_wp_Add4_of` (`wp_Add_of`'s proof with four ghost steps; proved, no
  trust). (2) `Spec/fmt/SprintfID.lean`, a trust-boundary axiom for `types.ID` arguments (as
  `SprintfNamed`, `SprintfClientPtr`). Also (1) (2026-11-14, branch `net-tcp`): acceptloop's
  `Call` (`wg.Add(2)`), `NetTcp/.../examples/net/acceptloop/Join.lean`'s `wp_Add_many`, a copy of
  `examples/mvccrand/RunChecksJoin.lean`'s (the part cannot import the main tree).
- **Proposed.** (1) `wp_Add_of` for a delta `n` (`0 < n`, the bound `num_added + n < 2^31`),
  giving `n` `ownDone`s (a `[∗list]` over `List.replicate n`); the `Add(1)` statement derived.
  (2) `wp_Sprintf` over arguments whose `String`/`Error` method has a given spec (a WP returning
  some string), covering `Stringer`s generally.
- **Status.** Not started.

### `fmt.Errorf`'s result: a fresh pointer error (2026-10-23, rafthttp stage 4e, branch `rafthttp-plan`)

- **Missing.** `fmt.Errorf.spec` gives only that the error's `Error()` returns some string; it does
  not say the error is a fresh pointer (`*fmt.wrapError` or `*errors.errorString`: `IsPointerError`,
  as `errors.New.spec` says), so a caller cannot show it differs from a package's error variable.
- **Needed by.** rafthttp's `checkPostResponse`, whose `fmt.Errorf` errors must not be
  `errMemberRemoved` (`postErr`: `pipeline.post`'s caller reports only that one on `errorc`).
  (2026-11-04, bbolt U4c) bbolt's `DB.allocate` compares `DB.mmap`'s error (an `fmt.Errorf`
  error on its error paths) with `ErrMaxSizeReached` (`err == ErrMaxSizeReached`, stuck unless a
  side's dynamic type is known comparable): `Mmap/Remap`'s `DB.mmap.spec` states its error
  `errPtrTyped` instead, which `fmt.Errorf.spec`'s post would give with `IsPointerError`.
- **Workaround here.** None yet: `checkPostResponse` is a spec only. (Stage 5e-3) The stream
  reader's `dial` uses a local trust-boundary spec, `Spec/fmt/ErrorfPlain.lean`: with no `%w` the
  error is an `*errors.errorString` (Go's `Errorf` returns `errors.New(s)`), whose `Error()`
  returns the message, so a leaf of an error tree (`errors.Is` of it, in `run`).
- **Proposed.** `fmt.Errorf.spec`'s postcondition with `IsPointerError err` (for a format without
  `%w`), as `errors.New`'s; or the `*errors.errorString` form above.
- **Status.** Not started.

### `strings.TrimSuffix` without a spec (2026-10-23, rafthttp stage 5e-3, branch `rafthttp-plan`)

- **Missing.** Perennial translates `strings.TrimSuffix` names-only and has no spec for it
  (`TrimPrefix` has one).
- **Needed by.** rafthttp's `streamReader.dial` (a `412`'s body, `TrimSuffix(string(b), "\n")`).
- **Workaround here.** `Spec/strings/TrimSuffix.lean`, a trust-boundary axiom: some string.
- **Proposed.** A translation or model of `TrimSuffix` with a spec (the string without the suffix,
  if it ends with it), as `TrimPrefix`'s.
- **Status.** Not started.
### Tactics: framing up to the projections of a structure instance

- **Missing.** The proof mode's matching of a hypothesis against a goal (`iframe`, the `$$`
  arguments of `iapply`/`ihave`) does not see through the projection of an anonymous constructor:
  `dghostVar (γ.withPhys p).rst dq v` does not frame `dghostVar γ.rst dq v`, nor `crevFrozen γ`
  the premise `crevFrozen (γ.withPhys p)`, though they are definitionally equal (`rfl`) and Lean's
  `exact` accepts them.
- **Needed by.** The store's names at the current physical names (`mvcc.StoreNames.withPhys`,
  D22 receiver epochs S5b, 2026-10-22): every proof that works at `γ.withPhys p` and uses a
  logical fact of `γ`.
- **Workaround.** Explicit rewrites by `rfl` lemmas (`mvcc.isStore_withPhys`, ..., the
  `withPhys_simp` tactic of `InvStore.lean`), lemmas bridged in term mode
  (`readerPool_checkout_p`, `revMuInv_open_cur`), and `revMuBody` with separate logical and
  physical names.
- **Proposed.** iris-lean's (not Perennial's) frame and specialization matching could unify up to
  `whnfR` of projections of constructor applications (structure eta), as Lean's `isDefEq` does at
  reducible transparency for `instances`. Not proposed yet: to be weighed against the cost of
  every match.
- **Status.** Open (observed; no change drafted).

### Context: `Canceled`'s message cell in `context`'s package facts

- **Missing.** Perennial's context initialization allocates `Canceled` with `errors.New("context
  canceled")` and persists the `errorString`'s `s` field, but `isInit`'s `"#HCanceled"` keeps only
  `isTypedErr`: a proof cannot tell `Canceled` apart from another `errors.New` value (D37, D19k).
- **Needed by.** `ctxErrClientAllW_of` (`client/v3/ErrorsNewOk.lean`): a context's error is no
  caller's `errors.New` value (`errCellOk`), for the Kubernetes driver's sentinel errors.
- **Workaround here.** `context.ErrAny` (this repository's trust-boundary axiom) states the cell
  of `Canceled`'s value and that `DeadlineExceeded`'s is no `*errorString` (true of Go).
- **Proposed change.** `"#HCanceled"` with the cell (`x.[errorString, "s"] ↦□ "context
  canceled"`, as this repository's `errStrCell`), and `"#HDeadlineExceeded"` with its dynamic type
  (`deadlineExceededError`); then `ErrAny` drops the two facts.
- **Also needed by** (2026-10-27). Now that method sets are known (pin `6b58510f9`), this is all the
  premises `EtcdGrove.ContextReadErrs` and `ContextErrsClient` of the server examples' closed
  theorems still need: the dynamic types of the two values (then their method-set parts follow by
  `go_type_set`).
- **Status.** Not started (found 2026-10-23).

### `encoding/base64` (the auth plan's E2u, 2026-10-26; E2x)

- **Missing.** Perennial has no `encoding/base64`, not even names-only. etcd's
  `EtcdServer.UserAdd` and `UserChangePassword` hash the password with bcrypt and put the hash in
  the request base64-encoded (`v3_server.go`); the k8s etcd3 store's continue tokens are JSON in
  base64.
- **Workaround here** (E2x, 2026-10-26; the user chose this over a Perennial model). The package is
  names-only in this repository's configuration (`Code/encoding/base64.toml`, the k8s-apiserver
  project's translation; the etcd project maps `encoding/base64=` to it, `etc/goose.py`). Its
  package fact (`Proof/encoding/base64/Base.lean`, `base64Init`) says `StdEncoding` holds a fixed
  `*Encoding` whose `EncodeToString` returns the opaque `encoding.base64.stdEnc` of its argument's
  bytes; the trust-boundary axiom `StdEncoding_init` (`Proof/encoding/base64/Init.lean`,
  `etc/gen-init.py`) establishes it. `auth.stdB64Enc` is that `stdEnc`, and `selectPassword`'s
  boundary spec says its decoding of such an encoding has no error, so `EtcdServer.UserAdd` is
  proved to propose a `pwSure` request (`server_user_add_sure`).
- **Proposed change (later).** `encoding/base64` in Perennial: `StdEncoding` (a package variable
  with its fact), `EncodeToString` and `DecodeString` with a model of the standard encoding (or at
  least `DecodeString (EncodeToString b) = (b, nil)`), translated or as trusted models. It would
  turn `StdEncoding_init`'s method clause and `selectPassword`'s decode clause into theorems, and
  serve the k8s etcd3 store's continue tokens.

### `wp_load` of a struct field through a fractional points-to (2026-10-27, DaemonSet plan phase 3)

- **Missing.** Loading a field (`![t] (StructFieldRef T f l)`) needs `l`'s struct points-to at
  fraction 1 for `wp_auto` to split it; at a fraction `dq` (a persistent configuration, a shared
  `*Preconditions`) the load is stuck.
- **Workaround here.** Persistent structs are stated field by field (the model's `cfgAt`); a
  fractional one is split by `iStructNamed` and recombined with `typedPointsto_combine` around the
  loads (`Server.remove`'s preconditions, the `ObjectMeta` accessors).
- **Also met (2026-11-19, k8s-authz batches 1 and 3).** `wp_load`/`wp_auto` load a field through
  `p ↦ u` but not through `p ↦{dq} u` with a variable `dq` (the methods of
  `ConditionsAwareDecision`/`ConditionsAwareDecisionUnion`, whose receivers are read at any
  fraction). Workaround: apply the generated access instance by hand,
  `icases (T.T_access_load_<field> p u dq).access_strict ...` (e.g.
  `ConditionsAwareDecisionUnion__hasConditionalAuthorizerName.lean`).
- **Proposed change.** The field-access instance (`solve_pointsto_access_struct`) at any fraction.

### `strconv.Itoa` has no spec (2026-11-11, trace-check S7 part 2)

- **Missing.** A spec of `strconv.Itoa` (Perennial translates `strconv`, but specifies only
  `ParseUint` and the errors).
- **Who needs it.** The trace-check harness's proposer (`examples/raft/tracecheck/concurrent.go`,
  `[]byte("v"+strconv.Itoa(k))`): any string serves (the plan's Q33).
- **Workaround here.** None yet: `RunConcurrent`'s proof is not written.
- **Proposed (general).** `strconv.Itoa.spec` (and `FormatInt`'s): the decimal string of the value,
  proved from the translation (or, weaker, some string).
- **Status.** Recorded only.

### A thread-token join with several adders (2026-11-11, trace-check S7 part 2)

- **Missing.** `sync.tokJoin`/`sync.tokJoinL` bound a wait group's counter by thread tokens, with one
  exclusive adder (`ownAdder`, with the waiters' token); a group added to by several goroutines
  concurrently, without bound, then waited on once, has no idiom.
- **Who needs it.** The trace-check harness's network (`c.net`: every `app` goroutine's `send` adds one
  goroutine per message; `RunConcurrent` waits after the `app`s end) (the plan's Q34).
- **Workaround here.** None yet (the proof is not written); a local protocol over `WaitGroup`'s raw specs
  is possible.
- **Proposed (general).** `ownAdder` fractional (`Add` with any fraction, `Wait` with the whole), the
  counter backed by the adders' deposited thread tokens as `tokJoin`'s.
- **Status.** Recorded only.

## Landed

### Method values save their receiver; one receiver rule for calls, method values, `defer` and `go` (2026-12-22; perennial#759, issue #758)

A call of a value or promoted method now goes to the method's own receiver, not through a generated pointer wrapper. Here: value-method
specs are stated on the value, promoted calls take the embedded object's spec, and the wrappers' lemmas are deleted.

### Pin the callees of `fmt.pp.printValue` and `fmt.getField` (2026-12-21, #94, #101; perennial#761, `5aeb94c0a`)

Perennial `3da114f01` translated `printValue`, whose calls to `reflect.Value.{Bytes,Complex,Field,Float,NumField}` and
`internal/fmtsort.Sort` reached entries with no body fixed: 6 entries for each of 14 axioms (84 pin findings). They are pinned now,
and the pin check has no new finding.

### Translate `strings.SplitN` and `genSplit` (2026-12-22, #98; perennial#760)

Translated and proved, so the axiom `strings.SplitN.implOk` is deleted. `genSplit` computes `len(s)+1`, so a plain endpoint is
shorter than `2^63-1` bytes (`notes/specs-only/ledger.md`).

### `==` of two interfaces checks that the dynamic type is comparable (2026-12-23; perennial#764, issue #762)

Two interfaces of the same uncomparable type now get stuck where Go panics. No axiom about a translated body allows such a comparison
(`notes/axiom-review/translated-bodies.md`, read, not proved).

### Standard-library pins for the translate-closure rows (2026-12-16, #94 batch C; landed `9e6ea567a`, perennial#754)

Names-only std-lib entries that a pinned translated body calls (the pin gate's `closure` rows), pinned: translated
`strings.CutPrefix`/`trimLeftUnicode` (+ `internal/stringslite.CutPrefix`, `ContainsRune`), `slices.Contains`/`Index`,
`math.Float32bits`, `sync.poolCleanup` (+ `allPools`/`oldPools`), `strconv.AppendInt`/`AppendUint`; opaque bodies that
claim nothing for `sync/atomic.OrUint64` (assembly), `runtime.Stack`, `encoding/binary.dataSize`/`(*encoder).value`.
Approved by coordinator-E for Upamanyu; review-trusted OK (3 NOTEs). Pin moved to it on `p2-pinC/2026-12-16`.

### Goose puts a large package's function bodies in chunks of their own (2026-12-16, #91 chunksplit; landed `8b95b37c5`, perennial#750)

- **Change.** Goose's `leanChunks` split only the `TypeAssumptions` classes out of a large package; every `.impl`
  body stayed in `chunk0`, checked one declaration after another (etcdserverpb's: 8.2 MB, 45s idle, 93s on the cold
  build's critical path). Now a package whose bodies take more than 512 KiB of Lean puts them in chunks of about that
  size (at most 16), each importing `chunk0`; class chunks import the body chunks they name. Layout only: every
  declaration's name and text unchanged (56 packages re-split here; the proof fingerprint identical).
- **Here.** `etc/gen-init.py` reads a package's chunks and imports a package's module (not the chunk with `info'`);
  `etc/cachedsize-check.py` keys code by package module; `etc/verified-code.py` reads the chunks (it missed the bodies
  of every split package). Measured: etcdserverpb done 4.3 min instead of 7.7 into a cold build, client/v3 6.2 instead
  of 9.5; the wall waits on the Fs -> os Crash -> bbolt -> backend -> mvcc chain, of the same length.
- Status: landed (`ac0e089f9` merged with lean `a17c65a4e` as `8b95b37c5`; approved by coordinator-E for Upamanyu).
### `wp_load`/`wp_store` ran one `Access` search per hypothesis: ~0.5s per `wp_apply` in large contexts (2026-12-16, #91 wpapply)

- **Gap.** `wp_auto` (and so every `wp_apply`'s continuation) takes a load or store by trying
  `Access (l ↦ ?v) _ P ?P'` on each hypothesis `P` in turn (`Mem.lean` `iWpLoadStepV`/`iWpStoreStep`;
  `hypsListFor` promotes only a points-to at syntactically the same address). Each failing search costs ~6ms,
  because it redoes the `AccessStrict` subgoal (searched from the address, independent of `P`, over the thousands
  of generated struct field instances). With 100-240 hypotheses and the points-to near the end (an address such as
  `epAppliedIAddr ep`, not syntactically `StructFieldRef … ep`) that was ~0.5s per step: 7520 searches, 27.1s of
  `WriterIncomingWalkLinked`'s 74s; 15383 searches, 98.6s of `NewServerFreshGuardedLinked`'s 376s (profiled,
  `/shared/tmp/ps2/wpapply/prof-whole.out`).
- **Needed by.** The critical-path linking proofs (`examples/etcd/dist/crash/m1`, the `NewServer*` family,
  `EtcdServer__applyEntryNormal`); every proof with loads in a large context.
- **Workaround here.** None (proof-side, a hypothesis could be moved to the end of the context).
- **Change.** Perennial branch `wpapply-perf`: `accessFilter` computes once per load/store the chain
  `A = Y₀, Y₁, …` (`Yₖ₊₁` the solution of `AccessStrict Yₖ Yₖ' ?Y ?Y'`, by the same IPM search) and skips the
  hypotheses that unify (in the search's configuration) with none of them. Exact when `Access` has only its two
  instances (checked; otherwise no filtering), since iris-lean's IPM search never backtracks into a solved
  subgoal. Options `goose.wp.accessFilter` (on) and `goose.wp.accessFilterCheck` (off: runs the skipped searches
  and fails if one succeeds). A full etcd-grove and Perennial build with the check on found no mismatch.
  Measured (per-module CPU, paired cold builds on the VM): `WriterIncomingWalkLinked` 69->42s,
  `NewServerFreshGuardedLinked` 194->140s, `EtcdServer__applyEntryNormal` 404->252s, `NewServerR` 289->191s,
  the `NewServer*`/`NewServerRestartCore*` family about -33%, `SnapApplyWalk` 122->63s; etcd-grove's total CPU -4%.
  Paired `lake env lean` (same VM, same time; wall s, before -> after): `WriterIncomingWalkLinked` 141->63,
  `NewServerFreshGuardedLinked` 358->243, `WriterIncomingApplyAllLinked` 50->21, `RestartBootstrapPreLinked` 35->18,
  `NewServerRestartGuardedLinked` 303->235, `EtcdServer__applyEntryNormal` 251->208, `NewServerR` 269->226.
  Status: landed. perennial#751 (branch `wpapply-perf`, `cb64d1b70`, reviewer upamanyus) is Perennial `a17c65a4e`; the pin reached it 2026-12-16 (branch `z4-pinacc/2026-12-16`, #91 7775061003).
- **Left.** After the fix, the next costs in these proofs are iris-lean's `iframe` (one `Frame` search per
  hypothesis, 5-7s per module) and `wp_auto`'s whole-expression `simp` that changes nothing (`iWpExprSimp`:
  `needsGooseSimp` answers yes, 25-48ms per `wp_apply`).

### Lean v4.37.0 (2026-12-15, zeldovich's request, #95; landed `4ff4a82b6`, perennial#744)

- **Change.** Perennial `baf78d48b` + `4ff4a82b6`: toolchain `leanprover/lean4:v4.36.0` -> `v4.37.0`; iris-lean
  `40e64184` -> **`086bb5c0`**, the head of iris-lean's branch `v4.37.0-rc1` (our previous pin + #749 "Missing
  instances" + a one-line `OFE.lean` proof fix): iris-lean has no `v4.37.0` release (its master is still on v4.36.0).
  Move the pin to the release once it is tagged. batteries (`18769424`) and Qq (`18f91fdf`) at `v4.37.0`, required
  directly in Perennial's `lakefile.toml` so that the root's version wins over iris's `v4.37.0-rc1`. In Perennial:
  the names v4.37.0 deprecates renamed (same statements), `GoStringOrderTest`'s axiom list gains
  `Classical.choice` (v4.37.0's `omega` proofs use it).
- **Here.** iris #749's frame instances (`frame_bigSepL_singleton`, `intoAnd_bigSepL_cons`) change what `iframe`
  does to a singleton or empty `[∗list]`; the proof scripts that relied on the old behaviour are fixed (STATUS,
  2026-12-15). The deprecated names are not yet renamed here (warnings; a mechanical pass, #95).

### `time`: `Duration.Seconds` is strictly above `sec` off whole seconds; `int64(math.Ceil(d.Seconds()))` exact (2026-12-10, #90 ruling (b); landed `4905c17aa`)

- **Limitation.** `time.Duration.Seconds.spec` gave `d.Seconds()` within a second of `sec = d / Second`, exact at whole
  seconds, so `ieee754.float64Trunc_ceil_seconds` gave only `sec ≤ int64(math.Ceil(d.Seconds())) ≤ ⌈d / 1e9⌉`: the
  lessor's `MinLeaseTTL` (`int64(math.Ceil(minTTL.Seconds()))`, `NewServer`) could not be shown to be the
  configuration's exact ceiling, which the promise ghost's `ttlK` reads (`lease.minTTLCfg`'s `mt`, ruling (a)).
- **Workaround here.** Ruling (a)'s `lease.minTTLCfg D mt cfg` ties `mt` to the configuration's own exact ceiling
  (`lease.minTTLSecsOf`), not yet to the lessor's float minimum.
- **Change.** Perennial `4905c17aa` (`exact-seconds-ceil`, on `lean`): `Duration.Seconds.spec`'s fourth conjunct (for
  `0 ≤ d < 2^53` not a whole number of seconds, `sec < d.Seconds()`) and `ieee754.float64Trunc_ceil_seconds_exact`
  (`FloatRound.lean`: the ceiling is `⌈d / 1e9⌉`). Pinned on `lease-promise-ghost/2026-12-10` (pg5); the translations
  unchanged (`etc/goose.py --check`). Here only `Proof/time/Duration__Seconds_ptr.lean` (its spec keeps the three
  conjuncts) drops the new one. Its use (the lessor's minimum is `mt` at `NewServer`) is ruling (b)'s step, not done.

### `time`: `Time.Sub`'s spec gives the wall-clock difference (2026-12-10, #90 stage B gap 2; landed `bca675385`)

- **Limitation.** `time.Time.Sub.spec` said nothing unless both times carry a monotonic reading, so `time.Until` of a
  time without one (`t.Sub(Now())`) had no result to reason about: `Lease.expired` could be true for a lease record
  without a monotonic reading whatever its wall clock (note r44 gap (b), r45 (5) of `notes/lease-stage-b.md`).
- **Workaround here (gone).** `lessor.Expired.spec`'s escape `⌜¬ xS3 ∨ e.hasMono = false⌝` (no seal for such a record).
- **Change.** Perennial `bca675385` (on `lean`): `Time.Sub.spec`'s wall branch, `d = Time.subWallOf t u` when not both
  carry a reading and both have nanoseconds below a second (Go's exact difference, saturated); `subWallOf_pos`,
  `wallDiff_pos_of_secOf`; with it `Time.Add.spec` and `addSec.spec` give the wall clock. Pinned (r51,
  `lease-s4lease-swap2-wip/2026-12-09`) at Perennial `lean` `76283fd2f`, which also brings goose's type-parameter naming
  (#722-#726: 8 projects' translations regenerated, binder names only) and `unicode`'s memory fix (#729).
  Its use (`time.Until.atomicSpec`'s no-mono post, `remainingAt`'s and `Lease.expired`'s `xWallT` facts, `Expired`'s
  narrowed escape) is written but not built: `notes/lease-stage-b.md` r51 (patch `tmp/s20-gap2.patch`).

### `time`: `startNano` is non-negative (2026-12-08, #90 stage B step 4; landed `61b3c582c`)

- **Limitation.** `time`'s package invariant gave only `∃ v, startNano ↦□ v`: nothing said `startNano ≥ 0` (Go's is
  `runtimeNano() − 1` with a positive reading), which `Lease.expired`'s bound form needs (`until_pos_lt`: a positive
  `Until` puts an earlier clock bound below `ext + startNano` only without wrap-around).
- **Workaround here (gone).** The hypothesis `0 ≤ startNano` of `until_pos_lt`, carried in `remainingLb`/
  `notExpiredLb` and the seals (coordinator-E #84 7517943460: no axiom).
- **Change.** Perennial `61b3c582c` (with `8bb9ad577`): `time.isInit` gains `∃ v mono, startNano ↦□ v ∗
  machineClockLbAny mono ∗ ⌜v + 1 = nanoOf mono⌝`; `time.isPkgInit_startNano` gives `machineClockLb mono` with the
  clock's instances, `time.nanoOf_pred_nonneg` gives `0 ≤ sint.Z v`. Pinned on `lease-s4lease/2026-12-08`;
  `Lease.Remaining`'s proof discharges the hypothesis with the two.

### reflect: specs of `Value.Cap`, `Value.Grow`, `MakeSlice` (2026-12-04, json-model)

- **Limitation.** The element dispatch's slice route calls `Value.Cap`, `Value.Grow` and `MakeSlice(t, 0, 0)`,
  which `reflect-new-set` modelled without specs.
- **Status.** Landed: Perennial `reflect-cap-grow` @ `ce844c5f4` (#8 7408849674): `reflect.Value.wp_Cap`,
  `wp_Grow`, `reflect.wp_MakeSlice`; the pin is `ce844c5f4` since json-model-lean (2026-12-04). `Value.Addr`:
  the open entry above.

### `reflect` cannot allocate or assign: `New`, `Zero`, `Value.Set`, slice growth (2026-12-04, #50, B3/T2)

- **Limitation.** Perennial's `reflect` model (the Go model overlay over `internal/reflectcore`, pin
  `c01dcf33b`) proves `ValueOf`/`Kind`/`IsNil`/`Elem`/`Interface`, but has no `reflect.New`, `Zero`,
  `Value.Set` or a way to grow a slice (`Append`/`MakeSlice`/`SetLen`), and `reflectcore`'s versions of
  them panic in a real Go build, so no difference test can run on them. A reflection-based decoder
  cannot allocate through a nil `**T`, nor append decoded elements to a `*[]*T` (an empty slice has no
  element to dispatch on): `models/json`'s `Unmarshal` into `**T` (B3, `Recover`) and `*[]*T` (T2,
  `isMemberBootstrapped`).
- **Workaround.** None taken: the generator workaround (`JSONModelUnmarshalPtr`) was rejected, so the
  model changes once (#50, 7404355989). `Recover` and `isMemberBootstrapped` wait on it.
- **Proposed change.** Model `reflect.New`, `Zero`, `Value.Set` and slice growth over `reflectcore`,
  general for any reflection-based decoder (not shaped by json): exactly Go's behaviour on the supported
  types, stuck (never a wrong value) outside them; Go tests against real `reflect`, a semantics
  witness, Lean specs and proofs, `/review-trusted`; land request on #8 (nobody lands it themselves).
  Then `models/json`'s `**T`/`*[]*T` dispatch on top of the pin bump. Decided in
  https://github.com/mit-pdos/etcd-grove/issues/50#issuecomment-7404355989 (on 7404346084, item 3).
- **Status.** Landed: Perennial `reflect-new-set`, merged into `lean` at `a399ff585` (2026-12-04); pinned since
  json-model-lean (`ce844c5f4`). Proved: `New`, `Zero`, `Value.Set` (identical `go.identByName` types), `Value.{Len,Index,SetLen}` on
  slices, the six reflectcore slice stubs; `Append`, `MakeSlice`, `Grow`, `Cap` modelled and difference-tested, no specs yet.


### No `^` (bitwise complement) on an untyped integer constant (landed `547c21084`, pin `grpc-pin-ucomp/2026-12-03`; found 2026-12-03, grpc-mem, helper mb)

- **Limitation.** Goose translates `^c` on an untyped constant as `GoUnOp GoComplement go.untypedInt #c`, and
  `PredeclaredSemantics` (`Golang/Defn/Predeclared.lean`) has `neg_untyped_int` and `pos_untyped_int` but no
  complement rule for `untypedInt`: the WP is stuck. grpc's `internal/mem.SimpleBufferPool.Get` rounds an
  allocation up to a page, `(size + goPageSize - 1) & ^(goPageSize - 1)`, so its allocation path (every `Get`
  that finds no pooled buffer large enough) cannot be proved, nor, through it, the default buffer pool's `Get`
  of `0` or of more than 1 MiB.
- **Workaround.** None in the semantics. `SimpleBufferPool__Get.spec` is stated and not proved; the specs that
  need it take it as a premise: `internal/mem.NewBinaryTieredBufferPool.spec` and `mem.NewBinaryTieredBufferPool.spec`
  (`fm ≤ -1 ∨ (fm ≤ fallbackMax ∧ SimpleBufferPool__Get.spec)`: the fallback serves no `Get` until it is proved;
  `mem`'s initializer uses `fm = -1`). No axiom.
- **Proposed change.** `complement_untyped_int (v : Int) : ⟦GoUnOp GoComplement go.untypedInt, #v⟧ ⤳ #(-v-1)`
  (Go's `^x` on an untyped constant is `-x-1`), beside `neg_untyped_int`.
- **Landed.** Perennial `547c21084` (`UntypedIntSemantics.complement_untyped_int`, exactly the proposed rule).
  Here (branch `grpc-memget/2026-12-03`, over the pin bump): `SimpleBufferPool.Get` proved
  (`Proof/google_golang_org/grpc/internal/mem/SimpleBufferPool__Get.lean`; the page mask `x & ^4095` is
  `x >>> 12 <<< 12`, a lemma by bits, no `bv_decide`), and `mem`'s initializer (`etc/gen-init.py`, its generated
  `InitLinked`) now applies `NewBinaryTieredBufferPool` at `fm = fallbackMax` with it, so the default pool it builds
  is a full `grpc.mem.isBufferPool` (the specs' premise `fm ≤ -1 ∨ ...` stays, statements unchanged). The
  initializer still drops that fact: `mem`'s package fact (`memInit`) says nothing of `defaultBufferPool` yet.

### fmt: `%02X` (width, upper-case hex) and a write spec for `*strings.Builder` (landed `a8bbc4845`, pin `grpc-pin-fmt/2026-12-03`; found grpc-s3)

- **Was missing.** grpc's `encodeGrpcMessage` (the server's `grpc-message` header) writes
  `fmt.Fprintf(&sb, "%%%02X", b)` into a `strings.Builder`. Perennial's `fmt` model has no width or
  upper-case `X` case, so `SprintfOut` falls to its `other` case, whose output is arbitrary. It also has
  no `fmt.writeSpec` for `*strings.Builder`, only for `bytes.Buffer`.
- **Workaround here (until the pin):** `encodeGrpcMessage` was left unproved (#81 group S). It sits on the server's
  error path (`writeEarlyAbort`, `WriteStatus`) and needs no trusted text in the meantime.
- **Proposed change (Perennial, fmt):** the verb `X` with a zero-padded width, which `x` already has
  without the width, and a `writeSpec` instance for `*strings.Builder`. Both are general.
- **Landed.** Perennial `66760ca41` (`strings.Builder.writeSpec`) and `a8bbc4845` (the model printer formats
  `%X`, `%0Nx`, `%0NX` of integers exactly; `SprintfOut.pct_02X_uint8`). Here (pin bump
  `grpc-pin-fmt/2026-12-03`): `encodeGrpcMessage` and `encodeGrpcMessageUnchecked` specified
  (`grpcHdr.grpcMsgEnc`, `HeaderFields.lean`) and proved over `Fprintf`'s, `DecodeRuneInString`'s and
  `strings.Builder`'s specs; unlinked, like the other header leaves.

### The process environment: `state.env`, `GetEnv`, `Crash.env`, `os.Getenv` over it (landed `3d7ac3016`, pin env80 2026-12-02; #80, #81 decision 7361614500)

- **Was missing.** No process environment in the semantics: `os.Getenv` was names-only, its spec the axiom
  `os.Getenv.wp_proof` (the `ETCD_VERIFY` clause over the opaque `etcdVerifyEnv`) and the second axiom
  `os.Getenv.wp_proofEnv` (`osEnvIs`, over the opaque `osEnvRaw`); grpc's `internal/binarylog` `init` (it reads
  `GRPC_BINARY_LOG_FILTER`) the trust-boundary axiom `initFuncsOk`.
- **Landed.** Perennial `3d7ac3016`: `state.env`, the step `GetEnv`, `Crash.env` (a restart keeps the
  environment), `goEnv`, `wp_GetEnv`, every adequacy theorem handing `goose_env = σ.env`. Here (pin bump
  env80): this repository's `syscall` mirrors Perennial's (`envGet` stub, `TrustedCode/syscall.lean`; `Getenv`'s Go
  model, `models/syscall/model.go`), `os.Getenv` translated from its body and proved (`Spec/os/Getenv.lean`:
  `goEnv key`); `EtcdVerifyOff` over `goEnv`; binarylog's `init` proved on the empty-filter path; the axioms and
  opaques above deleted. The statements state the environment per machine (`σ.env go!"ETCD_VERIFY" = go!""`,
  `σ.env go!"GRPC_BINARY_LOG_FILTER" = go!""`).
- **Left.** `GODEBUG` (`godebugFips140`, `internal/godebug`) still a global opaque (#81 Q3: to propose separately);
  `runtime_envs` (`Environ`) unrelated to `state.env` (sound, less precise): closed here on
  2026-12-24, prepared for Perennial, see "`syscall.Environ` over a primitive `envAt`".

### `context.WithValue` translated with its body; `reflectlite.rtype.Comparable` modelled (2026-12-02, #81; #24 option A)

- **`isParentCtx` done (pin `f7f22b5e0`, 2026-12-12).** Perennial `56232e2a4`: `context.WithCancel.wp_proofValBg` is a theorem now (Perennial's `wp_WithCancel_ctxBg`).

- **Limitation.** Perennial translated `context.WithValue` names-only (`context.toml`: `"!WithValue"`,
  `"!internal/reflectlite"` in `imports`), because its `reflectlite.TypeOf(key).Comparable()` was a
  names-only stub (`gomodel.Stuck`) of the `internal/reflectlite` model. Every `WithValue` call was stuck,
  and etcd-grove assumed `context.WithValue.wp_proofPtr` (`Net/Spec/context/WithValuePtr.lean`, pointer
  keys only). grpc's keys are named empty structs, which that axiom does not cover (#81 groups C and S).
- **Workaround here.** The interim axiom `context.WithValue.wp_proofPtr` (statement unchanged since #24).
- **Change** (Perennial branch `context-withvalue/2026-12-02`, head eb2ce8e04; reviewed with review-trusted and
  an independent reviewer of the model):
  - `rtype.Comparable` is Go model code in the reflectlite overlay (`goose/model/overlay/internal/reflectlite/
    type.go`, `isComparable`, over the existing reflectcore queries): func, map, slice → false; array → its
    element's; struct → all its fields' (blank fields included); every other kind → true; stuck on a
    `go.layoutModelled` type. Difftest against the real `reflect`, `context.WithValue`'s panic and run-time
    `==` (`goose/model/reflect/harness/diff/comparable_test.go`, incomparable cases included).
  - `internal.reflectlite.{isComparable,rtype.Comparable}.spec`: the result is `reflect.comparableN n T`
    (`Proof/internal/reflectcore/Base.lean`; `comparableN_pointer`: every pointer type is comparable).
  - `context.WithValue` translated; `context.WithValue.spec` (`Perennial/Spec/context/WithValue.lean`): for
    `parent key : GoInterfaceOk` and `comparableN n key.ty = some true`, it returns
    `interface.mkOk (ptr valueCtx.ty) #q` with `vctxField q ↦□ ok parent`, `key ↦□ ok key`, `val ↦□ v`,
    the premises of `ctxValue_valueCtx`.
  - `context.keyEqOk_of_ty_ne` (moved from `LibKeysChain.lean`'s `EtcdGrove.context.keyEqOk_of_ty_ne`) and
    `context.keyEqOk_of_go_eq` (two keys of one type whose `==` is equality of values) in
    `Perennial/Proof/context/CtxValue.lean`.
  - `context`'s initializer now initializes `internal/reflectlite` (its `initialize` proof and Link follow).
- **When the pin reaches it.**
  - `Net/Proof/context/WithValuePtr.lean`: the axiom becomes a theorem,
    `fun parent kt k v => context.wp_WithValue parent ⟨go.GoType.PointerType kt, #k⟩ v 1
    (reflect.comparableN_pointer 0 kt)` (checked against the branch:
    /shared/tmp/zeldovich-proving-3/grpc/wv/WithValuePtrCorollary.lean; it needs `[HasExt reflectExt]`).
    Update `etc/tcb-baseline.txt` and the collections listing it (gryff, craq, rpcdriver, swiftpaxos, epaxos).
  - `LibKeysChain.lean`'s `keyEqOk_of_ty_ne`: use Perennial's (`_root_.Perennial.context.keyEqOk_of_ty_ne`).
  - grpc's struct keys (#81 C, S): `context.wp_WithValue` with `comparableN` of the key's named empty struct
    type (by `simp [reflect.comparableN, ...]`), and `keyEqOk_of_go_eq` for lookups of the same key type.
  - The main tree's `context.WithValue.wp_proof` stays (its `Value` clause needs a statement change, for
    Upamanyu: 7345954635).
- **Not done (C of the plan).** `*valueCtx` over an `isContext` parent as an `isContext`, and `isParentCtx`
  widened to valueCtx chains over `Background()` (would retire `WithCancel.wp_proofValBg`): not started.
- **Status.** Landed: Perennial `eb2ce8e04` (its `lean`), pin bump on branch `pin-withvalue/2026-12-02`:
  `Net/Proof/context/WithValuePtr.lean`'s axiom is the theorem above (`[HasExt reflectExt]`, as are
  `net.http.Serve.wp_rpc`/`ListenAndServe.wp_rpc` that apply it); `LibKeysChain.lean`'s copy of
  `keyEqOk_of_ty_ne` deleted for Perennial's. `etc/link_exts.py`: a Link's own theorem named like an
  imported one (the etcdserver Link's `context.wp_WithValue`, its own `WithValue.wp_proof`) no longer takes
  the imported one's `[HasExt reflectExt]`. grpc's struct keys (above) are still to do.

### `strings.Builder.Grow` has no spec (2026-11-24, phase 7 S5)

- **Limitation.** Perennial translates `strings.Builder.Grow` and `grow` with their bodies but has no
  spec of them at the pin (nor of `internal/bytealg.MakeNoZero`'s trusted model, which `grow` calls).
  A general spec over `strings.ownBuilder l s` also needs the buffer's capacity `c` bounded
  (`grow` allocates `MakeNoZero(2*c + n)`, which overflows `int` for a large `c`), and
  `ownBuilder` does not say `c`.
- **Who needs it.** net/url's `unescape` (`var t strings.Builder; t.Grow(len(s) - 2*n)`), which the
  ServeMux's `PathUnescape` and `URL.EscapedPath` call (S5).
- **Workaround.** `Spec/strings/Builder__Grow.lean` states `Grow(n)` on a zero Builder, `n ≥ 0`
  (post `ownBuilder l []`), the case `unescape` needs; the Link takes it as a hypothesis `h_Grow`
  (`Net/Proof/net/http/Results.lean`, `section url`). No axiom, no `sorry`.
- **Proposed change.** In Perennial: a spec of `MakeNoZero` (its model: `make3` and the
  `fillArbitrary` loop) and of `Builder.Grow`, either on a zero Builder as here or over an
  `ownBuilder` that records the capacity (a bound `2*c + n < 2^63` as premise), with their proofs.
- **Status.** Landed: Perennial `52d62e83c` (pin bump `af4fd74b00`) has `strings.Builder.Grow.spec` over
  `ownBuilder l s` (premise `0 ≤ n ∧ len(s) + n < 2^61`) and its proof (`strings.Builder.wp_Grow`). The
  workaround is gone (2026-11-24, phase 7 S5 batch 7): `unescape` takes Perennial's spec (`ownBuilder_zero`
  for its zero Builder), `Spec/strings/Builder__Grow.lean` and the hypothesis `h_Grow` are deleted.

### Unary `+` (`GoUnOp GoPos`) has no semantics: `cmp.Compare` is stuck at `x > y` (2026-11-24, sortslice, claim #18)

- **Limitation.** goose translates Go's unary `+x` as `GoUnOp GoPos t` (`goose/glang/lean.go`), but no
  semantics rule steps it at any type: `Golang/Defn/Predeclared.lean` has `neg_untyped_int`, `neg_int`,
  `neg_int64`, ... and no `pos_*` (still so at Perennial `lean` `4074d4ac7`). A program that evaluates `+x`
  is stuck in the model. `cmp.Compare` (Go's `cmp/cmp.go`) returns `+1` for `x > y`, translated
  `Convert untypedInt int (GoUnOp GoPos untypedInt #1)`.
- **Needed by.** `mvcc.hashStorage.Store`, which (fork `a336e97f9`, `goose-lean-slicessort`) sorts with
  `slices.SortFunc(s.hashes, func(a, b KeyValueHash) int { return cmp.Compare(a.Revision, b.Revision) })`
  instead of `sort.Slice`. Its proof is complete over `cmp.Compare.spec` (at `int64`, `Spec/cmp/Compare.lean`,
  proved here). (It replaces the 2026-11-23 entry "`sort.Slice` is
  names-only": Upamanyu chose rewriting the call in the fork over a model of `reflectlite.Swapper`, #18;
  `slices.SortFunc` is translated and proved in Perennial, `slices.wp_SortFunc`. mvccrand's `genLease`
  kept `sort.Slice` and its `Spec/sort/Slice.lean` hypothesis until 2026-11-25, when it moved to `slices.Sort`
  with the `2^62` bound derived from the live lease ids, sortslice2.)
- **Workaround.** None: `Store` waited for the rule (the fork keeps the idiomatic `cmp.Compare`).
- **Proposed change.** Complete the `neg_*` scheme in `Predeclared.lean` with an identity `pos_*` beside each
  (`pos_untyped_int (v : Int) : ⟦GoUnOp GoPos go.untypedInt, #v⟧ ⤳ #v`, `pos_int`, ...: Go's `+x` is `0 + x`,
  which for integers and floats is `x`), with a semantics test (`func testUnaryPlus() bool`) and Go evidence;
  trusted, so `fix-semantics` with Upamanyu's sign-off (#18 issuecomment-7119669938). Then also `cmp.Compare`'s
  spec belongs in Perennial (`Spec/cmp/Compare.lean`, as `cmp.Less`'s), and the local one goes.
- **Status.** Landed: Perennial `b3f2fc485` (branch `unary-plus`, fix-semantics Case 50; approved by
  Upamanyu, #18). `cmp.Compare`'s spec stays here (coordinator-E: keep it with the fork's use).
### Goose drops the implicit conversion of a type-parameter value to an interface (2026-11-23, zap-z1, claim #40; landed: Perennial `6215ce3f2`/`13b0c562b`, in `c251bf25a`; workaround dropped 2026-11-23, branch `zap-z2`)

- **Limitation.** Where Go converts a value of a type parameter `T` to an interface implicitly (an
  argument, a result, an assignment), Goose emits no `Convert T <iface>`: zap's
  `internal/pool` (`pool.go`), `func (p *Pool[T]) Put(x T) { p.pool.Put(x) }`, is translated as
  `MethodResolve (*sync.Pool) "Put" ... (![T] "x")`, passing the raw `T` value where `sync.Pool.Put`
  takes an `any`; `New`'s closure `func() any { return fn() }` stores the raw result at type `any`.
  Instantiated at `T = *zapcore.CheckedEntry`, Perennial's `Pool.Put.impl` compares `x =⟨go.any⟩ nil`
  on a `Loc`, which has no step: the model is stuck where Go runs (incomplete, not unsound).
- **Who needs it.** `zapcore.CheckedEntry.Write.wp_proof` (its last step, `putCheckedEntry`, is
  `_cePool.Put(ce)`); any proof through a generic wrapper over an interface (zap's buffer and stack pools).
- **Workaround.** `CheckedEntry.Write` stays a trust-boundary axiom (its entry `zapcore.zapEntry` is now
  defined: not dirty, no hooks, no cores). zap-z1 had the rest of the proof (the entry's fields, the two
  empty range loops, `putCheckedEntry`, zapcore's package fact giving `_cePool` an `isPool` with `R :=
  False` through `pool.New`'s post, Perennial's `sync.Pool.wp_Put`) working up to that call.
- **Proposed change.** Goose: at an assignability conversion whose source type is a type parameter and
  whose target is an interface, emit `Convert T <iface>` (as for a non-generic `T`); `Convert` of a type
  parameter instantiated with a non-interface type is then `interface.mkOk T v`.
- **Landed.** Perennial `6215ce3f2` (`handleImplicitConversion` emits `Convert T <target>` for a type-parameter
  source) and `13b0c562b`, in `c251bf25a`. zap-z2 (2026-11-23) proves `zapcore.CheckedEntry.Write` over the
  translation (`pool.Pool[T].Put`'s `Convert T go.any`), with `pool.Pool[T].Get`/`Put` specified over a pool of
  pointers (`Spec/go_uber_org/zap/internal/pool/`; the conversion of a generic `T` steps only once `T`'s
  underlying type is known, so the specs take `T = *E`).

### `reflect.Value` held in a variable: its typed points-to is `sorry` (2026-10-22, k8s etcd3; landed: Perennial `3eae9cd1f`, PR #672, in the pin `078ceec6f`; workaround dropped 2026-11-23, branch `reflect-r0`)

- **Limitation.** `reflect` is names-only, and its axiomatized types' generated instances
  (`GeneratedProof/reflect.lean`: `Value_typed_pointsto`, `Value_into_val_typed`) are
  `sorry -- axiomatized type`. Any function that stores a `reflect.Value` in a variable (a
  parameter is one: Goose allocates it) needs them, so a proof of it rests on a `sorry`.
- **Needed by.** The k8s etcd3 store's `Delete` and `GuaranteedUpdate`: `v, _ :=
  conversion.EnforcePtr(out)` is passed to `conditionalDelete`, `deleteOnce`, `updateOnce`,
  `getCurrentState`, `stateFromEtcdResponse`, which make a fresh object with
  `reflect.New(v.Type()).Interface().(runtime.Object)` (`notes/k8s-etcd3-plan.md`, "What blocks
  where"). `Get` and `Create` do not use it.
- **Proposed.** An opaque `reflect.Value` with real instances (a translated struct whose fields
  are not modelled, or a hand-written typed points-to that only allows moving the value), plus
  specs of `Value.Addr`/`Type`/`Interface`/`Elem`/`Set` and `reflect.New` for pointer-to-struct
  values. Designed and reviewed on its own (Perennial's trusted base).
- **Workaround here** (the user's choice, 2026-10-22: axioms here now, a trusted model with proved
  reasoning principles later). `Proof/reflect/Values.lean`: the two instances as axioms of higher
  priority than the generated `sorry`s; opaque predicates relating a `Value` to a Go type and a
  location (`reflElem`, `reflPtr`, `reflType`) and `reflect.New`'s allocation (`reflNew`, with
  `reflNew_pointsto`); the specs of `reflect.New`, `Value.Addr`/`Type`/`Interface` and
  `conversion.EnforcePtr` as axioms (`Spec/reflect/`, `Spec/k8s_io/apimachinery/pkg/conversion/`).
  Go's `reflect` works on the runtime's representation (type descriptors, `unsafe.Pointer`,
  interfaces as two words), outside the semantics, so the model will be trusted, its principles
  proved from it.
- **Status.** Landed for the variable: Perennial translates `reflect.Value` as its struct (`typ_ *abi.Type`,
  `ptr`, `flag`), and the generated `Value_typed_pointsto`/`Value_into_val_typed` are real. The axioms
  `reflectM.value_intoVal_inj` and `reflectM.value_into_val_typed` and the high-priority instances of
  `Proof/reflect/Values.lean` are deleted (branch `reflect-r0`, etcd-grove #40 stage R0). The rest
  (the specs of `reflect.New`, `Value.*`, still axioms here) is stage R1 of #40, a trusted model of
  `reflect`'s `Value` primitives in Perennial.

### `reflect.Kind` is an axiomatized type: `v.Kind() != reflect.Slice` cannot step (2026-11-10, k8s 7e-2; landed: Perennial `3eae9cd1f`, in the pin `078ceec6f`; axiom retired 2026-11-23, branch `reflect-r0`)

- **Missing.** Perennial's `reflect` translation declares `Kind` (Go: `type Kind uint`) as an
  axiomatized type (`axiom Kind : Type`, `Kind.underlying` an axiom), so `GoOp GoEquals reflect.Kind.ty`
  has no semantics; the trusted `reflect.Value.Kind.spec` (this repository) returns `#(W64 23)`.
- **Needed by.** `store.GetList`'s `if err != nil || v.Kind() != reflect.Slice` (`store.go:780`).
- **Workaround here.** `store.GetList.wp_proof` takes the hypothesis `reflect.KindCompare.spec`
  (`Spec/reflect/KindCompare.lean`: `go.IsStrictlyComparable reflect.Kind.underlying w64`), a
  trust-boundary axiom since 2026-11-10 (`Proof/reflect/KindCompare.lean`, decided by etcd-grove-81
  after the review; Go test `TestKindIsUint`, `examples/k8s7e2attack/attack_test.go`). The change
  below would remove it.
- **Proposed change.** Translate `reflect.Kind` as `type Kind uint` (it is a plain named integer
  type), so its comparison is the translated one; or a reflect model fact stating the underlying.
- **Status.** Landed: Perennial translates `Kind` as `w64` with `Kind.underlying := go.uint` (reducible), so
  `reflect.KindCompare.wp_proof` is now a theorem (`uint`'s `go_eq_uint`); the axiom is retired (etcd-grove
  #40 stage R0).

### `strings.NewReplacer` and `Replacer` not translated (2026-11-21, prove-k8s4; landed 2026-11-21, Perennial `60800ea5e`, in the pin since the ncfupd bump)

- **Missing.** Perennial's `strings` translated neither `NewReplacer` nor `Replacer`'s definition (its `once
  sync.Once` and `r replacer` fields: `strings.toml` imported neither `sync` nor `io`).
- **Needed by.** k8s `fields`' `valueEscaper = strings.NewReplacer(...)` (`fields.opaqueInitsOk`).
- **Change.** `strings.toml` translates `NewReplacer` and imports `sync` and `io` (as Go's `strings` does);
  `strings.NewReplacer.spec` (an even number of strings: a new `Replacer` holding a copy, `strings.ownReplacer`)
  proved; `strings.initialize'.wp_proof` takes io's and sync's init specs. On Perennial `lean` as `60800ea5e`;
  pinned with the ncfupd bump (`2ca9ce4d1d`). (Briefly pinned as a cherry-pick, `b3f7173f8`, since lean's
  commits in between need etcd-grove changes of their own).

### Goose: a struct field (or type argument) of type `rune` fails to translate (2026-11-20, prove-b64clock; landed 2026-11-21, Perennial `1a1bb0633`, `ef31258ab`, `c8e356cb1`; pin bumped 2026-11-21)

- **Missing.** go/types names `int32`'s alias `rune` (`types.Typ[types.Rune]`: `Kind() == Int32`,
  `Name() == "rune"`), and Goose's three tables keyed on `Basic.Name()` list only `"int32"`:
  `goose/types.go` `basicLeanType` ("Unknown basic type rune"), `goose/proofgen/types.go` `toLeanType`
  (`log.Fatalf("unknown basic type rune")`) and `goose/util/autotypes.go` `typeTranslatability.check`
  (so `translate_types` axiomatizes every struct with a `rune` field). `byte` (`uint8`'s alias) is listed.
- **Needed by.** `encoding/base64`'s `Encoding` (`padChar rune`): the package's initializer and
  `EncodeToString`, proved on branch `prove-b64clock/2026-11-20` (retires `StdEncoding_init`,
  `RawURLEncoding_init` and base64's `opaqueInitsOk`), need the struct translated. The fix also
  translates k8s `fields.UnescapedRune` and an `encoding/json` type that are axiomatized today (their
  regenerated files are on that branch; nothing proved reads them).
- **Workaround here.** None: the branch's `Code/encoding/base64.lean` and `GeneratedProof/` were generated
  with the patched translator (`etc/goose.py --project k8s-apiserver --perennial <clone>`); it builds
  against the pinned Perennial (no Lean file changes), but `etc/goose.py --check` fails until the pin
  has the fix, so the branch waits for it.
- **Proposed.** Add `"rune"` to the `int32` case of the three tables (3 lines). A commit is ready, not
  pushed: branch `goose-rune-fields` (`1a1bb0633`, on Perennial `c44b74871`) of the clone
  `/shared/tmp/b64clock/perennial`. A goose test (a struct with a `rune` field in `testdata`) would
  go with it. **Status.** Landed on Perennial's `lean` as `c8e356cb1` (the fix `1a1bb0633`, `fmt.readRune`
  regenerated, a goose unit test `runeStruct`/`useRuneStruct`); the pin moved to it on branch
  `pin/perennial-int-2026-11-21`, with `prove-b64clock` merged.

### `fmt`'s models that call the arguments' formatting methods, `%p`, and `Errorf`'s `%w`: what retires this repository's `fmt` axioms (2026-11-20, prove-reflectfmt)

- **Limitation.** Perennial's models of `Sprintf`, `Printf` and `Errorf` (`Perennial/TrustedCode/fmt.lean`) never
  call an argument's method, so their specs admit only `fmt.ArgsWf` arguments (predeclared basic types, methodless
  named integers and strings); `Errorf` is `errors.New(format)` (no formatting, no `%w`); `%p` and `%0Nx` give
  arbitrary output; `Sscanf` has no model. Go's `fmt` itself cannot be translated (reflection on every argument,
  `sync.Pool`, float formatting).
- **Needed by.** The eight `fmt` axioms left here after prove-reflectfmt (2026-11-20): `fmt.Errorf`, `fmt.ErrorfPlain`,
  `fmt.Printf`, `fmt.SprintfArgs` (arguments whose `Error()`/`String()` `fmt` calls: `fmt.argsOk`),
  `fmt.SprintfClientPtr` (`%p` of a pointer), `fmt.SprintfWalName` (`%016x`), `fmt.Sscanf` (`%d`),
  `fmt.SscanfWalName` (`%016x-%016x.wal`). Also the proofs over the model outside its faithful domain
  (`fmt.ErrorfErrs`, `fmt.ErrorfStrs`, `fmt.ErrorfWrap`, client-go's `wp_Errorf_setArgs`), whose faithfulness is
  argued in their headers, not checked.
- **Proposed (general, not shaped by one caller; one Perennial branch, three steps).**
  1. *Formatting methods.* The models' per-argument step (`formatArg`) does what `printArg`/`handleMethods` do on a
     non-`%T`/`%p` verb, for the cases a spec admits: for a method verb (`v s x X q`, not `#v`) an argument whose
     dynamic type has `Error() string` (and no `Format`) gets its `Error()` called, else one with `String() string`
     (and no `Format`, no `Error`) its `String()`, the result formatted as a string (exactly for `%s`/`%v`,
     arbitrary otherwise); any other non-basic argument stays outside the spec. The specs' premise becomes this
     repository's directive-aware `fmt.argsOk mv format xs` (`Spec/fmt/Errorf.lean`: `fmt.fmtDirectives`,
     `fmt.argOkAt`, `fmt.stringMethodSpec`), moved to Perennial with its tests (`examples/premisefix/fmtarg`, the
     three fmt-soundness attacks), and the posts keep `SprintfOut` with the method results as `StrArgValue`s.
     Retires `fmt.SprintfArgs`, `fmt.Printf` and, with step 3, `fmt.Errorf`.
  2. *`%p`.* `formatArg` at `p` of a pointer, func, map, chan or unsafe pointer returns an arbitrary string without
     reading memory (Go's `printArg` does `%p` first, `fmt/print.go:686-693`); the premise admits such an argument
     under `p` only (`fmt.SprintfClientArgOkAt`'s rule, for any pointer type). Retires `fmt.SprintfClientPtr`, and
     bbolt's `(*Options).String` (the 2026-11-17 entry below).
  3. *`Errorf`.* The model formats as `Sprintf` does, then returns `errors.New(s)` when no directive's verb is `w`
     (Go's `case 0`, `fmt/errors.go`), else a fresh `*fmt.wrapError`/`*fmt.wrapErrors` holding the `%w` arguments
     (translated: both are plain structs with `Error`/`Unwrap`); the spec says which. Retires `fmt.ErrorfPlain` (its
     post is the no-`w` case) and lets `fmt.ErrorfWrap`/`fmt.ErrorfErrs` rest on a faithful model.
  Together with the `%0Nx` and `Sscanf` proposals (the 2026-11-13 entry "`Sprintf`'s `%0Nx`, `Sscanf`'s `%0Nx`"),
  every `fmt` axiom here goes.
- **Workaround here.** The axioms, each narrowed to the calls etcd makes; prove-reflectfmt (2026-11-20) retired
  `fmt.SprintfNamed` and `fmt.SprintfID` (their calls are within Perennial's `fmt.wp_Sprintf` since `ArgWf` admits
  methodless named integers and strings, or within `fmt.SprintfArgs`) and fixed `fmt.SprintfClientPtr`'s premise
  (`notes/axiom-review/sprintfclientptr.md`).
- **Status.** Landed in Perennial `79517dbdf` (fmtmodel, 2026-11-20; the pin reaches it with this branch):
  steps 1-3 as proposed, the premise `fmt.argsOk`/`fmt.argOkAt` moved to Perennial (`Perennial/Proof/fmt/Args.lean`),
  `Errorf`'s post `fmt.errorfErr` (which error, by the `%w` directives), the model's Go and its differential tests
  in `goose/model/fmt/`; reviewed adversarially (two findings fixed before landing:
  `notes/axiom-review/errorf-setargs.md`). Here it retired `fmt.Errorf`, `fmt.ErrorfPlain`, `fmt.Printf`,
  `fmt.SprintfArgs`, `fmt.SprintfClientPtr`, and re-proved `fmt.ErrorfErrs`, `fmt.ErrorfWrap`, `fmt.ErrorfLeaf` from it.
  The model is stuck on reflection into slices and maps, so `fmt.ErrorfStrs`, `cache.wp_Errorf_setArgs` (proved
  over the old model until now) and the slice calls (`fmt.ErrorfSlice`, `fmt.SprintfSlice`) are axioms; and
  `fmt.ErrorfWrap`'s description conjunct rests on `rpctypes.errDesc_wrapError`. Left: `%0Nx` and `Sscanf`
  (the 2026-11-13 entry): `fmt.SprintfWalName`, `fmt.Sscanf`, `fmt.SscanfWalName`.

### `WithCancel` over any `isContext` parent keeps the parent's Done proposition (landed 2026-11-15, Perennial `cbccb8321`, `2d8857406`, `e9e6351d9`; pin bumped 2026-11-15)

- **Was missing.** `wp_WithCancel_any` gave the child of a general `isContext` parent (a `*valueCtx`
  over a `*cancelCtx`, a `*timerCtx`, a wrapper whose `parentCancelCtx` succeeds) the Done
  proposition `True`, so an observer of the child's closed Done channel learned nothing of why it
  closed (k8s 7f-5a: `wc.ctx = WithCancel(WithRequireLeader(ctx))`).
- **Landed in Perennial** (`docs/design/context-withcancel-parent-done.md`, tier 3: proofs and
  proved specs only). `isContext` states two more things: `"#HParentCC"`'s `*cancelCtx` comes as
  `isCancelCtxOf p γp Pp` with `□ (□ Pp -∗ s.PDone)`, and `"#HErrDone"` gives `□ s.PDone` once the
  context is done. New `wp_WithCancel_ctx` (the child at `s.PDone ∨ PDone'`),
  `wp_propagateCancel_ctx`, `childCancelSpec_mono`; `wp_WithCancel_any` and
  `wp_propagateCancel_any` keep their statements. The design doc's audit of this repository's
  axioms producing `isContext` (transfers over delegating wrappers, Done proposition `True`,
  existential descriptors) found none made false.
- **Pin bump fallout.** `SrvCtxWeak.lean`'s `srvCtxWeak_of_isContext` proves the two new clauses
  (from `srvCtxWeak`'s `#HErrDone`/`#HParentCC`), and one intro pattern in
  `cancellableContext__Err.lean`; no statement changed, trust base unchanged. 7f-5a-P's step 6
  (`createWatchChan`) can now produce the child's description from `wp_WithCancel_ctx`.

### `Context.Value` at keys other than `&cancelCtxKey`; goose's multi-type type-switch case (landed 2026-11-08, Perennial `f137bdd8a` and `ddc0f0acc`; pin bumped 2026-11-08)

- **Was missing.** (1) Perennial's `context` specs gave `Value` only at `&cancelCtxKey`, and
  `WithCancel`'s posts dropped the new context's read-only parent field, so no proof could follow
  `value(c.Context, key)` (sweep repairs 1 B2-F1; k8s 7f P-RL1). (2) goose translated a type-switch
  case `case T1, ..., Tn:` testing `T1` twice and never `Tn` (`typeSwitchStmt`'s `getCond(i)` over
  `c.List[1:]`), unsound when the case body panics; found writing (1).
- **Landed in Perennial.** `f137bdd8a` (fix-semantics Case 35, signed off by the user): `getCond(i +
  1)`, the semantics test `testTypeSwitchLastType`, the unittest `multiTypeSwitchLast`; only
  `context.value` and goose's unittest re-translated (no translation in this repository has a
  multi-type case: the pin bump's `etc/goose.py` changed no file). `ddc0f0acc`
  (`docs/design/context-value.md`): `Proof/context/CtxValue.lean`, `ctxValue x k R` (`x.Value(k)`
  and `context.value(x, k)` return a result in `R`), `wp_value`, `ctxValue_Value`, the laws
  `ctxValue_{background,todo,cancel,timer,valueCtx,other}` (L2/L3 for a key that is not a `*int`,
  `notIntPtrKey`), and `ctxValueFrom parent ctx'` in the posts of `WithCancel.spec`,
  `wp_WithCancel_any`, `wp_WithCancel_Background`, `WithDeadlineCause`/`WithDeadline`/`WithTimeout`
  and the `*_Background` deadline results.
- **Here.** The pin bump adapted nine destructuring patterns (the posts' new trailing conjunct);
  no statement changed. B2/B2b (the axioms `context.ValueStartTime`/`ValueKeepAlive`) use it next.

### Package initialization: a monotone package map; `os`'s initializers translated (landed 2026-11-03 to 2026-11-04; used here 2026-11-07)

- **Was missing.** (1) Perennial's `wp_initialize'` theorems returned an arbitrary package map, so a
  proof here could not keep "this package is initialized" across another initializer: the
  trust-boundary axiom `initLb_of_spec` (`Proof/runtime/PkgInitExt.lean`, D19e). (2) `os`'s
  initializer was untranslated: the axioms `os.opaqueInitsOk` (26 variable initializers),
  `os.initFuncsOk` (`init.0`) and `os.Stderr_init`, which every closed result through raft rests on.
- **Landed in Perennial.** `1aab4c42b`/`46e5bb5df`: `ownInitializing`'s map is a monotone ghost
  map, `initLb_of_initSpec` (any proof keeping `ownInitializing g` keeps its lower bound). The
  goose and standard-library work for `os`: `11ac2f242` (`internal/oserror`, `io/fs`'s variables),
  `37313e9d3`/`a2a531d4d`/`8b6fcecf7` (unnamed struct types, fix-semantics Case 30;
  `sync.OnceFunc`/`OnceValue`), `e109f7928`/`350766064` (an imported package's constant emitted
  as its value, Case 32: `runtime.GOOS` is `"linux"`, so `os` does not import `runtime`),
  `def87774c` (Case 33, the user's decisions: `syscall`'s `init.0`, the RLIMIT_NOFILE raise, a
  trusted no-op, `exec` being outside the model; `runtime_envs`/`runtime_args` an arbitrary
  `[]string`; `Stdin`/`Stdout`'s initializers trusted no-ops, the variables left unallocated, so
  code using them has no proof; `Stderr`'s allocates the variable with a fresh pointer that is not
  a `File`, because raft's logger stores `os.Stderr`).
- **Used here (2026-11-07, branch `os-init-lean`).** `initLb_of_spec` is a theorem
  (`etc/gen-init.py`: `initLb_of_initSpec`). This repository translates its own `os`, `syscall`,
  `io/fs` (project bboltfs, `os=` for every project), so Perennial's `os` work is mirrored in the
  local configurations rather than imported: `Code/{os,syscall,io/fs}.toml` translate the same
  initializers (and every type, `translate_types`), two new local packages `internal/poll` and
  `internal/syscall/unix` (Perennial's import Perennial's `syscall`, which must not share a closure
  with this repository's), the same trusted models in `TrustedCode/{os,syscall}.lean` (with their
  specs, `Proof/{os,syscall}/Models.lean`), and `etc/gen-init.py` steps for the five initializers.
  Gone: `os.opaqueInitsOk`, `os.initFuncsOk`, `os.Stderr_init`, `syscall.opaqueInitsOk`,
  `syscall.initFuncsOk`, `io.fs.opaqueInitsOk`. After the branch's review: `Stderr`'s model stores
  a `GoPrealloc` address (in `(0, maxAddr)`, no cell; not `Alloc #()`, whose cell a store could
  overwrite, nor `maxAddr + 1`, which a program walking addresses could tell from Go's), and
  `arbitraryStrings` may return `nil` or `[]string{}` (Perennial `69236efdb`).
- **Still open.** `syscall.Errno.Error` is still trusted (`Code/syscall.toml`; an arbitrary
  string): its body (`errors[e]`, else `"errno " + strconv.Itoa(int(e))`, Go 1.27.3) is now
  translatable, but its spec (`errno_stringMethodSpec`, `errnoErrOk`) then needs `isPkgInit syscall`
  for the `errors` table, which reaches bbolt's five `errnoErrOk` users and `os`'s `ErrorOk`/
  `OpenFile`.

### `time.isTicker` is forgeable by a struct copy (2026-11-03, branch `ticker-followups`)

- **Limitation.** Perennial's `isTicker t ch γ` (`Perennial/Proof/time/Base.lean`) is `C ↦□ ch ∗
  initTicker ↦□ true ∗ bag`, with no unforgeability token like `isTimer`'s `newTimerMade`. A copy
  `u := new(time.Ticker); *u = *t` meets it (both fields are read through `t`'s persistent
  points-tos and written into `u`), and the proved `Ticker.Reset` spec says `u.Reset(d)` returns,
  while Go fails: measured with go1.27.3, "fatal error: unlock of unlocked lock" (the runtime's timer
  state after the `Ticker` header is not copied). `u.Stop()` returned in the same experiment, but
  also runs the runtime's `stopTimer` on memory that is not a timer.
- **Needed by.** Nothing here copies a ticker; every client gets its ticker from `NewTicker`
  (`serverWatchStream.sendLoop`, `streamWriter.run`, `syncWatchersLoop`, `newRaftNode`, the auth
  token keeper, kvdurable's and kvreconf's replicas). The concern is the spec's soundness as a
  library spec.
- **Here.** Nothing: since 2026-11-03 this repository's own ticker axioms are gone (their `Reset`
  admitted a forged `v.C = t.C`, false of Go, `notes/decisions.md`, "The ticker where it is made")
  and the clients use Perennial's specs (proved from its trusted models until `432c32f28`, its
  axioms since).
- **Proposal.** An opaque `newTickerMade t` in `isTicker`, given only by `NewTicker`'s spec, as
  `newTimerMade` for timers.
- **Status.** Landed on Perennial's `lean` as `432c32f28`, design A: the trusted models of
  `NewTicker`, `Ticker.Stop` and `Ticker.Reset` removed, the three made axioms, and `isTicker`
  holding the runtime timer's `newTimerMade` (a copy has none). In the pin since 2026-11-04 (the bump
  to `4c8617a9e`, branch `pin-4c8617a9e`); nothing here needed a change for it.

### The thread and receipt bounds as instances (2026-11-01, bounds plan B1; landed `6e3ca6ca3`)

- **Limitation.** A proof needing `threadBound GF` or `receiptBound GF` small took the bound as a
  premise, restated by every spec up to the adequacy theorem (46 Spec files for the thread bound,
  the `threadBound`/`receiptBound` chain in 20; `notes/bounds-plan.md`).
- **Change.** `Perennial/ProgramLogic/Bounds.lean`: the `Prop`-valued classes `ThreadBoundLe GF k`
  and `ReceiptBoundLe GF k`, with `le`/`le_of`/`lt_of`/`weaken` and `of_eq` for the adequacy
  theorem (an example in `ThreadTokensTest.lean`; the proof reference's thread-token section).
  Nothing trusted. Landed as Perennial `6e3ca6ca3`; the pin moved to it on 2026-11-01.
- **Follow-up, `pow_succ`** (branch `bound-classes-pow`): an instance at `2 ^ e` gives one at
  `2 ^ (e + 1)` by instance search, so each spec states its own power of two.
- **Use here.** B1: each spec's section takes the instance at the bound its proof needs, the specs
  drop the premises, and each closed result builds its instances from its adequacy choice.

### `fmt.Sprintf`: `%x` of an integer, and named integer types (2026-10-31)

- **Missing (at the pin `6da88b280`).** `fmt.wp_Sprintf` admitted arguments of predeclared basic
  types only (`fmt.ArgsWf`), and its `SprintfOut` left `%x` arbitrary: concurrency's
  `Sprintf("%s%x", pfx, s.Lease())` (a `LeaseID`, `type LeaseID int64` without methods) needed a
  trust-boundary axiom here, `fmt.SprintfNamed.wp_proof` (`Spec/fmt/SprintfNamed.lean`), whose
  output was arbitrary from the `%x` on.
- **Landed** (2026-10-31) in the pin `d62b13ac1`: `21b7311b5` (`%x` of an integer,
  `SprintfOut.hex`), `a4e2fb9e6` and `d62b13ac1` (a named integer type without formatting methods
  formatted as its underlying integer, through `TypeAssertUnderlying2`: `fmt.IsIntArgType`,
  `fmt.NoFmtMethods`, `SprintfOut.str_x_named_int64`). The axiom stays (still true, now with a
  determined output); dropping it needs `fmt.NoFmtMethods` of `LeaseID`'s type, from a
  `go.MethodSetIs` fact (`notes/STATUS.md`, "Perennial pin `d62b13ac1`").

### An interface embedding interfaces is an exact type set (2026-10-27, DaemonSet plan phase 3, gap C8)

- **Missing (at the pin).** Goose writes an interface that embeds interfaces with the embedded
  ones as type terms (`TypeElem [TypeTerm Object.ty]`), and `typeSetContains` reads a type term
  as that exact type: an assertion of a concrete type to such an interface panics in the
  semantics where Go's succeeds. The model API server's `copyObject`
  (`o.DeepCopyObject().(object)`, `object` embedding `runtime.Object` and `metav1.Object`) is a
  `sorry` (`notes/k8s-apimodel-goose.md`).
- **Landed** (in the pin since `6b58510f9`: `8ef540a62`, `d30f71f36`, an interface written as all its
  methods, method sets emitted). `copyObject` proved (2026-10-28, pin `ad74ee4f6`): `DeepCopyObject`'s
  spec per type and each pointer type's membership in `object` by `go_type_set`.

### Goose: a promoted method of a generic struct, through a pointer (2026-10-26, client-go survey C2)

- **Missing.** For a generic struct `S[T]` with an embedded field, the pointer receiver's unfolding
  of a promoted method (`ptr_M_unfold` in `S.TypeAssumptions`, `goose/lean_types.go:338`) names the
  struct as `ctx.glangType(t.Obj(), t)`, the generic type without its type argument
  (`StructFieldRef delayingType.ty ...`, ill-typed); the value receiver's case uses `ty`.
- **Needed by.** client-go's workqueue (`delayingType[T]`, `rateLimitingType[T]`,
  `TypedBucketRateLimiter[T]`): every call through `TypedRateLimitingInterface[T]` (the DaemonSet
  controller's `Get`, `Done`, `AddRateLimited`) resolves through these unfolds.
- **Workaround here.** The promoted methods excluded in `Code/k8s_io/client_go/util/workqueue.toml`
  (no `MethodUnfold` for them); their specs are hypotheses of the work queue's results that reach
  them (2026-10-27, `notes/k8s-clientgo-goose.md`, "What C2 leaves unlinked").
- **Proposed.** `glang.VerbatimExpr(ty)` for the struct there (one line; tried in a scratch copy of
  the pinned translator: workqueue's translation then elaborates, nothing else changes), with a
  Goose test of a generic struct embedding an interface.
- **Landed** (2026-10-28) in the pin `ad74ee4f6` (`21c6ea377`, `02109a551`: the unfolding names the
  instantiated struct; Case 18 of `fix-semantics`). The exclusions in `workqueue.toml` are gone and
  the 14 promoted methods proved (each the embedded queue's): the work queue's `Link.lean` has no
  pending hypotheses.

### Goose: a deferred call drops its variadic argument (2026-10-27, client-go workqueue)

- **Missing.** `deferStmt` (`goose/goose.go:2128`) calls the deferred function `$f` with
  `$a0 .. $a(n-1)` for the call's `n` syntactic arguments, but `callExprPrelude` binds the
  arguments as the callee's parameters: for a variadic callee, the variadic slice is one more name
  (`$a1`, `slice.nil` when no variadic argument is passed). So `defer
  utilruntime.HandleCrashWithLogger(logger)` (`HandleCrashWithLogger(logger, handlers ...)`)
  becomes `$f $a0`, a partial application: the deferred function never runs. (With variadic
  arguments passed, presumably the converse: more names applied than bound.)
- **Soundness.** The model is not Go's: a deferred variadic call does nothing in it, so a proof says
  nothing about that call's effects (a trust-base bug, not a missing feature).
- **Needed by.** client-go's workqueue: `delayingType.waitingLoop` (`defer
  utilruntime.HandleCrashWithLogger(logger)`) and `Typed.updateUnfinishedWorkLoop`
  (`HandleCrashWithContext`); client-go's informers: `processorListener.pop` and `run`
  (`HandleCrashWithLogger`, one `sorry`, `ListenerDefs.lean`'s `deferred_HandleCrashWithLogger`).
- **Workaround here.** None: `delayingType.waitingLoop`'s proof leaves its two returns (where the
  deferred call runs) `sorry` (gap G-defer-variadic) rather than prove the model's no-op.
- **Proposed.** In `deferStmt`, apply `$f` to the names the prelude binds (the callee signature's
  parameter count for a variadic call); a Goose test of `defer f(x)` with `f(x int, ys ...int)`.
- **Landed** (2026-10-28) in the pin `ad74ee4f6` (`87c564ff5`, Case 20 of `fix-semantics`: `defer` and
  `go` pass a call's arguments by parameter, the variadic slice included). The `sorry`s are gone:
  `waitingLoop`'s two returns and `cache.deferred_HandleCrashWithLogger` (the listeners' `pop` and
  `run` take `HandleCrashWithLogger`'s boundary spec, as `waitingLoop` does).

### Goose rejects a store of `*new(T)` (2026-10-28, merge of `lean` into `k8s-daemonset-proof`)

- **Limitation.** Goose at `edcadb1e5` refuses `(*q)[0] = *new(T)` (client-go's
  `util/workqueue/queue.go`, `queue[T].Pop`): its check R4 (`docs/design/unsafe-memory.md`,
  `modelcheck.Assign`) flags a copy of a `T` between two memory places, which gc does not copy by
  value when they partially overlap. `*new(T)` is a fresh allocation: it overlaps nothing, so the
  statement is safe and the semantics' by-value copy is exact.
- **Needed by.** The work queue's `Typed.Get` (every worker's `processNextWorkItem`); `queue.Pop`
  was translated and proved before the bump (`queue__Pop.lean`).
- **Workaround here.** `queue[T].Pop` translated names only (`!queue[T].Pop` in
  `Code/k8s_io/client_go/util/workqueue.toml`); its spec a named hypothesis in the work queue's
  `Link.lean`; no axiom. (Goose's `trusted` applies to functions and variables, not methods.)
- **Proposed change.** In `modelcheck.Assign`, treat a dereference of a fresh allocation
  (`*new(T)`, and a composite literal's address) as a value, not a memory place.
- **Landed** (2026-10-28) in the pin `ad74ee4f6` (`a56246e8a`: a place whose base is a fresh object is
  not reported). `queue[T].Pop` is translated again, its proof restored (`queue__Pop.lean`).

### Goose: an excluded method keeps its unfold; a method set in the receiver's type-parameter names (2026-10-28)

Two bugs of the method sets Goose emits since Perennial `8ef540a62` (pin `6b58510f9`), found
translating client-go's `util/workqueue` (nothing on `lean` translates it, so `lean`'s build does
not see them). Each makes the generated `Code/k8s_io/client_go/util/workqueue.lean` fail to
elaborate:

- **An excluded declared method.** With `!queue[T].Pop` in the package's `translate` list (the
  workaround above), Goose emits no `queue.Pop.impl` but still lists `Pop` in the pointer type's
  method set with `ptr_Pop_unfold : MethodUnfold ... (queue.Pop.impl T)`: an unknown constant. A
  names-only function gets no `impl` and no unfold; an excluded method should get the same (or an
  `axiom` impl, as an axiomatized declaration does).
- **The type parameter's name.** `type Typed[t comparable] struct {...}` with methods on
  `*Typed[T]` (`queue.go`): `ptr_method_set : ∀ (t : go.GoType), go.MethodSetIs (go.GoType.PointerType
  (Typed.ty t)) [(go!"Add", some (Signature [T] ...)), ...]` binds `t` but writes the signatures
  with the methods' receiver parameter `T`: unknown identifier. The signatures must be substituted
  into the type declaration's parameter names (Go lets each method rename them).
- **Workaround here.** None that keeps the pinned translation (`etc/goose.py --check`): the
  committed `workqueue.lean` is patched by hand (an `axiom queue.Pop.impl`, `T` renamed `t` in
  `Typed`'s method set) until a Goose fix lands and the pin moves. **Blocks the merge into
  `lean`**: CI's `goose.py --check` rejects the patched file.
- **Proposed change.** Both in Goose's method-set emission (`goose/`): skip a method the filter
  does not translate (or emit its axiom), and rename the receiver's type parameters to the type's.
- **Landed** (2026-10-28) in the pin `ad74ee4f6` (`e549a845a`: a method's filter name is `T.m`;
  `ad74ee4f6`: a generic type's method set in its own type parameters). The hand patch of
  `Code/k8s_io/client_go/util/workqueue.lean` is gone; `etc/goose.py --check` passes.

### GooseLang: extensions outside Perennial, named in the syntax (2026-10-27, branch `worktree-durable-kv`)

- **Missing.** An extension's operations were positions in the program's list of extensions
  (`ExtsOp exts`), so the trusted model of a Go function implemented with one needed
  `[ElemExt E]` (data: the position), which goose had to add to the generated `Assumptions` of
  the package and of every importer, from a closed table of extension packages in goose
  (`extMapping`), with prelude imports under `Perennial.`: a project could not define an
  extension of its own.
- **Needed by.** The durable-state extension `durableExt` (`GooseLang/Ext/Durable/`, the Go
  package `examples/lib/durable`) and `examples/raft/kvfile`.
- **Workaround here.** None (goose treats `examples/lib/durable` as any package); until the pin
  reached the change, the extension's Lean modules built only against it, so the branch waited.
- **The change.** Perennial branch `ext-names` (`6fa3a85cc`..`25bd32450`, off `lean` `edcadb1e5`; every
  module builds, goose's tests pass): `GooseExt` has a `name` (the Go package's path) and no
  type of operations; an operation is named by two strings, `ExternalOp ext op e` (stepping
  with the program's first extension named `ext`, by its step of `op`), an opaque value by the
  extension's name and its encoding (`ExtCode`, `extVal E v`); `ElemExt E` and `HasExt E` are propositions (closing off a program proves them by
  `rfl`); goose knows nothing of extensions (its table, the binders and the extension preludes
  are gone). It supersedes branch `goose-ext-flag` (goose's `-ext`, the first attempt).
- **Status.** Landed on Perennial's `lean` as `25bd32450` (2026-10-28), after the trusted-base
  review (verdict OK; its adversarial pass found that Grove's stutter made an unknown operation
  name safe instead of stuck, fixed in `25bd32450`: only Grove's operations, `groveOps`,
  stutter). In the pin since 2026-10-28 (the bump from `edcadb1e5`; no translation but
  `examples/raft/kvfile`'s changed).
### Goose: range over a function (`iter.Seq`/`iter.Seq2`)

- **Missing.** Goose rejects `for k, v := range f` when `f` is a function (`[unsupported]: range
  over func(...) (only integers, maps, slices, channels and arrays are supported)`). The iterator
  functions themselves, closures calling `yield`, already translate.
- **Needed by.** The k8s etcd3 store's `GetList` (`store.go:825`, over `pagedChunks` or
  `streamChunks`): every list. Blocks `notes/k8s-etcd3-plan.md`'s phase 5. The standard library
  increasingly returns iterators (`maps.Keys`, `slices.All`, ...).
- **Workaround here.** `store.GetList` names-only (survey branch's `etcd3.toml`); alternatives: a
  Goose fork of k8s.io/apiserver rewriting the loop, or a trusted model.
- **Proposed.** Desugar the loop as Go's compiler does: call the iterator with a closure for the
  body that returns `false` on `break`, and records a `return` (with its values) or a labelled
  `break`/`continue` in flags checked after the call; plus the runtime check that `yield` is not
  called after it returned `false` (Go panics).
- **Landed.** Perennial `caa9d07ee` (2026-10-26), after uniform function results (`2b17d5f09`);
  reached by the pin `edcadb1e5` (2026-10-27). (2026-10-31) `store.GetList` translated with it
  (`notes/k8s-etcd3-plan.md`, stage 7a).

### The type set of an interface with an embedded interface

- **Limitation.** `typeSetTermContains t (TypeTerm t')` is `t = t'`
  (`Golang/Defn/Interface.lean`), and Goose translates an embedded interface (`type Serializer
  interface { Encoder; Decoder }`) as `TypeElem [TypeTerm Encoder.ty]`. Go's type set of a term
  that is an interface is that interface's type set, so in the model no concrete type is in
  `Serializer`'s (or `Codec`'s) type set: a type assertion to such an interface panics where Go
  succeeds (the model is less defined, so proofs stay sound, but such an assertion cannot be
  verified).
- **Needed by.** Nothing yet (found 2026-10-23 while converting the driver's codec to
  `runtime.Codec`; conversions and method calls do not consult type sets).
- **Proposed fix.** In `typeSetTermContains`, a term whose underlying type is an interface
  contributes that interface's type set (`typeSetContains t t'`); a semantics change, through
  Perennial's `fix-semantics` workflow.
- **Landed.** Perennial `8ef540a62` (pin `6b58510f9`, 2026-10-27): goose writes an interface type as all
  its methods, embedded interfaces included, and emits every named type's method sets, so
  `go_type_set` decides such memberships (k8setcd3's `objTyOk` with `runtime.Unstructured`).

### Translation: `strconv.ParseUint`, `time.Ticker` and `Time.After`

- **Was missing.** Perennial translated nothing of `strconv` and none of `time.NewTicker`,
  `Ticker.Stop`, `Time.After`.
- **Needed by.** etcd's simple token provider (`server/auth/simple_token.go`):
  `isValidSimpleToken` parses a token's raft index with `strconv.ParseUint`; the TTL keeper's `run`
  ticks with a `time.Ticker` and compares with `Time.After`.
- **Landed.** Perennial `13a60f492` (2026-10-24, branch `time-ticker`: `NewTicker`, `Ticker.Stop`,
  `Ticker.Reset` trusted models, a ticker's channel a bag of arbitrary times; `Time.After`
  translated, returning some `bool`) and `c022dbe42` (2026-10-25, branch `strconv-parse`:
  `strconv.ParseUint` for bases 2 to 36, over the pure model `internal.strconv.parseUint`; three
  trusted models: `stringslite.Clone`, `internal/strconv.lower`, six constant tables' no-op
  initializers). The pin moved to `24bef275e` (the auth plan's S5c); `strconv`'s initializer is
  Perennial's (raft's local `strconv.opaqueInitsOk` axiom gone), and `isValidSimpleToken` is proved
  (`tokenSimple_isValid`). Left: `FormatUint`, `Itoa`, `ParseInt`, `FormatInt`, base 0.

### Specs: `sort.SearchStrings`, `sort.Strings`

- **Was missing.** A spec of `sort.SearchStrings(a, x)` (the least index whose string is not below
  `x`, on a sorted slice) and of `sort.Strings` (Perennial translated `sort.Search` and the pdqsort,
  not these two wrappers).
- **Needed by.** `auth.hasRootRole` (`sort.SearchStrings(u.Roles, rootRole)`), the root-role
  shortcut of every permission check and of `IsAdminPermitted`; `UserGrantRole` (`sort.Strings`).
- **Landed.** Perennial `beb785eaf` (2026-10-24, branch `sort-strings`): both translated and proved
  (`sort.wp_SearchStrings` over `ListSorted go.GoStringLe`, `sort.wp_Strings` a sorted
  permutation), `cmp.Less` at `string`. The pin moved to it (the auth plan's S4b), `hasRootRole`
  is translated and proved (`Proof/go_etcd_io/etcd/server/v3/auth/hasRootRole.lean`), and S3's
  axiom is gone. `UserGrantRole` still is not proved: it appends to the message `UnsafeGetUser`
  returned, which the read contract gives read-only (`notes/decisions.md`, "S4b of the auth plan").

### Specs: `context.WithTimeout`/`WithDeadline` of `Background()`

- **Missing.** A spec of `context.WithTimeout(parent, d)` (and `WithDeadline`,
  `WithDeadlineCause`) whose parent is `context.Background()` (or `TODO()`): Perennial's
  `context.WithTimeout.spec` takes `isContext parent`, which `Background()`'s value is not (its
  `Done()` is `nil`). `WithCancel` has the counterpart (`wp_WithCancel_Background`,
  `WithCancelGen.lean`), and the pieces of the deadline case are there too (`wp_background_Deadline`,
  `wp_propagateCancel_background`, `isContext_timerCtx_of`).
- **Needed by.** The pattern of client/v3's documentation, `ctx, cancel :=
  context.WithTimeout(context.Background(), timeout)` around each call: the examples' call sites
  since 2026-10-23 (`notes/client-timeouts-plan.md`, D-T2, D-T3) and the server's read loop
  (`sendReadIndex`, the request path's unit 4a).
- **Workaround here.** The trust-boundary axiom `context.WithTimeoutBackground.wp_proof`
  (`Spec/context/WithTimeoutBackground.lean`: an `isContext` of some descriptor and a callable
  `cancel`), in the `read`, `server` and every etcd example's collection; the examples use it
  through `client.wp_WithTimeout_bg` (`Proof/go_etcd_io/etcd/client/v3/TimeoutCtx.lean`).
- **Proposed change.** `wp_WithTimeout_Background` and `wp_WithDeadline_Background` (the
  `Background()` parent of `WithDeadlineCause`'s proof, as `wp_WithCancel_Background` is of
  `WithCancel`'s), with the descriptor they give (`Deadline := some d`, `PDone := True`, fresh
  Done names). Then the axiom here becomes a theorem (one axiom fewer in the baseline and in
  those collections: the plan's T3).
- **Status.** Landed: Perennial `c25bef57e` (branch `with-timeout-background` off `lean`
  `d761e15b2`, 2026-10-23: `wp_WithDeadlineCause_Background_of`, `wp_WithDeadline_Background_of`,
  `wp_WithTimeout_Background_of` in `Proof/context/WithDeadlineBackground.lean`, exposed in
  `Results.lean`; `propagateCancel`'s spec takes any child for a `Background()` parent,
  `wp_propagateCancel_background_any`); the pin moved to it and the axiom here is the theorem
  `context.WithTimeoutBackground.wp_proof` over `wp_WithTimeout_Background` (one axiom fewer in
  the baseline and in the `read`, `server` and every etcd example's collection).

### Std, PostLifting: generic lemmas the client, the cache and the examples each proved a copy of

- **Missing.** Facts about Perennial's and Lean's own definitions, proved in several places here
  (`notes/dedup-plan.md`, C1-C4 and D): a points-to at `q` as two halves and back, with agreement
  (twelve copies by value type: `ptsto_w64_halves`, `loc_halves`, `chan_split`, ...), half a
  points-to fractional (`half_pointsto_fractional_loc`/`_chan`); `N.@x` disjoint from `N.@y` and
  `N.@z` (the `*_mask` lemmas); setting the first entry of a `replicate` padding (five copies);
  one more function of a `foldl (fun o g => g o)` (`opFold_take_succ`, `stmOptsFold_take_succ`,
  `cfgApply_take_succ`); indexing and prefix facts Lean core lacks (`zip_get_snd`,
  `getElem?_snoc_cases`, `prefix_drop_cons`, the `crl_*_mid` three, `flatten_getElem?`, ...);
  `GoStringLt` on cons cells (`client/v3/PrefixRange.lean`).
- **Needed by.** `Proof/go_etcd_io/etcd/{client,cache}/v3/`, `examples/{linkvtxn,lintest}`.
- **Workaround here.** None now (the local copies stayed until the pin moved).
- **Proposed change.** Perennial branch `dedup-lemmas` (`f97c83add`, off the pin `537c426e0`;
  worktree `/shared/perennial-dd`): `typedPointsto_half_split`/`_half_combine`/`_half_fractional`
  (`Golang/Theory/PostLifting.lean`), `mask_ndot_ne2` (`Std/Namespaces.lean`), the list lemmas
  (`Std/List.lean`, sections `list_index`, `subslice_take`, `join_same_len_index`),
  `goStringLt_cons_iff`/`_nil_cons`/`_not_nil` (`Golang/Defn/String.lean`). Theorems only.
  Then, here: each copy deleted and its uses pointed at Perennial's (the `_take_succ` three stay
  one-liners over `foldl_apply_take_succ`: `opFold` and its kin are in specs' statements).
- **Status.** Landed 2026-10-22: Perennial `lean` `f97c83add`, the pin since; the local copies are
  deleted (etcd-grove branch `dedup-pin`), their uses pointed at Perennial's (the server's
  `mask_ndot_ne2` at `nroot` and the three `_take_succ` one-liners over Perennial's; raft's
  `ptsto_halves` too). Found 2026-10-22.

### Proof idioms: a synchronous SPSC channel, a thread-token join, a ghost update at a fork

Three of the watch client's local workarounds (D25, `notes/decisions.md`, "S1c's findings" and
"R4's findings"; `notes/status-history.md`, "watch-resume"), proposed as general idioms.

- **Missing.** (1) Perennial's SPSC idiom (`Idioms/Spsc.lean`) does not tie its pending channel
  states to the sides' tokens, so the holder of both tokens of an unbuffered channel cannot show
  that nothing is in flight (Go's synchronous handoff). (2) Its `WaitGroup` join idiom
  (`sync.join`) bounds the `Add`s since the last `Wait` (`num_added < 2^31 - 1`), not the
  goroutines running. (3) `wp_fork_tok`'s premise is a plain wand: no ghost update (no invariant
  opened) at the fork step, which is not atomic (`Fork` may stutter).
- **Needed by.** The watch client's reconnection: `respc` and every substream's `recvc` (`run`'s
  epoch switch and a substream's restart need `sent = recv`); `waitCancelSubstreams`' local wait
  group (one `Add(1)` per resuming substream, F4); its goroutines' inner `go` statement, which
  refills a lent slot at the fork.
- **Workaround here (until the pin moves).** `Proof/go_etcd_io/etcd/client/v3/SyncSpsc.lean` (a
  copy of `Spsc.lean` with pending flags); `InvWcJoin.lean`'s local join (`wcjAdder`, `wcjDone`,
  `wcjDoneB`, `wp_wcj_Add`/`Done`/`Wait`) and its copy of `wp_fork_tok`, `wp_fork_tok_upd`.
- **Proposed change.** Perennial branch `idioms` (off `lean` `a39a3d14c`), one commit each:
  `3c3e83e2c` `Idioms/SyncSpsc.lean` (`isSspsc`, `sspscProducer`/`sspscConsumer`, `sspsc_sync`,
  the `recvAu`/`sendAu`/`closeAu` lemmas and `wp_sspsc_receive`/`send`/`close`); `9e52da638`
  `wp_fork_tok_upd` in `GooseLang/Lifting.lean` (`wp_fork_tok` derived from it, statement
  unchanged); `537c426e0` `Proof/sync/WaitGroupTokJoin.lean`, `sync.tokJoin` (`ownAdder`,
  `ownDone`, `WaitGroup.wp_Add`/`wp_Done`/`wp_Wait`, the counter backed by thread tokens; a slot's
  token lendable, `lend_acc`/`unlend_acc`, under a client's lending law `lendLaw N L`). New
  definitions and theorems only; no existing statement changes. Reviewed (`trusted-delta.py`: no
  tier 0-2 trust change), recorded with `etc/land.sh mark-reviewed`.
- **Status.** Landed 2026-10-22: Perennial `lean` `537c426e0` (`3c3e83e2c`, `9e52da638`,
  `537c426e0`), the pin since; the local copies are deleted (etcd-grove branch `perennial-idioms`).

### Small gaps met by rafthttp's stream writer (stage 5b, 2026-10-23)

- **Missing.** (1) A typed points-to's halves: `typedPointsto l v (own 1) ⊣⊢ half ∗ half` is
  proved only in an example (`goose/testdata/examples/channel/etcd_session/Base.lean`,
  `pointsto_halves`), not the library. (2) `len(ch)` of a channel: `wp_auto` does not unfold
  `functions go.len [chan]` (`FuncUnfold`'s `len_chan`) to `Channel.Len`, so `chan.wp_Len` applies
  only after `wp_func_call; wp_call`. (3) `make([]T, n)` of a large concrete `n` (rafthttp's 1 MiB
  `msgAppV2BufSize`): `wp_slice_make2`'s postcondition names `List.replicate n zero`, which the kernel
  unfolds when a proof frames it (a deterministic timeout); a spec with the contents abstracted
  (`∃ zs, sl ↦* zs ∗ ⌜zs.length = n⌝`) avoids it.
- **Needed by.** `streamWriter.close` (the writer's fields split between its goroutine and its
  lock), `streamWriter.closeUnlocked` (`len(cw.msgc)`), `newMsgAppV2Encoder` (its buffer).
- **Workaround here.** `rafthttp/Writer.lean`'s `typedPointsto_halves` and
  `typedPointsto_combine_halves`; `wp_func_call; wp_call` before `wp_Len`;
  `newMsgAppV2Encoder.lean`'s `wp_make_bytes_abs`.
- **Proposed change.** (1) The halves lemma in `Golang/Theory/PostLifting.lean`; (2) `len_chan`'s
  unfolding in `wp_auto`'s simp set; (3) `wp_slice_make2_abs`/`make3_abs` beside the existing specs.
  Not yet proposed.
- (2026-10-23, rafthttp stage 5c) **A non-blocking send on a bag channel** (`select` with a
  `default`): the bag idiom (`Idioms/Bag.lean`) has the blocking send only. Workaround:
  `rafthttp/Reader.lean`'s `bag_nonblocking_send_au` (`bag_send_au` without the waiting case).
  Proposed change: the lemma beside `bag_send_au`. Not yet proposed.
- (2026-10-24, rafthttp stage 6d) **`wp_apply` aborts silently inside a `wp_join` case**: in
  `raftNode.start`'s loop, `wp_apply HSend $$ [...]` of the transport's `Send` (an interface method,
  its spec a hypothesis whose precondition now holds the loop's `E.S`) throws "unknown free
  variable" (visible with `+noauto`) and, without `+noauto`, an abort that leaves the case's goal
  admitted with no error: the module builds with a `sorry` only `#print axioms` and
  `etc/tcb-report.py` see. Workaround here: `wp_bind` the call and `iapply` the hypothesis
  (`raftNode__start.lean`). Proposed change: find the escaping free variable (probably the case's
  generalized context) and make `wp_apply` report it as an error. Not yet proposed.
- (2026-10-24, rafthttp stage 6f) **An axiomatized type's `sorry` instances shadow its `TypeRepr`**:
  for a type Goose cannot translate (`net/http`'s `Request`, `Response`) the generated proof has
  `X_typed_pointsto`/`X_into_val_typed` as `sorry -- axiomatized type`, and instance search takes
  `TypeRepr X.underlying X` from them (`IntoValTyped.type_repr`) although the translation's
  `X.TypeAssumptions.type_repr` gives it: a field reference (`StructFieldRef`, `req.Header`)
  then reaches the `sorry` (`etc/tcb-report.py`), with no load or store of the whole value.
  Workaround here: `Proof/net/http/Boundary.lean`'s `Request_typeRepr`,
  `Request_underlying_typeRepr` (and `Response`'s), high-priority instances from the type
  assumptions. Proposed change: Goose emits no `IntoValTyped` instance for an axiomatized type
  (or one of low priority), so its `TypeRepr` comes from the type assumptions. Not yet proposed.
### `wp_apply`'s frame list can admit a goal silently

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `481915e00` (etcd-grove#93), regression test `t_frameBullet`.

- **Missing.** In `mvcc.restoreChunk.wp_proof` (2026-10-23), `wp_apply (wp_spsc_send …) $$
  [$Hsp $Hprod HP]` followed by a bullet for `HP`'s subgoal elaborated with no error, but the
  rest of the enclosing bullet never ran and the theorem got a `sorryAx` (found only through
  "declaration uses `sorry`", located by printing the `sorryAx` terms' source names). Framing a
  prepared hypothesis (`$HP'`) instead proved it.
- **A second instance** (2026-10-23, `schema.authBackend.GetUser.wp_proof`, the auth plan's S1):
  `wp_apply (hRU l rt R Held D) $$ [$Htxf $Hrtx $HD] as HR` at the *deferred* `tx.RUnlock()` call
  (the goal `WP ((RUnlock #() ;; oldf #()) ;; #u) {{Φ}}` after `wp_with_defer`'s body returned),
  `hRU` a Lean spec whose instance names `D`, a variable introduced after the defer by an earlier
  `wp_apply ... as ⟨%D, ...⟩`: no error at the line, the rest of the proof runs on nothing, and the
  theorem ends with "unsolved goals" showing the goal as it was before the call. `wp_apply_core`
  of the same term fails with "unknown free variable" (`_fvar...`), while `have h := hRU l rt R
  Held D` elaborates, and `wp_apply` of the same shape worked for `hRL` two calls earlier (before
  `D` existed). Workaround: `wp_bind` the call, then `iapply (hRU ...) $$ [Hpkg Htxf Hrtx HD]`,
  prove the precondition goal by `iframe`, `inext`, `iintro HR`.
- **A third instance** (2026-10-26, `heap.up.wp_proof`/`heap.down.wp_proof`): `wp_apply HSwap $$
  %ys %p %jv [HR] as HR`, `HSwap` an Iris hypothesis (the `heap.Interface`'s `Swap` triple), after a
  `cases b` on a Boolean an earlier `wp_apply HLess ... as %b HR` introduced: no error, the
  following tactics "never executed", and only "declaration uses `sorry`"; `wp_apply_core` of the
  same reports "unknown free variable". The same `wp_apply` of `HLess` before the `cases` worked.
- **Workaround here.** Prepare the hypothesis with `ihave` and frame it with `$`; check every new
  proof for the "declaration uses `sorry`" warning; at a deferred call, `wp_bind` and `iapply`.
- **Proposed change.** Not designed: a minimal reproduction first, then make the tactic report
  the error instead of admitting.

### Std, String: the successor string and the order's facts

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `4f800c6a0` (etcd-grove#93): `go.goStringLt_succ_iff`, `go.goStringLe_trans/antisymm/total`, `go.goStringLe_iff_not_lt`, `go.goStringLt_append_left_iff`, ... in `Theory/String.lean`; the same-named copies (`auth/PermTree`, `mvcc/BucketRange`, mvccfull's and txnwork's `inRange`/`StoreLemmas`/`RangeRefine`, k8s `RefineList`, `RModel`) deleted. The differently named ones (`mvcc/InvWatchGroup`'s `strLt_succ_le`, `adt`'s `strLt_append`, ...) remain.

- **Missing.** Lemmas about `GoStringLt`/`GoStringLe` beyond the four in
  `Perennial/Golang/Theory/String.lean`: that `k ++ "\x00"` is the immediate successor of `k`
  (`GoStringLt k b → k ++ "\x00" = b ∨ GoStringLt (k ++ "\x00") b`, so `k < b ↔ k ++ "\x00" ≤ b`
  and `k < key ++ "\x00" ↔ k ≤ key`), that a string is below its proper extensions, that `""` is
  the least string, and `GoStringLe`'s transitivity/antisymmetry/totality.
- **Needed by.** etcd's point interval `[k, k ++ "\x00")` (the watchable store's watchers on a
  key, the auth store's point permissions and `checkKeyPoint`): `mvcc/InvWatchGroup.lean`
  (`strLt_succ_le`, `succ_ne_empty`, `ivlCmp_point_iff`), `adt/Contains.lean` (the same three,
  restated so that `auth` does not import `mvcc`), `auth/PermTree.lean` (`goStringLt_succ_iff`),
  `adt/Model.lean` (`strLt_append`), the B-tree's and the cache's `goStringLe_*`.
- **Workaround here.** The copies above.
- **Proposed change.** The lemmas in `Perennial/Golang/Theory/String.lean`, with `GoStringLe`'s
  order instance; the copies here then go.

### Sequential specs of an `RWMutex` no one else can reach

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `9089d0ccf`: `sync.wp_RWMutex_{RLock,RUnlock,Lock,Unlock}_owned` over `sync.rwMutexZero/R1/W`; `mvcc/PlainRWMutex.lean` deleted.

- **Missing.** Perennial's `RWMutex` specs need the lock allocated (`isRWMutex`/`ownRWMutex`,
  `init_RWMutex`); code that locks a mutex of an object not yet shared (etcd's `restoreIntoIndex`
  on the index it is rebuilding, `restore` on `s.revMu` inside `NewStore`) has no spec.
- **Workaround here.** `Proof/go_etcd_io/etcd/server/v3/storage/mvcc/PlainRWMutex.lean`:
  `plain.wp_RLock`/`wp_RUnlock`/`wp_Lock`/`wp_Unlock` on owned memory (values `rwZero`, `rwR1`,
  `rwW`), and `plain.wp_Mutex_Lock`/`wp_Mutex_Unlock` for the trusted spin lock, proved over
  Perennial's translation (no assumption).
- **Proposed change.** The same lemmas in Perennial's `Proof/sync` (for `Mutex` and `RWMutex`),
  stated for any number of nested readers if needed; not yet designed.

### `wp_apply` of a hypothesis fails as "unsolved goals" at the proof's `by`

- **Missing.** In `mvcc.store.restore.wp_proof` (2026-10-23), `wp_apply Hru $$ [$Htok]` (an
  Iris hypothesis, the read transaction's `RUnlock` triple from `keyReadLocked`) failed with
  "unsolved goals" reported at the theorem's `:= by`, the goal shown being the call, and the
  tactics after it never ran (a `fail` after it did not fire). The same call is applied this way
  in `storeTxnRead__End.lean`.
- **Workaround here.** `wp_bind` the call, then `iapply Hru $$ [Htok]`, `iexact Htok`, `inext`,
  `iintro`.
- **Proposed change.** Not designed: a minimal reproduction first; the tactic should report
  where and why it fails.

### An `RWMutex`'s reader slots are leaked by readers that hold them for life

- **Missing** (2026-10-26, D22 J0). `RWMutex.RLock` takes a reader token (`ownRLockToken`), of which
  a lock has `actualMaxReaders` (`2^30 - 1`, `ownRWMutex`'s `Hmax`). A goroutine or an object that
  takes a token for its whole life and is then abandoned (not joined) leaks it in the proof, while
  in Go only the readers inside `RLock`..`RUnlock` at one time count. etcd's server repeats this
  once per received snapshot: `applySnapshot`'s `RemoveAllPeers` stops each peer without joining
  its two `Process` goroutines (`peer.go:173-205`, `:314-333`), which hold a slot of the server's
  `lgMu` each (`startPeer.lean`'s `HR7`/`HR8`), and the new `UberApplier` takes a slot of the auth
  store's `enabledMu` that the old one never gives back. So any finite stock runs out after enough
  snapshots, and an unbounded number of snapshots cannot be verified.
- **Needed by.** D22's second-snapshot loop (`notes/snapshot-sj-plan.md`, "J0 decisions", gap 5;
  stages J8b and L3).
- **Workaround here.** None that is free. Until the change lands, J8a states `srvSnapApplied` with
  the slots it can return and the stock threaded from `NewServer` (`NewServer` drops the rest of
  `NewAuthStore`'s `actualMaxReaders` slots and `lgMu`'s today: J1b keeps them), and J8b closes the
  loop only if the stock suffices; the fallback is a named premise bounding the snapshots a member
  applies in a run, for the user's approval.
- **Proposed change.** `RLock` paid by a thread token (`GooseLang/Threads.lean`) when
  `threadBound ≤ actualMaxReaders`: every reader is a live thread, so the readers at one time are
  bounded by the threads, which is the real reason Go's counter does not overflow. A reader token
  then need not be held between critical sections. Not yet designed; general (any program whose
  goroutines read-lock a long-lived `RWMutex`), not shaped by this proof.
- **Landed** (2026-10-26, Perennial `3c64ae292`, branch `rlock-thread-token`): `Perennial/Proof/ThreadPool.lean`
  (`threadPool.isThreadPool N γ R`: at least `threadBound - 1` copies of `R`, a thread token swapped for
  a copy, `borrow`/`borrow_lc`/`giveBack`) and `Perennial/Proof/sync/RWMutexThreads.lean`
  (`init_RWMutex_threadPool`: every reader token in a pool, premise `threadBound GF ≤ 2^30`). Additive,
  no trusted-base change. Limitation: one thread token borrows one copy at a time, so a thread holding
  two thread-paid read locks at once pays the second with a stock token. The pin bump is still to do
  (with J8b).

### `strconv.NumError`'s `Error()` has no spec

- **Missing.** Perennial specifies `strconv.ParseUint`'s errors as fresh `*NumError`s
  (`strconv.numErrorOf`) but not `(*NumError).Error` (`"strconv." + Func + ": parsing " +
  Quote(Num) + ": " + Err.Error()`, through `strconv.Quote`), so a caller that must show the error
  prints (`http.errStrOk`, `zap.Error`'s callers) cannot. Found 2026-10-26 when trying
  `types.IDFromString` (`strconv.ParseUint(s, 16, 64)`): its proof would need a new axiom for
  `NumError.Error` in place of the one it discharges, so it stays an axiom.
- **Workaround here.** None: `types.IDFromString.wp_proof` stays a trust-boundary axiom. Its success
  case is provable over `ParseUint.spec` (a pure lemma that `parseUint (types.idStr x) 16 64 = .ok
  x`, by induction on `types.hexNatF`'s fuel with `parseDigits_append_ok`).
- **Proposed change.** A spec of `(*NumError).Error` (returns some string; or the string, with a
  spec of `Quote`) in Perennial's `Proof/strconv`.

### `errors.Is`/`errors.As` at non-pointer targets and for leaves

- **Missing.** Perennial's `errors.Is.spec` takes a `nil` or pointer target, and its
  `errors.As.spec` allows any result. Four axioms here are specializations it does not cover
  (2026-10-26 survey): `errors.IsDeadlineExceeded` and `errors.IsCtxErr` (the target
  `context.DeadlineExceeded`, an empty struct), `errors.IsStatusErr` (an `EtcdError` value
  target), `errors.AsLeaf` (`As` of an `errors.New` error against a type whose set excludes
  `*errorString` returns `false`).
- **Workaround here.** The four stay trust-boundary axioms (`Proof/errors/`).
- **Proposed change.** `errors.Is.spec` for a comparable non-pointer target (Go's `Is` compares
  with `==` first, which does not panic for a comparable target type), and an `errors.As` spec that
  says `false` for a leaf error not in the target's type set; then the four are proved here.
- **Status (2026-11-14).** Drafted, pending user review: Perennial branch `errors-facts` (off `lean` at the pin `ddc0f0acc`, pushed, not landed), `601b7fb5d` (`errors.Is.spec` at any
  `ComparableTarget`: a target whose type's `==` is the equality of plain values, `ComparableErr`; an empty
  struct or a value struct of comparable fields should qualify, not checked). The `As` false-for-a-leaf case is
  not drafted.

### `go.NotInterface go.uint64`

- **Missing.** Perennial's `PostLifting.lean` has `go.NotInterface` instances for composite types
  (arrays, pointers, slices, maps, untyped) but none for the basic integer types, so
  `MethodResolve` on a named type over `uint64` (`types.ID`'s `String`) does not step.
- **Workaround here.** Local instances (`InvStart.lean`, `apply/BackendLemmas2.lean`,
  `EtcdServer__sendMergedSnap.lean`, `SnapTakeProof.lean` (D22 J4b)), each `⟨by unfold go.uint64;
  trivial⟩`; and `go.NotInterface go.string` in the trace checker's `TraceRead.lean` (layer C,
  2026-11-09: `Role.String()` on the constant `Leader`).
- **Proposed change.** Instances for the basic types (`uint64`, `int64`, `string`, `bool`, ...) in
  `PostLifting.lean`, beside the composite ones.
- **Also met (2026-11-19, k8s-authz batch 1): `go.NotInterface go.int`.** A method call on a named
  type over `int` (`authorizer.Decision`, `type Decision int`: `d.String()`) is stuck without it.
  Workaround: the local instance `b1_notInterface_int` (`⟨trivial⟩`,
  `Proof/k8s_io/apiserver/pkg/authorization/authorizer/PtrMethodsB1.lean`). The proposed change
  covers it (`int` among the basic types).

### `wp_apply` of a hypothesis triple with no binders in its post drops the continuation

- **Done (pin `f7f22b5e0`, 2026-12-12).** Already fixed by Perennial #680; regression test `t_noBinderPost` in `481915e00` (etcd-grove#93).

- **Found** (2026-10-29, U8 v2 step 4, `newLogWithSize` over the boot bundle,
  `notes/u8v2/step4-boot-newLogWithSize.patch`): `wp_apply H $$ [$HR]`, with `H` a hypothesis
  triple whose postcondition binds nothing (`{{ P }} e {{ RET v; Q }}`), silently loses the
  continuation: the goal after it is not the rest of the program.
- **Workaround here.** `wp_apply_raw H $$ [$HR]; inext; iintro HR`.
- **Proposed change.** `wp_apply` handles a post with no binders like one with binders
  (investigate where the continuation is dropped; a regression test with such a hypothesis).

### `word` on fully concrete goals fails the kernel's check

- **Found** (2026-10-29, same proof): `word` closes a goal with no variables (concrete `w64`
  arithmetic) at elaboration, but the proof term fails the kernel's check.
- **Workaround here.** `rfl` or `simp` on those goals.
- **Proposed change.** Find which `word` step produces the ill-typed term on closed goals (or
  have `word` try `decide`/`rfl` first on them); add a test.

### gokv's `trusted_proph` has a trusted model but no spec, and no translation in Perennial

- **Found** (2026-10-30, kvreconf-final, the atomic `Cluster.Read`): Perennial has the trusted
  model of `github.com/mit-pdos/gokv/trusted_proph`
  (`Perennial/TrustedCode/github_com/mit_pdos/gokv/trusted_proph.lean`: `NewProph`,
  `ResolveBytes := ResolveProph p (Convert []byte→string b)`), but no Goose translation of the
  package and no spec of `ResolveBytes`.
- **Workaround here.** The kvreconf project translates the package (`etc/goose.py`,
  `Code/github_com/mit_pdos/gokv/trusted_proph.toml`, both functions trusted;
  `TrustedCode/github_com/mit_pdos/gokv/trusted_proph.lean` re-exports Perennial's model), and the
  spec is proved here from `wp_bytes_to_string` and `wp_resolve_proph`
  (`Spec/github_com/mit_pdos/gokv/trusted_proph/ResolveBytes.lean`,
  `Proof/.../trusted_proph/ResolveBytes.lean`):
  `{proph p pvs ∗ sl ↦*{dq} s} ResolveBytes(p, sl) {∃ pvs', ⌜pvs = #s :: pvs'⌝ ∗ proph p pvs' ∗ sl ↦*{dq} s}`.
- **Proposed change.** Translate `trusted_proph` in Perennial (as `primitive`, a `.toml` with the
  two trusted functions), and add this spec and its proof (`Perennial/Spec/.../trusted_proph/`,
  `Perennial/Proof/.../trusted_proph/`, with a `Link`), as for `primitive`'s
  `ProphId.ResolveU64`. Then this repository drops its translation and its copy of the spec.

## `WithCancel`'s `Value` delegates to its parent (2026-10-28, M2)

Perennial's `context.WithCancel` spec gives `isContext` of the child, whose `Value` is specified only
for `cancelCtxKey`. etcd's server reads `ctx.Value(TraceKey{})` (`traceutil.EnsureTrace`) on the
auto-compactor's context, `WithCancel(Background())`; proving that it carries no trace needs: for a
key other than `cancelCtxKey`, the child's `Value(k)` is the parent's (Go's `cancelCtx.Value`,
`value(c.Context, key)`). General (every derived context: `WithCancel`, `WithTimeout`,
`WithDeadline`). Meanwhile: a local lemma over Perennial's context, justified in
`notes/m2-plan.md` (the compactor's freeze repair).

## `aupd_post_mono`: an atomic update is antitone in its atomic postcondition (2026-10-29)

`atomic_update Eo Ei α β Φ ⊢ atomic_update Eo Ei α β' Φ` when `β' x y ⊢ β x y`: the committer
supplies more. It is a fact of Iris's atomic updates (the Rocq `atomic_update_mono` family), proved
here by `greatest_fixpoint_coiter` and `aupd_aacc` (`Proof/.../etcdserver/InvRequest.lean`, step 5
of the auth-mode merge). Proposed change: the lemma in Perennial's/Iris's atomic-update library,
next to `aupd_aacc`.

## A bag channel's non-blocking send (2026-10-30, kvreconf-snapshot-thread)

Perennial's bag idiom (`Chan/Idioms/Bag.lean`) has the blocking send's atomic update
(`bag_send_au`) but not the non-blocking one a `select` with a `default` needs. kvreconf's `request`
sends on a capacity-1 bag channel without waiting; the lemma `bag_nb_send_au : £ 1 -∗ isChanBag γ ch
P -∗ P v -∗ ▷ Φ -∗ nonblockingSendAuInner γ v Φ` is proved locally
(`Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvreconf/BagSend.lean`, generic). Proposed change:
the lemma in `Bag.lean`, next to `bag_send_au`.
**Done** (Perennial bca1cd2e5: `bag_nb_send_au` and `bag_nb_send_au_now`, the latter with `Φ` now and
no credit). 2026-11-24 (branch `bagsend-perennial/2026-11-24`): the local `BagSend.lean` and kvraft's
`queue_nb_send_au` (= `bag_nb_send_au_now`) deleted, their users on Perennial's.


## A bag channel's non-blocking receive (2026-10-31, S1)

The receive counterpart of the previous entry: `applyAll`'s `select` on `msgSnapC` (with a
`default`) needs a non-blocking receive's atomic update from a bag. Proved locally as
`chanBag_nbRecv : isChanBag γ ch P ⊢ (∀ v, P v -∗ Φ v true) -∗ nonblockingRecvAuInner γ Loc Φ`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/SnapSendBranch.lean`, generic). Proposed change: the
lemma in `Bag.lean`, next to `bag_send_au` (with `bag_nb_send_au`).

## A typed points-to's fraction validity (2026-10-31, lease-keys Part B)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `9e7762e0f` (etcd-grove#93): `typedPointsto_valid_2`, `typedPointsto_own_false`, `typedPointsto_own_discard_false` in `Theory/Unsafe.lean`; the local `w64_own_discard_false` (lease `InvLessor`), `w64_own_discard_false_i` (bbolt `Inv/Txs`) and Hraft's `w64_own_discard` are one-line uses of it.

`typedPointsto l v dq` has value agreement (`typedPointsto_combine_sep_gives`, `⌜v1 = v2⌝`) but
not the fractions' validity that the heap points-to's `CombineSepGives` gives
(`⌜✓ (dq1 • dq2) ∧ v1 = v2⌝`): so a points-to owned whole and a read-only one of the same field
cannot be shown to exclude each other. The lessor's `Grant` needs it: a fresh `*Lease` (its `ID`
owned whole) is not one the item sets' map already has (each with `ID ↦□`). Worked around locally
for a `w64` field (`w64_own_discard_false`, `Proof/.../lease/InvLessor.lean`: through the first
byte's heap points-to). Proposed change: `TypedPointsto` gains (or derives, for the byte and heap
instances) `typedPointstoDef l v1 dq1 ∗ typedPointstoDef l v2 dq2 ⊢ ⌜✓ (dq1 • dq2)⌝` for a
non-empty representation, and `typedPointsto`'s `CombineSepGives` returns it with the agreement.

## Strictly sorted lists with the same members are equal (2026-10-31, lease-revoke)

`go.GoStringLt` (Perennial's order on Go strings, which `sort.StringSlice.Sort`'s model sorts by)
has no law that two lists strictly increasing for it, with the same members, are equal. The
lessor's `Revoke` needs it: the sorted item set it deletes is the lease's keys in key order
(`mvcc.leaseDelKeys_eq`). Worked around locally (`eq_of_lt_sorted_mem`,
`Proof/.../storage/mvcc/LeaseItems.lean`, from irreflexivity and transitivity). Proposed change: a
general `List.eq_of_pairwise_lt_mem` for a strict order (in Perennial's list lemmas, or the
`GoStringLt` instance of one), so that the local copy goes.

## `sort.Sort` for a `Less` that answers anything (2026-10-31, lease-read)

Perennial proves `sort.Sort` (`sort.wp_Sort`, over `sort.isSorter x own R`) only for a `Less` that
agrees with a strict weak order `R`. The lessor's `Leases()` sorts with `leasesByExpiry`, whose
`Less` compares `Remaining()`, read off the clock (and moved by `Renew`): it agrees with no fixed
order, and the caller needs only the permutation. Go's `pdqsort` (`zsortinterface.go`) bounds every
index it passes to `Less` and `Swap` by the slice's bounds, never by `Less`'s answers, so the
permutation holds for any `Less`. Worked around locally by a trust-boundary axiom,
`sort.Sort.wp_anyLess` (`Spec/sort/SortAnyLess.lean`: `sorterAnySpec`, a `Less` triple returning
some boolean; the result a permutation), the user's choice (the lease-read plan's S2). Proposed
change: a spec of `sort.Sort` (and of `pdqsort` and its helpers) for a sorter whose `Less` returns
any boolean, the result a permutation of the whole slice; `wp_Sort` then adds sortedness for a
strict weak order. Not `wp_Sort`'s induction without the order: with any `Less`,
`partialInsertionSort`'s left shift runs down to index 1, not to the segment's start
(`zsortinterface.go:218`, `j >= 1`), so it moves elements below the segment and the per-segment
"outside unchanged" invariant fails; the proof needs a whole-slice invariant (every index in
`[0, n)`, the list a permutation). The local axiom goes when it lands.

**Proved here, 2026-11-21** (branch `prove-ps2-sort`): `sort.Sort.wp_anyLess` is a theorem
(`Proof/sort/SortAnyLessLinked.lean`) over Perennial's translation of `pdqsort` and its helpers, each
with an any-`Less` spec (`Spec/sort/<fn>AnyLess.lean`) and proof (`Proof/sort/<fn>AnyLess.lean`):
Perennial's loops with the whole-slice invariant above (bounds and a permutation), as `sort.Stable`'s
helpers are proved here. Perennial needs no change; the specs could still move there (as the
proposed change above) if another user of Perennial needs them.

## A thread pool's loans are fewer than the live threads (2026-11-01, bounds B2's leasing pilot)

`threadPool` (`Perennial/Proof/ThreadPool.lean`) lends a copy of its resource for a thread token
and holds the token, but says nothing a client can use about the loans outstanding. A goroutine
started on a wait group whose counter is bounded by thread tokens (`Add(1)` deposits the caller's
token) has no token of its own, so it cannot borrow; if instead the wait group's running slots hold
the pool's loan receipts (`ownThreadLoan`), the counter's bound needs "`k` loans are fewer than
`threadBound GF`". Worked around locally (`Proof/go_etcd_io/etcd/client/v3/leasing/PoolLoans.lean`):
`threadPool.loans_lt` (`isThreadPool N γ R ∗ ownToks γ k ⊢ |={E}=> ⌜k < threadBound GF⌝ ∗ ownToks γ k`,
`↑N ⊆ E`: the invariant's `ownTokAuth γ b` bounds `k ≤ b`, its `threadToks b` gives
`b < threadBound GF`) and `threadPool.init_named` (`init` under a name allocated beforehand,
`ownTokAuth γ 0`, so that the name can be among the ghost names the pooled resource is defined
over). Proposed change: both in `ThreadPool.lean` as they are.

## `errors.Is` answers the same twice (2026-11-01, the lease rows at the gRPC level)

`errors.Is.spec` (`Perennial/Proof/errors/Base.lean`, `errorIsTree S M target`) says only `err =
target → true` and `true → some error of the tree is the target or an `Is` method said so`
(`M`); the tree is an over-approximation (`S`, closed under `Unwrap`), and its nodes' `Is` and
`Unwrap` specs return some answer. So two calls with the same error and target may answer
differently, though Go's `errors.Is` is a function of the tree (the errors reachable by `Unwrap`
from `err`, each compared with `target` and asked `Is(target)`), and Go's error methods are
deterministic. etcd's `v3rpc/lease.go` calls `errors.Is(err, lease.ErrLeaseNotFound)` twice
(`LeaseTimeToLive`, `LeaseLeases`): a `true` then a `false` would reach `ls.hdr.fill(resp.Header)`
with `resp == nil`, so the handlers cannot be proved; `watch.go`'s `recvLoop` calls
`errors.Is(err, context.Canceled)` twice too. The errors here are `applyErrIs` errors (any tree),
so a local leaf fact would have to be threaded from the auth store up through about ten frozen
specs (asked, 2026-11-01: the user chose this Perennial change instead). **Workaround here**: none (a `sorry`
in each handler); the lease gRPC stage (`notes/lease-grpc-plan.md`) waits. **The change**
(landed: Perennial `c4a24e323`, 2026-11-01; the pin): the
tree's method specs as relations (`errorWalkTree S I U target`), `errors.Is`'s answer one of Go's
walk over them (`IsWalk`), a function of the tree for exact relations (`isWalk_det`);
`errorIsTree S M` the over-approximating instance (unchanged in meaning), `errors.wp_Is_tree` the old
postcondition, `errorIsTree_of_walk`, `errorWalkTree_leaf`. It generalizes the first proposal: an error tree with
exact node specs (`Unwrap() error` returns a fixed `u ii`, `Unwrap() []error` a fixed list, `Is`
returns a fixed `f ii target`), and a spec of `errors.Is` over it whose answer is
`decide (∃ e ∈ reach u err, e = target ∨ f e target)` (partial correctness: a cyclic chain does not
return); `errorIsTree`'s current form follows from it. Every Go error type whose methods are
deterministic (all of the standard library's and etcd's) has such a tree; `applyErrIs` would then
carry it. Done here: `applyErrIs` with an exact tree (its three leaf constructors), etcd-grove's
`errors.Is.spec` proved by `errors.wp_Is_tree`, the two handlers' `sorry`s closed. **Follow-up**
(small, open): `errorIsTree_of_walk` (and the other `Base.lean` lemmas) take the section's
`errors.Assumptions` though their proofs do not use it; an `omit package_sem in` would drop it.

## `isChanBag` has no law for changing its payload (2026-11-02, the lease-grant review's M1)

`Perennial/Golang/Theory/Chan/Idioms/Bag.lean`'s `isChanBag γ ch P` (irreducible, over an `inv` of
`chanBagInv γ P`) has no law replacing `P` by an equivalent payload, though `inv_iff` makes it
immediate. **Workaround here**: `chanBagInv_mono` and `isChanBag_iff` (`P v ⊢ Q v` and `Q v ⊢ P v`
for every `v`), in `Proof/go_etcd_io/etcd/server/v3/etcdserver/LessorOk.lean`, used to restate the
lessor's `expiredC` as a bag of `False`. **The change** (proposed, not started): the two lemmas in
`Bag.lean` (and the same for the other channel idioms' payloads).


## A cell owned whole is no cell's read-only points-to (2026-11-02, restart plan R2c stage 2)

`typedPointsto l v (own 1) ∗ typedPointsto l w discard ⊢ False`: Perennial has the fractions'
validity at the non-atomic heap (`naHeapPointsto`'s `CombineSepGives`, `naHeapPointstoSt_valid_2`) but
no typed-level form. `idutil`'s `NewGenerator` needs it, for a `uint64` field, to show that a new
generator is no registered key's. Its prefix field is owned whole until it is persisted, and every
registered generator's is persistently readable.

Local: `w64_pointsto_excl` (`Proof/go_etcd_io/etcd/pkg/v3/idutil/Defs.lean`), for `w64`, through the
first byte's heap points-to. The general change: `typedPointsto_valid_2` for any `TypedPointsto` type
whose points-to owns at least one byte, giving `✓ (dq1 • dq2)`.

## Loading a struct field through a fractional points-to (2026-11-02, porcupine PR #46)

`wp_load`/`wp_auto` do not load a field of a struct held by a fractional points-to
(`p ↦{dq} v`, `dq ≠ own 1`), although the generated `AccessStrict` load instances take any `dq`;
applying the instance by hand works. Met proving the oracles of porcupine PR #46 (`RealTime` reads
`a.Call`, `b.Return` through pointers the caller holds fractionally). Local: split the struct with
`iStructNamed` and put it back with `typedPointsto_combine` (`op_split`/`op_join` in
`PorcupineDag/Proof/github_com/anishathalye/porcupine/Oracles.lean`). The general change: the
field-load automation finding the instance at any fraction.

## A slice literal of map literals (2026-11-06, the mvcc tester)

`wp_slice_literal` (`Perennial/Golang/Theory/Slice.lean`) fixes the elements `l` before the array
literal's WP runs, so a literal whose elements are themselves allocated by that WP
(`[]map[string]kvRec{{}, {}}`, `examples/mvccrand`'s `newHistory`: each element a `make1`) cannot
name them: the metavariable `?l` is created outside the scope of the maps' locations, and `rfl`
fails. **Worked around locally** (2026-11-06): `wp_slice_literal_ex` in
`Proof/github_com/mit_pdos/etcd_grove/examples/mvccrand/newHistory.lean`, a copy of
`wp_slice_literal_nonnull`'s proof whose post takes the elements existentially
(`∃ l, ⌜v = #(array.mk n l)⌝ ∗ …`), under `set_option goose.wp.unfoldSliceLiterals true` and
Perennial's section variables (`[GoSemanticsFunctions] [go.PreSemantics]`); `newHistory` is proved
over it. **The general change**: Perennial's `wp_slice_literal`(`_nonnull`) with `∃ l` in the array
literal's post (the current statements are its instances at a fixed `l`), then delete the local copy.

## `isSpsc`'s invariant at `nroot`; no `chan.wp_len` (2026-11-06, the mvcc tester)

Met proving `examples/mvccrand`'s ticks channel (`WriterRun.lean`, `notes/mvcc-migration/mvccrand.md`):
Perennial's single-producer channel `isSpsc` keeps its invariant at `nroot`, so a caller that holds
another invariant open (the tester's, under its own namespace) cannot send on it; and there is no
`chan.wp_len` wrapper beside `chan.wp_cap`. Local: the tester sends outside its invariant. The
general changes: `isSpsc` parameterized by its namespace; a `chan.wp_len` lemma.
## `ownMap` is not `DFractional` (2026-11-04, bbolt batch 34)

Perennial has `ownMap_fractional` (the `Fractional` form at `DFrac.own q`) but no `DFractional`
instance for `ownMap mref dq m`, so a predicate mixing map points-tos with other `DFractional`
parts (bbolt's writer heap, `wtxHeap`) cannot get `Fractional` by instance search. Local: the
private `ownMap_dfractional'` in `Proof/go_etcd_io/bbolt/Inv/WtxHeap.lean` (U5c's proof: through
`ownMap_unseal` and `heapPointsto_dfractional`, persistence by `ownMap_discarded_persist` /
`ownMap_persist`), which is general. The general change: that instance next to `ownMap_fractional`.

## `sync.Once`'s spec is fixed to `HasLC.hasLC` (2026-11-04, bbolt batch 38)

Perennial's `sync.Once` spec (`isOnce`, `Once.Do`) is stated at `HasLC.hasLC` only, so a proof
generic in `hlc` (bbolt's, every internal spec) cannot use it. bbolt's `Open` steps `Do` on an owned
zero `Once`; local: U11d's `Proof/go_etcd_io/bbolt/Open/OnceOwn.lean` (`Once.wp_Do_own`, any
`hlc`). The general change: an `hlc`-generic `Once` spec in Perennial.

## `sync.Pool`'s `New` may assume a caller-lent resource (2026-11-04, bbolt U11h)

- **Limitation.** `isPool p f P` required a persistent `{{ True }} New() {{ P x }}` at the pool's
  creation. A `New` closure reading a variable its creator writes again later has no such spec:
  bbolt's `Open` sets `pagePool.New = func() any { return make([]byte, db.pageSize) }` over its named
  result `db`, which every `return` writes. The Go code is safe (`New` runs only in `Get`, reached
  only while the database is open); the spec is too strict.
- **Needed by.** bbolt's `Open` (`Proof/go_etcd_io/bbolt/Open.lean`, the page pool's `New`).
- **Workaround here.** None (merged from the local branch `bbolt-pool-new-later`, 2026-11-05: no
  `sorry` in `Open`): a `Get` caller lends `New` a
  lease `poolR γbq N P` (U11i), and `New` borrows a fraction of `db`'s cell from `Open`'s protocol
  `Open/PoolNew.dpProt` for its whole read, depositing `P` (saved under a name, the borrow in a
  ghost map) as collateral; `Open`'s last write collects every fraction around one of its own
  steps (`wp_step_fupd`), refuting a borrow still out by its lease and the whole token (U11j).
- **Proposed change.** Perennial branch `pool-new-later` (`/home/ubuntu/perennial`, commit
  `3b91c3ee1`, off the pin `b3e996d84`): `isPool p f R P` with
  `newSpec f R P := ⌜f = nil⌝ ∨ {{ R }} f() {{ x, P x ∗ R }}`; `Get` takes and returns `R`; `Put`
  and `init_Pool` take the parameter; `R := True` is the old spec (`newSpec_of_true`);
  `init_Pool` consumes the pool's points-to, so the spec can be chosen after `Pool{New: f}` is
  stored. No model or trusted change. With `sync.isPool_respec` (`c6d352196`: an `isPool` with
  another `New` spec `R'` for which `newSpec f R' P` holds), so that a pool can serve a family of
  lenders (`∀ Q, isPool p f (R Q) P`; `Open/PoolNew.init_Pool_all`).
- **Status.** Landed (3dd730372, Perennial `lean`'s merge of `pool-new-later`). bbolt-v2 pins
  `c6d352196` (its pin `b3e996d84` plus the two pool commits, in `lean`'s history); the catch-up
  to `lean` (3dd730372 and later) comes with the merge of bbolt-v2 into this repository's `lean`.

## `struct_wp_alloc_pos` in `Golang/Theory` (bbolt maintainer 13, 2026-11-04)

- **Need.** A struct allocated by Go is at a positive address (`GoPrealloc` gives it:
  `wp_GoPrealloc_pos`), which a byte view (`BytesView`) needs; `struct_wp_alloc` keeps only
  `l ≠ null`. bbolt's `Tx.init` allocates the transaction's meta copy, which `writeMeta` views as
  bytes.
- **Where it is now.** `struct_wp_alloc_pos` exists only in Perennial's test example
  (`Proof/github_com/mit_pdos/perennial/goose/testdata/examples/unsafememory/Meta.lean`).
- **Workaround.** A copy in `Proof/go_etcd_io/bbolt/Txn/MetaAlloc.lean` (`bbolt.struct_wp_alloc_pos`,
  `Meta.wp_alloc_pos` for `common.Meta`).
- **Proposed change.** Move `struct_wp_alloc_pos` to `Perennial/Golang/Theory/Auto.lean` (beside
  `struct_alloc_fields'`); ideally have the generated proofs give `T.wp_alloc_pos` per struct. Not
  started.
### Prophecies in Lean only: `withProph` and `goose_adequacy_withProph` (2026-11-02)

- **Missing.** A proof that needs a prophecy variable the Go code does not have (the etcd3 store's
  `Get`, whose read update fires at several states; `notes/k8s-etcd3-plan.md`, phase 7) had to
  instrument the Go code (the etcd fork's `goose-lean-getproph`, `Apply`'s `ResolveU64`s), with
  an informal argument that `primitive.NewProph`/`ResolveU64` are no-ops.
- **Done (Perennial branch `proph-erasure`, pushed, not landed).** `withProph e`
  (`Perennial/GooseLang/ProphInstrument.lean`) runs the program `e` unchanged under a prophecy of
  its result; `goose_adequacy_withProph` gives `goose_adequacy`'s conclusions about the real
  executions of `e` from a WP of `withProph e`, same bounds, proved (standard axioms only), no
  change to the semantics (`etc/trusted-delta.py`: the new modules are tier 2). `wp_withProph`
  (`Golang/Theory/WithProph.lean`) hands the proof of `e` the prophesied list. End-to-end example
  `goose/testdata/examples/prophkv` (`GetAny` reads twice and returns one answer chosen afterwards;
  its logically atomic spec takes a prediction; `prog_safe` is about the program without the
  prophecy).
- **Per-call instrumentation, done (same branch, 2026-11-03).** `goose_adequacy_funcProph`
  (`Perennial/GooseLang/FuncInstrument.lean`, proved, standard axioms only): a WP in a Go model
  patched so that one function `f` (two arguments, no type arguments) resolves to its body under a
  prophecy of its result (`prophFnV impl`) gives `goose_adequacy`'s conclusions about the real
  executions in the real model. Proof: a simulation in the bounded language whose instrumented
  threads are the real ones with the wrapper's frames inserted around running calls of `f`. It
  needs `f`'s resolution `GoInstruction (FuncResolve f [])` to be only applied to its arguments
  (`ok`), so that the two models' different closures never reach a Go instruction: `ok` is checked
  on the program and is an invariant given the same of the model's instruction results
  (`GoodModel`), the extensions (`GoodExts`), prophecy-id values (`IntoValOk.proph`) and the
  initial heap; these are premises of the closed theorem (true of any model of Go, which has no
  instruction producing a reference to `f` and no prophecies, but not derivable from
  `go.Semantics`). `patchSem` (`Perennial/Golang/Theory/FuncProph.lean`) proves the patched model
  satisfies `go.Semantics`: a `transfer` tactic carries the ~480 fields over definitionally; only
  `go_func_resolve_step` and a few `FuncUnfold` facts of named functions (`reservedFuncs`) need
  proofs. In `prophkv`, `wp_GetAny` is now a plain logically atomic spec (no prediction), and
  `prog_safe` takes `ModelOk` and `heapOk` premises.
- **Dropped (2026-11-03, the user's choice).** This approach (prophecies added in Lean, with an
  instrumentation theorem) is no longer followed: proofs that need a prophecy get it from a
  prophecy patch of the Go code (`etc/proph-patches/`, `notes/decisions.md`, "Prophecies as patches
  of the Go code"). The Perennial branch `proph-erasure` is kept, not landed, for reference only;
  do not build on it. (A WP-free erasure theorem would need either the premises below or a new
  `go.Semantics` fact, Go instructions commute with erasure; not pursued.)
- **Remaining limitations.** `f` must take exactly two arguments (the wrapper's shape and the
  call-position count are fixed); one instrumented function per model (patching composes, not
  done); `ModelOk` assumes the program's own function bodies are `ok` rather than checking them
  (they are checked only through `prog`'s own code); generated instances that take the package's
  `Assumptions` (proofgen's struct instances) must be re-declared from the instrumented model's
  `AssumptionsP` (`Main.lean`'s shim).

## A cancelable thread pool (2026-11-04, the restart plan's R2b-3d gap 4)

- **Need.** The server's shutdown closes the backend, which takes every reader's open share back.
  The server lends the shares through `threadPool.isThreadPool`, a plain invariant, which never
  gives them back.
- **Change.** Perennial branch `threadpool-cancel` (`c0a2fdd46`, off `origin/lean` `350766064`,
  worktree `/shared/perennial-tpool-cancel`), in `Perennial/Proof/ThreadPool.lean`:
  `isThreadPoolC N γ γc R` with
  `poolOpen γc q`, `initC`, `borrowC`, `giveBackC`, `cancel` and `reclaim`. It is a proved library
  addition (tier 3) that adds nothing to the trusted base. `land.sh prepare` passed and the trusted
  review recorded OK. **Landed** (the user's push, 2026-11-04: Perennial `lean` `e3ceb1520`); the pin moved to it the same day (branch `r2b3`).

## `fmt.Errorf`'s model can be unfolded to learn facts false of Go (2026-11-06, k8s etcd3 7c-2, branch `k8s-etcd3-7c`)

- **The gap.** Perennial's model of `fmt.Errorf` (`Perennial/TrustedCode/fmt.lean:19-28`) is
  `errors.New(format)`: it ignores the arguments and does not model `%w`. The spec
  (`fmt.wp_Errorf`, `Spec/fmt/Errorf.lean`) deliberately promises only a non-nil error whose
  `Error()` returns some string, with no type. But nothing stops a client proof from unfolding the
  model (`wp_start` on a call of `Errorf`) and learning facts that are false of Go, where a `%w`
  format returns a `*fmt.wrapError`:
  - its type (`*errors.errorString`);
  - that it is a leaf (no `Unwrap`), and so `statusErrOk`;
  - that `errors.Is(err, target)` is false for the wrapped error;
  - that its message is the format string.
- **Where it bit here.** `Proof/go_etcd_io/etcd/server/v3/storage/mvcc/Errorf.lean`'s
  `wp_Errorf_errorfIs` (since 2026-10-12, unit 3b; `notes/decisions.md`, "`fmt.Errorf`'s `%w`
  errors: the model's body, not the axiom"). It is used for `rangeKeys`' and `executeTxn`'s `%w`
  errors (`kvstore_txn.go:121`; `txn.go:162, 174, 182`), which then reach `applyErrIs` (a leaf
  with `statusErrOk`, since k8s etcd3 7c-2 part 1) through `applyErrIs_errorf`. False of Go for a
  cancelled context: reported to etcd-grove-82, 2026-11-06; the local fix is k8s etcd3 7c-2's.
- **Proposed (general; record only, nothing changed in Perennial).** When the format contains `%w`,
  `Errorf`'s model returns an opaque error, so that no proof can reason about it beyond the spec;
  or it models `%w`: a `*fmt.wrapError` with `Unwrap`, its message the formatted string, with a
  spec that states the wrapped errors. Without `%w` the present model (`errors.New`) is faithful
  up to the message's formatting.
- **Status.** Recorded only.

## `iframe` over a large `List.replicate` materializes the list (2026-11-06, revoke-open)

- **What happened.** A bare `iframe` in revoke-open's `NewServer.lean` (the goal two `[∗list] _ ∈
  List.replicate srvRevokePoolN ()` conjuncts, `2 ^ 28 - 1` copies each) tried every hypothesis of
  the context against them; on a big-list hypothesis whose element did not match, the unifier
  unfolded `[∗list]` and built `List.replicate (2 ^ 28 - 1) ()` element by element: 80 GB of RSS
  after 36 minutes before it was killed (a normal compile of the file peaks at 5.4–5.8 GB).
- **Local workaround.** Frame explicitly (`isplitl [H]; · iexact H; · iexact H'`); never a bare
  `iframe`, or any search over the whole context, where a `[∗list]` over a large replicate is in
  scope.
- **Proposed (general; record only, nothing changed in Perennial).** `iframe`'s candidate matching
  should not unfold big separating lists: match a `[∗list]` hypothesis against a `[∗list]` goal only
  syntactically (same list term, same element up to reducible unfolding), or with the unifier at
  reducible transparency, so that a mismatch fails fast instead of reducing `List.replicate n` for a
  literal `n`.
- **Status.** Recorded only.

## `wp_apply` of a hypothesis spec can give up silently, leaving a `sorry` (2026-11-06, revoke-open)

- **What happened.** In revoke-open's `EtcdServer__revokeExpiredLeases.lean`, `wp_apply hWR stl
  E.RD (GoInterface.ok ctx)` (a callee spec taken as a hypothesis, `authStore.WithRoot`'s) failed
  without an error: the declaration only got the warning "declaration uses sorry". A proof author
  who reads errors only would take it for done; `etc/tcb-report.py` and the build's sorry warnings
  catch it.
- **Local workaround.** `wp_bind (App (Val _) (Val #(GoInterface.ok ctx)))`, then `iapply hWR …
  $$ [IRD] …`.
- **Proposed (general; record only, nothing changed in Perennial).** When `wp_apply` cannot use the
  term it is given, it should fail with an error naming the mismatch, never close the goal with an
  admitted proof.
- **Status.** Recorded only; not reduced to a minimal example.


## Iris-Lean lacks `atomic_update_wand` (2026-11-09, trace-check S5, review round 2's A10)

- **Missing.** Rocq Iris's `atomic_update_wand` (`(∀.. x y, Φ1 x y -∗ Φ2 x y) -∗ AU Φ1 -∗ AU Φ2`,
  weakening an atomic update's postcondition) is not in `Iris/BI/Lib/Atomic.lean` (it has
  `atomic_acc_wand`, `aupd_aacc`, `aupd_intro`). Needed by `traceFire_mono`, which hook callers
  chaining `TraceFire` (`TraceFireN`) use.
- **Local workaround.** `aupd_wand_post` (`Proof/go_etcd_io/raft/v3/TracedHooksDraft.lean`), proved
  from `aupd_intro`, `aupd_aacc` and `atomic_acc_wand`, the update before the wand so that
  `iapply` fixes the postcondition first. (Now in `Proof/go_etcd_io/raft/v3/TracedCap.lean`.) A second copy,
  `walAupd_wand_post` (`Proof/go_etcd_io/etcd/server/v3/storage/wal/AuFrame.lean`, 2026-12-05, B4-R item 3: the
  WAL callees' `Nc` updates, `au_frameComm`), because the WAL does not import raft's internals.
- **Proposed (general).** Port `atomic_update_wand` to Iris-Lean (upstream of Perennial's pin), with
  `rocq_alias`; then drop the local copies.
- **Status.** Recorded only.

## `cleanup_bool_decide`'s `decide_true` became ambiguous, and the macro's `try` hides it (2026-11-10, trace-check Q8 slice 14)

In `Proof/go_etcd_io/raft/v3/stepLeader/Rest.lean`, Perennial's `cleanup_bool_decide` macro stopped
rewriting anything: the name `decide_true` it uses now resolves ambiguously (Lean's `decide_true` and
Iris-Lean's `BI.decide_true`, both in scope there), and the macro wraps the rewrite in `try`, so the
failure is silent. Worked around locally in that file. General fix to propose: qualify the lemma
name in the macro (`_root_.decide_true`), and consider failing loudly instead of `try`.
## `strings.Cut` has no model (2026-11-08, k8s 7e-3b)

- **What happened.** Perennial's `strings` translates `Cut` names-only (no body, no spec). The k8s
  etcd3 driver's `splitKey` called it.
- **Local workaround.** The driver (our test code) splits the key with a byte loop instead; no spec
  or axiom added.
- **Proposed (general; record only).** A model of `strings.Cut` (a translated body, or a spec:
  `s[:i]`, `s[i+len(sep):]`, `true` at the first occurrence `i`; `s`, `""`, `false` if none) is a
  candidate general addition to Perennial's `strings`.
- **Status.** Recorded only.

## `func.forRange` (range over a function) has no WP rule (2026-11-10, k8s 7e-2, branch `k8s-7e`)

- **Missing.** Perennial defines `func.forRange n` (`Perennial/Golang/Defn/Loop.lean`, Go 1.23's
  `for k, v := range f`) but proves no WP rule for it; `doFor` has `wp_for`.
- **Needed by.** `store.GetList`'s `for chunk, chunkErr := range chunks`
  (`k8s.io/apiserver/pkg/storage/etcd3/store.go:829`).
- **Workaround here.** A local, proved lemma `wp_forRange2` (`n = 2`) in
  `Proof/k8s_io/apiserver/pkg/storage/etcd3/ForRange.lean`: the caller proves the iterator's WP for
  an abstract yield `GoFunc` holding a token `Tok` (forRange's `state` cell at `0` and its `exit`
  cell untouched), with the yield's spec (the body's outcome `executeVal`/`continueVal` gives `Tok`
  back and `true`; `breakVal`/`returnVal r` gives `Done bv` and `false`); after the iterator returns
  with `Tok` or `Done bv`, the loop's outcome follows. Bodies that panic are not covered. Plus
  `wp_app_recV` (a closure argument as a `GoFunc` value). No axiom.
- **Proposed change.** The same rule in `Perennial/Golang/Theory/Loop.lean` for `n = 0, 1, 2`, with
  a sealed postcondition in `wp_for`'s style and a panicking-body case; a `wp_for_range` tactic.
- **Status.** Candidate; not started in Perennial.

## An `RWMutex` can be made a lock only unlocked (2026-11-10, mvccfull F1's B3)

- **What happened.** `mvcc.NewStore` locks `s.mu` while the store is still private memory and, in
  compaction mode, `restore()` resumes a compaction (`compactLockfree`) before the deferred
  `s.mu.Unlock()`. That call takes the store (`isStore`), whose `s.mu` must be a lock
  (`isRWMutexGuard`); but `sync.init_RWMutex` takes an unlocked `RWMutex` (`zero_val`) and its
  resource `▷ P 1`, which `NewStore` has only after `restore()` (the index it publishes, the fixed
  registration).
- **Local workaround.** `Proof/go_etcd_io/etcd/server/v3/storage/mvcc/RWMutexWLocked.lean`:
  `init_RWMutex_wlocked P rw : rw ↦ rwW ={E}=∗ ownRWMutexWLocked rw P ∗ [∗list] … ownRWMutex rw P`
  (every slot), from the write-locked memory `plain.wp_Lock` leaves; `P 1` is given at the unlock
  (`RWMutex.wp_Unlock_guard`). Proved over Perennial's sealed RWMutex internals
  (`rwmutex.ownRWMutexInvariant_unseal`, `isRWMutex_unseal`, `isLock_unseal`, `ownLock_unseal`,
  `isMutex_unseal`, `ownMutex_unseal`, the guard's `invSt`), mirroring `rwmutex.init_RWMutex` at the
  protocol's `Locked`/`IsLocked` state, with `init_lock_locked` for the inner `Mutex`. No axiom.
- **Proposed (general).** `sync.init_RWMutex_wlocked` (and `init_Mutex_locked`) in Perennial, next to
  `init_RWMutex`: a lock made by its holder.
- **Status.** Local lemma; to be proposed.

## `Int64.Load` with the fraction chosen inside the update (2026-11-10, mvccfull F1 Prove)

- **Missing.** `sync.atomic.Int64.Load.spec` (and `LoadInt64.spec`) quantify the fraction `dq` before
  the atomic update; a caller whose fraction is known only once it opens its invariant (the update's
  `∃ dq x, ownInt64 u dq x ∗ …`) cannot use them, although their proofs open the update before the
  load and would prove the stronger form unchanged.
- **Needed by.** mvccfull's `inBounds.spec` (frozen): `check(v <= hi.Load())` with the caller's
  accessor picking the fraction.
- **Workaround here.** `Proof/github_com/mit_pdos/etcd_grove/examples/mvccfull/AtomicLoad.lean`:
  `wp_LoadInt64_ex`, `wp_Int64_Load_ex`, Perennial's two proofs re-run with `∃ dq` inside the
  update (`wp_load_bytes_typed`, the struct field). No axiom.
- **Proposed (general).** State `LoadInt64`/`Int64.Load` (and the other atomic loads) with the
  fraction inside the update, the current form a corollary.
- **Status.** Local lemma; to be proposed.

## `GoStringLe` as the negation of the converse `GoStringLt` (2026-11-10, mvccfull F1 Prove)

- **Done (pin `f7f22b5e0`, 2026-12-12).** Perennial `4f800c6a0`: `go.goStringLe_iff_not_lt`; the copies deleted.

- **Missing.** `go.GoStringLe a b ↔ ¬ go.GoStringLt b a`, a general fact about Perennial's string
  order.
- **Workaround here.** `goStringLe_iff_not_lt` in
  `Proof/github_com/mit_pdos/etcd_grove/examples/mvccfull/inRange.lean`.
- **Proposed (general).** The lemma next to `GoStringLe`'s definition in Perennial.
- **Status.** Local lemma; to be proposed.

## `fmt.Errorf`'s spec does not admit an error argument (`%w`) or a `Stringer` (2026-11-09, branch `specs-only`)

- **The gap.** Perennial's `fmt.Errorf.spec` requires `ArgsWf` (basic-typed arguments). Three calls the
  specs-only branch specifies fall outside it: mvcc's `rangeKeys` (`fmt.Errorf("…: %w", ctx.Err())`,
  `kvstore_txn.go:121`), raft confchange's `Changer.apply` (a `ConfChangeType`, which has `String`) and
  raftpb's `ConfState.Equivalent` (four `*ConfState`s).
- **Local workaround.** raftpb states a local assumed spec, `RaftPb.fmtErrorf.spec`
  (`SpecPlan/Spec/go_etcd_io/raft/v3/raftpb/FmtErrorf.lean`); mvcc's `rangeKeys` proof will rest on the model at
  that step (`Mvcc.rangeCtxErr`'s laws: non-nil, fresh, none of mvcc's sentinels). Related: the entry
  above (the model can be unfolded to learn false facts).
- **Proposed (general; record only, nothing changed in Perennial).** `fmt.Errorf.spec` for a `%w` argument
  (a fresh wrapping error whose `Unwrap` is the argument) and for arguments with a `String`/`Error`
  method (the method's spec called with the caller's ownership).
- **Status.** Recorded only.

## OsFs: no `rename`, and no crash case reverting an unsynced rename (2026-11-09, branch `specs-only`)

- **The gap.** Perennial's OsFs model has no `rename`, and its crash relation cannot bring back the file a
  rename replaced when the directory was not fsynced afterwards. etcd renames onto live paths: defrag
  (`os.Rename(tdbp, dbp)`, `backend.go:557`) and the snapshot install (`snap.dbFile_rename`), and fsyncs
  the directory only in some paths.
- **Local workaround.** The specs-only branch states `Snap.dbFile_rename` as a trusted triple and gives the
  backend a `beRevert`/`beNoRevert` token with a revert case in `beCrash`
  (`SpecPlan/Spec/go_etcd_io/etcd/server/v3/storage/backend/`); that case's realization is open until OsFs has it.
  The second crash pass (`notes/specs-only/verify/repair5-crash.md`, G-b) adds two more uses of the same
  gap: a file renamed over while still open (`Backend.beDetached`, `applySnapshot`'s old backend, whose
  open handle keeps the unlinked inode until `Close`), and its close or crash folding that inode's image
  into the revert list (`beCloseUpd`'s detached form, `beDetached_crash`): both need OsFs's files to be
  inodes a rename can unlink while open, not paths.
- **Proposed (general; record only, nothing changed in Perennial).** OsFs `rename` with POSIX semantics,
  its crash case (the old directory entry survives unless the directory was fsynced after the rename),
  and a directory fsync.
- **Status.** Recorded only.

## The crash frame cannot take client-owned durable state out of an invariant opened inside atomic updates (2026-11-09, branch `specs-only`)

- **The gap.** Perennial's crash frame (`CrashAdequacy.lean`) is proved at boot and gets only invariants
  and its own closure. A program keeps its durable resources (etcd's `EtcdServer.diskState`; 4a's
  `beHist`, 4c's `boltState`, the WAL's and the snapshotter's) in an invariant that the running code
  opens inside callees' atomic updates (the WAL's `Save`, `SaveDBFrom`, bbolt commits). To apply a crash
  law, the frame must take those resources out of the invariant; an accessor fired inside a callee's
  atomic update cannot rule out that the frame already took them, since that needs the generation's
  `notCrashed`, which only a thread's step owns (through the state interpretation).
- **Local workaround.** The specs-only branch states the crash laws (`disk_crash`, `beCrash`,
  `boltCrash`, ...) over resources held in the invariant and records the extraction as a gap
  (`notes/specs-only/verify/repair2-crash.md`, decision 1; `top.md` K6).
- **Proposed (general; record only, nothing changed in Perennial).** A crash-aware invariant: opened only
  at a thread's step (which refutes `crashed`), and handed whole to the crash frame. Alternative: durable
  extension operations whose atomic updates admit a `crashed` answer, refuted at their own step.
- **Status.** Recorded only.

## No WP step lemma refutes the generation's `crashed` (2026-11-09, branch `specs-only`)

- **The gap.** Every thread step's state interpretation holds the generation's `notCrashed`
  (`Lifting.lean:752`, `goose_bstateInterp_eq`), and `notCrashed_crashed` (`CrashToken.lean:50`)
  refutes `crashed` with it, but no lemma hands a WP step that fact: nothing proves
  `crashed -∗ WP e {{ Φ }}` for an expression that takes a step, or lets an atomic step's proof use
  `notCrashed` (a grep for uses of `notCrashed_crashed`, or for `crashed -∗ WP`, finds none).
- **Who needs it.** The specs-only branch's per-generation tokens are a token **or the generation's
  `crashed`** (raft's `nodeVacant`, 2e's `diskIdle`; `notes/specs-only/verify/repair4-raft-crash.md`,
  open question D28), so that the crossing laws hold at every next generation, the current one
  included; their realizations refute the `crashed` disjunct at the consumer's first step (raft's
  `StartNode`/`RestartNode`, `NewServer`), which needs this lemma (`verify/F2-crash.md`, second tier
  s1). Distinct from the crash-aware invariant entry above, which is about the crash frame taking
  resources out of an invariant; this one is about a running thread ruling out `crashed`.
- **Local workaround.** None needed in the statements: the realizations' text cites the step fact,
  and the laws are stated as obligations.
- **Proposed (general; record only, nothing changed in Perennial).** A lifting lemma
  `wp_crashed_elim : ¬ IsValue e → crashed ⊢ WP e @ s; E {{ Φ }}` (the first step's state
  interpretation gives `notCrashed`, hence `False`), and its atomic-step form for a step proof that
  opens an invariant holding a `token ∨ crashed` disjunction.
- **Status.** Recorded only. 2026-11-13: the atomic-step form is proved locally (`wp_atomic_nc`,
  `wp_notCrashed_acc`; the entry "`notCrashed` before a step" under "Open").

## No specs of `fmt.Fprintf` / `strings.Builder` (2026-11-09, branch `specs-only`)

- **The gap.** raft's `DescribeConfChange` and raftpb's `ConfChangesToString` build strings with a
  `strings.Builder` and `fmt.Fprintf`, which Perennial does not specify.
- **Local workaround.** Both are stated as assumed trust-boundary specs on the specs-only branch
  (`SpecPlan/Spec/go_etcd_io/raft/v3/DescribeConfChange.lean`, `raftpb/ConfChangesToString.lean`).
- **Proposed (general; record only).** Specs of `strings.Builder` (`WriteString`, `WriteByte`, `String`)
  and of `fmt.Fprintf` to an `io.Writer` with basic-typed arguments.
- **Status.** Recorded only.

## 2026-11-13: `fmt.Errorf` with `%w` does not wrap (the WAL decoder)

- **Missing.** Perennial's `fmt.Errorf` model returns a fresh error for `%w` that does not wrap its
  argument, so `errors.Is(fmt.Errorf("...: %w", io.ErrUnexpectedEOF), io.ErrUnexpectedEOF)` is false in
  the model and true in Go; and the spec refuses error arguments (`ArgsWf`). etcd's WAL decoder
  (`decoder.go`: the "too large" and CRC-mismatch errors) and `walpb.Record.Validate` pass errors to `%w`,
  and `ReadAll`'s read-mode branch tests `errors.Is(err, io.ErrUnexpectedEOF)` on them.
- **Workaround here.** The WAL proofs take `fmt.ErrorfErrs.spec` as a hypothesis (branch `wal-dec`,
  `LinuxFs/Proof/go_etcd_io/etcd/server/v3/storage/wal/`), to be discharged when linking.
- **Proposed.** `Errorf`'s model wraps the `%w` arguments (Go's `wrapError`/`wrapErrors`) and its spec
  accepts error arguments, with `errors.Is`/`Unwrap` following the chain.

## 2026-11-14: `errors.Is` on `fmt.Errorf`'s result, and on `proto.Unmarshal`'s error (the WAL decoder)

- **Missing.** A reader looping to `io.EOF` (etcd's `wal.ReadAll`) tests `errors.Is(err, io.EOF)` on the WAL
  decoder's errors, which include `fmt.Errorf("%w: ...", io.ErrUnexpectedEOF)`, `fmt.Errorf("%w: ...",
  Validate's error)` and `proto.Unmarshal`'s error. Perennial's `Errorf` spec gives nothing of its result
  (and refuses error arguments, the 2026-11-13 entry above); this repository's trust-boundary axiom
  `proto.UnmarshalPb.spec` (`LinuxFs/Proof/google_golang_org/protobuf/proto/UnmarshalPb.lean`) says only
  that the error is not `nil`.
- **Workaround here.** Two hypotheses of the decoder's proof (branch `wal-readall15`):
  `fmt.ErrorfErrsNot.spec` (`LinuxFs/Spec/fmt/ErrorfErrsNot.lean`: the result is not `t` and `errors.Is(_, t)`
  answers `false` on it, `t` a package variable's value, when so of every error argument) and
  `proto.UnmarshalWalRecordE.spec` (`LinuxFs/Spec/google_golang_org/protobuf/proto/UnmarshalWalRecordE.lean`:
  the error is not `io.EOF`, the same answer). Both hold in Go (the files' headers say why).
- **Proposed.** With the 2026-11-13 entry's `Errorf` (wrapping `%w`, `*wrapError` results), the first follows
  from `errors.Is`'s walk; Perennial's `errors.newVar` could keep the `*errorString`'s points-to, so that
  freshness proves "not `t`" under today's model too. For `proto`: an extension of `UnmarshalPb.spec`'s error
  (not `io.EOF`, `errors.Is(_, io.EOF)` false) — a trust-base change, for the user.
- **Status.** Recorded; hypotheses in place.

## 2026-11-13: `go.NotInterface` does not unfold `go.int64` (method calls on `time.Duration`)

- **Missing.** `MethodResolve` on a named type over `int64` (`time.Duration`) needs a `go.NotInterface go.int64`
  instance that Perennial's instances do not derive (they do not unfold `go.int64`).
- **Workaround here.** A local instance in the WAL encoder's proofs (branch `wal-enc4`, `LinuxFs/.../wal/EncDefs.lean`).
  The same for `go.uint32` (`io/fs.FileMode.IsDir`, `os.MkdirAll`'s proof, branch `wal-osau4-mkdirall`:
  a `haveI` in the macro `fileStat_isDir` of `LinuxFs/Proof/os/MkdirAll{,Parts}.lean`). Every predeclared
  integer type is a plain `def` (`go.uint32 := go.Named go!"uint32" []`), so no instance of the class sees it.
- **Proposed.** The instance (or the unfolding) in Perennial, for every predeclared type.

## 2026-11-13: `errors.Is` only for pointer targets (`fileutil.TryLockFile`'s `EWOULDBLOCK`)

- **Missing.** Perennial's `errors.Is.spec`/`errors.is.spec` admit only `nil` and pointer targets
  (`IsPointerError`). `fileutil`'s `ofdTryLockFile`/`flockTryLockFile` call `errors.Is(err,
  syscall.EWOULDBLOCK)` with an errno target (a `uintptr`, comparable, so Go's walk returns), and
  `syscall.Errno.Is` has no spec.
- **Workaround here.** `TryLockFile`'s proof takes `errors.IsErrno.spec` (`LinuxFs/Spec/errors/IsErrno.lean`:
  an errno `err` and an errno target give some boolean) as a hypothesis (branch `wal-read4`).
- **Proposed.** `errors.is.spec` for any target whose type's errors in the tree hold comparable values
  (the comparison `err == target` is then defined), and a spec of `syscall.Errno.Is` (a `switch` comparing
  the target with `oserror`'s pointer errors).
- **Also (2026-11-14, `wal.Exist`):** `errors.Is(err, os.ErrNotExist)` of an `os` error (a `*PathError` of
  an `Errno`) has a pointer target, so `errors.Is.spec` applies, but needs the error tree (`*PathError`'s
  `Unwrap`, `Errno.Is`) and `os.ErrNotExist = oserror.ErrNotExist` distinct from `oserror`'s other errors
  in the package facts. Workaround: the hypothesis `errors.IsPathErrnoNotExist.spec`
  (`LinuxFs/Spec/go_etcd_io/etcd/server/v3/storage/wal/ExistCallees.lean`).
- **Status (2026-11-14).** Drafted, pending user review: Perennial branch `errors-facts` (off `lean` at the pin `ddc0f0acc`, pushed, not landed), `601b7fb5d`. `errors.Is.spec`/`errors.is.spec`
  take `ComparableTarget S target`/`ComparableErr S tii` (the type's `CheckComparable` steps, its `==` is Lean's
  `=` on some `V` with an injective `#`, the target's and the tree's same-typed values are of `V`);
  `comparableErr_uintptr` gives it for an `Errno` (`[tii.ty ↓u go.uintptr]`, `V := w64`); the old statement is
  `errors.wp_Is_ptr` (a client's `wp_Is S I U err target htarget htyped` becomes `wp_Is_ptr` with the same arguments).

## 2026-11-14: `errors.newVar` forgets the allocation (the WAL decoder's environment, `wal-readall17`)

- **Limitation.** `errors.newVar X msg` (`Perennial/Proof/errors/NewVar.lean`, what `io`'s fact keeps of
  `io.EOF`, `io.ErrUnexpectedEOF`, ...) holds `globalAddr X ↦□ *errorString(x)` and `Error()`'s spec, but
  not `x`'s field (`wp_New_errorString` persists it and drops it). So two `errors.New` variables cannot be
  shown different (`io.EOF ≠ io.ErrUnexpectedEOF`, `errors.Is(walpb.ErrCRCMismatch, io.EOF) = false`),
  which Go guarantees (distinct allocations). The part's WAL hypothesis `WalDecEnvSupply`
  (`openAtIndex.lean`) is blocked only by this.
- **Proposed (general).** `newVar` keeps `structFieldRef errorString "s" x ↦□ msg` (so variables with
  different messages are different pointers), or a ghost "fresh allocation" token; `wp_New_errorString`
  returns it.
- **Also:** `errors.Is(err, io.EOF)` on the part's `*PathError`s (`errors.IsPathErrnoEof.spec`,
  `LinuxFs/Spec/errors/IsPathErrnoEof.lean`), the same gap as `IsPathErrnoNotExist.spec` above.
- **Status (2026-11-14).** Drafted, pending user review: Perennial branch `errors-facts` (off `lean` at the pin `ddc0f0acc`, pushed, not landed), `58e04c5c0`. `newVar X msg := ∃ x, globalAddr X ↦□
  *x ∗ x.[errorString, "s"] ↦□ msg ∗ □ Error()` (moved to `Perennial/Proof/errors/Base.lean`);
  `wp_New_errorString` returns the field; `errors.errorString_ne` and `errors.newVar_ne (h : m1 ≠ m2) : newVar X m1 ⊢
  newVar Y m2 -∗ globalAddr X ↦□ v1 -∗ globalAddr Y ↦□ v2 -∗ ⌜v1 ≠ v2⌝`. Perennial's initializer proofs (`io`,
  `io/fs`, `oserror`, `poll`, `strconv`, `context`) build unchanged; a client destructing `newVar` into three parts
  (`errOk_newVar`, `walDecEnv_eof_not`, ...) gets one more conjunct.

## 2026-11-14: The WAL's leaf specs (`wal-leaf1`): `errors.As` first match, `Errno.Is`

- **Missing.** (1) Perennial's `errors.As.spec` (an axiom: `As` is reflection) says nothing of the result
  (`∃ b v'`), even when `err`'s own dynamic type is the target's element type, where Go's `as` stores `err` and
  returns `true` before any `Unwrap`; and it asks for the whole error tree. `renameWAL`'s
  `errors.As(err, &linkErr)` on `os.Rename`'s `*LinkError` needs the first-match case
  (`errors.AsLinkError.spec`, `LinuxFs/Spec/errors/AsLinkError.lean`). (2) `syscall.Errno.Is` and
  `(*fs.PathError).Unwrap` are names-only in the part (`LinuxFs/Code/syscall.toml`, `io/fs.toml`: this repository's
  goose configuration, not Perennial's), so `errors.is` cannot step past an errno (`errors.IsErrno.spec`,
  `errors.IsPathErrnoEof.spec`); with them translated, `IsErrno` still needs the 2026-11-13 entry's `errors.is.spec`
  at a comparable non-pointer target, and both need `oserror`'s errors (and `errors.ErrUnsupported`) distinct from
  the target (the `errors.newVar` entry above).
- **Workaround here.** The three stay hypotheses of their callers' proofs (plan §8, "Leaf specs log").
- **Proposed.** (1) `errors.As.spec` with a first-match case: if `err`'s dynamic type is the target's element type,
  `As` returns `true` and stores `err`, with no tree premise. (2) Translate `Errno.Is` and `PathError.Unwrap` in the
  part (a configuration change here), and Perennial's `errors.is.spec` for comparable targets.
- **Status.** Recorded.
- **Also (`wal-leaf2`, 2026-11-14): Perennial's `errors` fact.** With `Errno.Is` translated (tried: it translates
  cleanly), its `switch` still does not step: its fourth case loads `errors.ErrUnsupported`, and the `errors`
  package's fact is `True` (`Perennial/Proof/errors/Base.lean`), so no proof has that global's points-to; an
  errno target reaches that case (the first three compare an `Errno` with `*errorString`s). No local route: `errors`
  is Perennial's package and only its own initializer proof sees the allocation. **Proposed (general):** the
  `errors` fact records `errors.newVar ErrUnsupported go!"unsupported operation"` (as `io`'s records its
  variables), with the `newVar` change above so that it is distinct from `oserror`'s and `io`'s errors. Blocks
  `errors.IsErrno.spec` and `errors.IsPathErrnoEof.spec` (with `newVar`'s allocation for the second). And (1),
  `errors.As`: no first-match lemma is derivable from the axiom `errors.As.wp_proof` (its post is `∃ b v'`, and
  `As` has neither translation nor model), so `errors.AsLinkError.spec` waits for the Perennial spec.
- **Status (2026-11-14).** Drafted, pending user review: Perennial branch `errors-facts` (off `lean` at the pin `ddc0f0acc`, pushed, not landed). (a) `errors` fact, `58e04c5c0`: `errors`' `isPkgInit`
  is `isInit := newVar ErrUnsupported "unsupported operation"` (`errors.isInit_access`, `errors.errUnsupported_of_init`),
  `errors.initialize'` proved from `wp_New_errorString`. (b) `errors.As`, `7533cf64a`, **a strengthened axiom** (for
  review; the Go check of its soundness is in `errors.As.wp_proof`'s docstring): `As.spec` takes `(v x : T')` and
  `⌜AsFirst T err #x⌝ ∨ (isErrorTree S T' T ∗ ⌜S err⌝)`, post `l ↦ v' ∗ ⌜AsFirst T err #x → b = true ∧ v' = x⌝`
  (`AsFirst`: `err`'s dynamic type is `T`, its value stored; or in an interface `T`'s type set, `err` stored);
  `errors.wp_As_first (hT : AsTarget T) (h : AsFirst T err #x) : {{ isPkgInit errors ∗ l ↦ v }} As err &l
  {{ RET #true; l ↦ x }}` is `errors.AsLinkError.spec`'s case. The three `wp_As` callers here gain `x` and an
  `iright`. (c) `Errno.Is`'s comparisons: `601b7fb5d` (the 2026-11-13 entry's status).
- **Status (2026-11-22, errors-astype, etcd-grove#29).** (1) is superseded for `renameWAL`: the fork's
  `wal.go` now calls `errors.AsType[*os.LinkError](err)` (upamanyus/etcd@edc800c6f), which Perennial translates, and
  the first-match case is proved here from that translation (`errors.AsTypeMatch.spec`/`wp_proof`,
  `Spec/errors/AsTypeMatch.lean`, `Proof/errors/AsTypeMatch.lean`: a non-interface `T` equal to `err`'s dynamic type,
  `(x, true)`, no tree premise); `errors.AsLinkError.spec` is gone. **Proposed (general, replacing (1) and (b)):**
  `AsTypeMatch` as a lemma of Perennial's `Proof/errors/` beside `wp_AsType` (and an interface-`T` case), since it
  is about Perennial's own `AsType`; then this repository's copy goes. `errors.As` (reflection, the axiom) stays
  only for the code that still calls it (rafthttp's non-error target, k8s).

## 2026-11-14: `io.Copy`/`copyBuffer` without bodies (the WAL's `Repair`, branch `wal-copy1`)

- **Missing.** Perennial's `io.toml` translates `io` names-only but for its types and errors, so `io.Copy` cannot be
  stepped. The WAL's `Repair` calls `io.Copy(bf, f)` of two files (`repair.go`), whose path on Linux is ordinary Go
  down to `copy_file_range(2)` (`notes/wal-fsext-plan.md`, "io.Copy log"): the part's `os` side is now translated and
  the system call modelled; only `io`'s two functions are missing.
- **Workaround here.** `Repair.wp_proof` takes the `io.Copy`-of-files triple as a hypothesis (`io.CopyFiles.spec`,
  the plan's "io.Copy log"); no axiom. A part copy of `io` is impossible for the reason of the `io.ReadFull` entry.
- **Proposed.** `io.toml`: translate `Copy`, `CopyBuffer`, `copyBuffer`, `CopyN`, `LimitReader`, `LimitedReader.Read`
  with bodies (`errInvalidWrite`, `ErrShortWrite`, `EOF` already are). General: every `io.Copy` user (`os`, `bufio`,
  `net/http`) needs it. Untested whether goose translates `copyBuffer`'s two interface assertions and its loop
  unchanged (it translates the part's `os` type switches and an assertion to an anonymous interface).
- **Status.** Drafted on branch `io-copy` of Perennial (commit `7e4d729e6`, off the pin `ddc0f0acc`, pushed, not
  landed), pending user review: goose translates all six unchanged (both assertions, the loop); full Perennial
  `lake build` passes. Regenerated with go1.26.10, keeping only `io`'s output (the other packages' regeneration differs
  from the committed output under every local toolchain).

## 2026-11-14: `Sprintf`'s `%v` of a string (the WAL's `cleanupWAL`, branch `wal-create24`)

- **Missing.** Perennial's `Sprintf` model (`SprintfOut`, `Perennial/Proof/fmt/Base.lean`) formats `%s` of a string
  and `%v` of an integer; `%v` of a string falls to `other` (the rest of the output arbitrary). Go prints `%v` of a
  string as `%s` (`fmt/print.go`, `printArg`'s `case string`, `fmtString`'s `case 'v'` without `#`). The WAL's
  `cleanupWAL` names its target `Sprintf("%s.broken.%v", w.dir, time.Now().Format(...))`.
- **Workaround here.** `fmt.SprintfBroken.spec` (`LinuxFs/Spec/fmt/SprintfBroken.lean`), a hypothesis of
  `cleanupWAL`'s proof, pending the user; no axiom.
- **Proposed.** `SimpleDirective`/`SprintfOut`: a constructor for `%v` of an interface holding a string, giving the
  string, as `str` does for `%s` (and the trusted `Sprintf` model's verb table to match). General: every `%v` of a
  string (error messages, names).

## The SPSC idiom has no send for a producer token kept in another invariant (2026-11-15, branch `k8s-7f5`)

`spsc_send_au` (`Golang/Theory/Chan/Idioms/Spsc.lean`) takes `spscProducer γ sent ∗ P sent.length v`
before the send, and `isSpsc` puts its invariant at `nroot`, so no other invariant can be open at the
commit. A channel with two producers that alternate under a protocol (the etcd3 watcher's `resultChan`:
`sendEvent` from the processing goroutine, `sendError` from either goroutine) cannot keep the token in
its own invariant and still expose `isSpsc` to its consumer. Local workaround (7f-5a-P, not yet written):
one invariant `inv nroot (spscInv γ P R ∗ X)`, the consumer's `isSpsc` by Iris's `inv_split_l`, and a
local copy of `spsc_send_au` whose token and element resource come from `X` at the commit (an accessor
`X ==∗ ∃ sent, spscProducer γ sent ∗ P sent.length v ∗ (spscProducer γ (sent ++ [v]) ==∗ X ∗ Q)`, plus
`X ⊢ ∃ sent, spscProducer γ sent ∗ (spscProducer γ sent -∗ X)` to refute the closed states). General
fix to propose on its own: that lemma in `Spsc.lean` (`spsc_send_au_inv`), or `isSpsc` with a namespace
parameter.

## 2026-11-18: `fmt.Errorf`'s unfolding is a field of `fmt.Assumptions` (fmt soundness, branch `fmt-soundness`)

- **The gap.** `fmt.Assumptions` carries `Errorf_unfold : FuncUnfold Errorf [] Errorf.impl`, an
  instance every proof with `[fmt.Assumptions]` in scope can use: `wp_start`/`wp_apply` on a call of
  `@! fmt.Errorf` steps into `Errorf.impl = errors.New(format)`, which neither models `%w` (Go
  returns a `*fmt.wrapError`) nor calls the arguments' `Error`/`String`/`Format`/`GoString` methods
  (Go does, and they may change caller-owned memory or panic past `fmt`'s recovery). A proof that
  steps into it is sound only if its statement says nothing the model and Go disagree on; nothing in
  Perennial enforces that. Here the gate `etc/errorf-wrap-check.py` (over `etc/tcb-report.lean`'s
  term walk) keeps a reviewed list of the modules whose proofs do (2026-11-18, replacing a text
  search that missed three: `Proof/fmt/Errorf{Errs,Strs,Any}.lean`).
- **Proposed (general; record only, nothing changed in Perennial).** (1) Make `Errorf_unfold` not a
  field of `fmt.Assumptions` (a separate, explicitly imported instance, or none: `fmt.Errorf`
  trusted with its spec only), so that only Perennial's own `fmt.Errorf.wp_proof` unfolds the model;
  (2) later, model `%w` (a `*fmt.wrapError` with `Unwrap`, its message the formatted string) and the
  arguments' formatting-method calls, with a spec taking the methods' specs (`fmt.argOk`-like).
- **Status.** Recorded only.

## 2026-11-17: `Sprintf`'s `%p` (bbolt's `(*Options).String`, S2 of `notes/bbolt-integration-plan.md`)

- **Missing.** No spec of `fmt.Sprintf` (Perennial's `wp_Sprintf` over `ArgsWf`, this repository's
  `Spec/fmt/Sprintf*.lean` over `fmt.argOkAt`) admits `%p` of a func or of a pointer: `ArgWf` takes predeclared basic
  types and named integers only, and `argOkAt` asks the same under a verb that is not a method verb. Go's `%p` prints
  the pointer's address (`fmt/print.go`, `fmtPointer`), calling no method and reading no memory. bbolt's
  `(*Options).String` formats its `OpenFile` and `Logger` with `%p`.
- **Workaround here.** `bbolt.Options.String.wp_proof` stays a trust-boundary axiom (now over the translated
  `Options`' points-to); no new axiom.
- **Proposed.** `ArgWf` (or a verb-indexed variant) admitting a func, pointer, map, channel or unsafe-pointer value
  under `%p`, with the model's output arbitrary (`other`); a `%s` of a `Stringer` (`time.Duration`) then needs
  `fmt.argOkAt`'s method-verb disjunct only.

## 2026-11-18: no bound on the iterations of a range loop over a string (`fs.FileMode.String`, S3g)

- **Missing.** `go.runes s` (`goose/model/strings/Base.lean`) has no length lemma: a proof whose loop
  body indexes a buffer by the iteration count (`FileMode.String`'s `buf[w]`, `w` at most the runes
  seen) needs `(go.runes s).length ≤ s.length`.
- **Workaround here.** Private `runesFrom_length_le`/`runes_length_le` in
  `Proof/io/fs/FileMode__String.lean` (an induction on the fuel).
- **Proposed change.** Those two lemmas beside `runesFrom_cons` in Perennial. Status: not proposed.

## 2026-11-19: `copy`'s count is stated as `sint.nat` (a connection as an `io.Reader`, phase 4 of `notes/dsverify-net-port-plan.md`, branch `net-kitlib`)

- **Missing.** `wp_slice_copy` (`Perennial/Golang/Theory/Slice.lean`) returns `n` with
  `sint.nat n = min vs.length vs'.length`: nothing excludes a negative `n` when both lengths are 0,
  though Go's `copy` returns `min(len(dst), len(src)) ≥ 0`. `net`'s `Conn.Read.spec` (whose model
  copies the read bytes into the buffer) inherits it (`ReadOut`: `sint.nat k = ...`), and
  `io.readerStream` (`Proof/io/ReaderStream.lean`, what `bufio.Reader`'s spec reads through) needs
  `sint.Z n = len ys`: a connection is not provably an `io.readerStream`.
- **Workaround here.** None yet: the law (a connection end with `recvTokL` is an `io.readerStream`)
  is not written. A local lemma proving `copy`'s count with `sint.Z` (from its body), then
  `ReadOut` with `sint.Z`, would do.
- **Proposed change.** `wp_slice_copy`'s post `sint.Z n = min vs.length vs'.length` (or
  `n = W64 (min ...)`). Status: not proposed.

## 2026-11-20: goose does not take a `go build -overlay` file (models of standard-library packages, phase 5.2 of `notes/dsverify-net-port-plan.md`, branch `models-rpc-http`)

- **Missing.** goose and proofgen load packages with golang.org/x/tools/go/packages, which parses the
  files `go list` names by reading them from disk. With `-overlay` in GOFLAGS, `go list` applies the
  overlay but go/packages then reads the real files (type-checking the original source) and cannot
  open a file the overlay adds (tried: "zz_model.go: no such file or directory"). go/packages has
  its own `Config.Overlay` (file contents by path), which goose does not set.
- **Who.** The models of standard-library packages (`models/net/rpc`, `models/net/http`): the
  standard library cannot be replaced by a module, so a model build substitutes files.
- **Workaround here.** `models/goroot.py farm`: a GOROOT of symbolic links whose modelled packages'
  Go files are the models'; `etc/goose.py` runs goose with `GOROOT` set to it for a project with
  `std_models` (project `models-net`).
- **Proposed change.** goose and proofgen take `-overlay FILE` (the go command's JSON format), read
  it into `packages.Config.Overlay` and pass `-overlay` in `BuildFlags`, so one overlay file serves
  `go build`, `go test` and the translation. General (any project translating patched sources),
  small.
- **Status.** Not proposed yet.

## 2026-11-18: `translate_types` refuses a struct with a field of a cross-package generic alias (grpc's `health.Server`)

- **Missing.** grpc's `health.Server` stays axiomatized (`sorry -- axiomatized type`) because the type of
  one of its fields, `grpc_health_v1.Health_WatchServer`, is a generic type alias of another package
  (`= grpc.ServerStreamingServer[HealthCheckResponse]`), which Goose's `translate_types` does not
  translate. So `health.Server.SetServingStatus` and the `testEmbeddedByValue` check of
  `grpc_health_v1.RegisterHealthServer` cannot be stepped through.
- **Workaround here.** The health server's methods stay trust-boundary axioms over `grpcHealthSrv`.
- **Proposed change.** Goose: translate a field whose type is a (cross-package) alias of an
  instantiated generic type, as the instantiated type. Status: not proposed.

## 2026-11-18: `errors.As`'s spec does not constrain its result (apimachinery's `IsTimeout`/`HasStatusCause`)

- **Missing.** Perennial's `errors.As.spec` (`Perennial/Spec/errors/As.lean`) returns any boolean and
  says nothing of the target it writes, so a caller's result that depends on it cannot be proved from
  the real code: k8s apimachinery's `apierrors.IsTimeout`/`HasStatusCause` (`errors.As(err, &status)`
  then a field of the status) stay axioms. (See also "`errors.Is`/`errors.As` at non-pointer targets
  and for leaves" above.)
- **Workaround here.** ~~Their specs stay trust-boundary axioms.~~ Since prove-k8s2 (2026-11-20) the four
  checks (and `IsTooManyRequests`, `SuggestsClientDelay`) are proved over their bodies, over one narrow
  local axiom, `errors.AsNoMatch` (`Spec/errors/AsNoMatch.lean`: `false` and the target unchanged for
  `nil`, a non-matching leaf, or a one-level wrapper unwrapping to one), which also replaced
  `errors.AsLeafTy` (`notes/axiom-review/asnomatch.md`).
- **Proposed change.** An `errors.As` spec that, for a leaf error (no `Unwrap`, no `As`), returns `true`
  exactly when the error's dynamic type is the target's element type (or implements it, for an
  interface target), and then stores the error's value into the target; and the no-match walk of
  `AsNoMatch` (any depth). Status: not proposed (found by the refimpl session, 2026-11-18).

## 2026-11-20: Goose cannot name another package's type alias in a struct field (klog's `Logger`, k8s `watch`'s watchers)

- **Missing.** `typeNameable` (`goose/lean_types.go`) rejects every alias declared in another package
  ("an alias that is not translated is declared opaque without a descriptor"), even one that package
  translates (klog's `Logger = logr.Logger`, translated as `Logger.ty := logr.Logger.ty`): a struct
  with a field of such a type is declared opaque. Function bodies are not affected (client-go's
  `features` allocates a `klog.Logger` local). `apimachinery/pkg/watch`'s `FakeWatcher` and
  `RaceFreeFakeWatcher` (`logger klog.Logger`) therefore stay opaque even with klog, logr and `sync`
  imported, and their `var _ Interface = &FakeWatcher{}` initializers cannot be stepped through.
- **Needed by.** `Perennial.k8s_io.apimachinery.pkg.watch.opaqueInitsOk` (prove-k8s2's item 4; the
  package's other initializers, `DefaultChanSize` and the `var _` of `Recorder`, `ProxyWatcher` and
  `MockWatcher`, translate).
- **Workaround here.** The axiom stays.
- **Proposed change.** Goose: name a foreign alias by its target (`types.Unalias`) when the target is
  nameable (its package imported), in both `typeNameable` and the Lean type of a field; or emit an
  `abbrev` Lean type for each translated alias and accept foreign aliases whose package translates them.
  Status: not proposed.

## 2026-11-19: `wp_slice_make3` does not say the slice is not `nil` (k8s 7g, `toEventReference`)

- **The gap.** Perennial's `wp_slice_make3` gives the new slice's points-to and capacity but not
  `sl ≠ slice.nil`, which Go guarantees for `make([]T, n, c)` (and which a caller comparing the result
  with `nil`, here `reflect.DeepEqual` in the k8s checker, needs).
- **Worked around locally.** `wp_slice_make3_nn` (`Proof/.../k8s/etcd3/correctness/WatchLemmas.lean`): a
  copy of `wp_slice_make3`'s proof with the extra conjunct.
- **Proposed (general).** Strengthen `wp_slice_make3`'s post with `⌜sl ≠ slice.nil⌝` (a stronger post,
  no premise). **Status.** Recorded only.

## 2026-11-19: closure values and their captured cells (k8s 7g, `realCheck`)

- **The gap.** Nothing relates a closure value (`GoFunc`) to the cells it captured: two WP specs of one
  closure give no pure agreement of what they are about. `realCheck`'s porcupine model needs it (two
  operations with the same `Request` value, i.e. the same `validateFor`/`tryUpdateFor` closure, step alike).
- **Worked around locally.** `Proof/.../k8s/etcd3/ClosPin.lean`: `exprVals` (the leaf values of an `Expr`) and
  pins at the indices of the translated bodies (`validatePin`, `tryUpdatePin`), proved by the closures' specs.
- **Proposed (general).** A Perennial notion of a closure's captured cells (e.g. `func.captures f ls`, produced
  by `wp_auto` when it evaluates a `Lam` under allocated variables), with agreement for equal values.
  **Status.** Recorded only.

## 2026-11-19: `GMap.ofList`'s docstring says the opposite of its definition (k8s 7g, `initialModel`)

- **The gap.** `Perennial/Std/GMap.lean`: `ofList` and `listToMap` are documented as "later bindings win",
  but `ofList ((k, v) :: l) = insert k v (ofList l)` inserts the head last, so the FIRST binding of a key wins.
- **Worked around locally.** None needed: `initialModel`'s spec takes distinct store keys
  (`(st.items.map (storeKeyL ∘ key)).Nodup`), so the order does not matter there.
- **Proposed (general).** Fix the two docstrings ("the first binding of a key wins"); documentation only.
  **Status.** Recorded only.

## 2026-11-20: `≤u` has no transitive instance (a named type whose underlying is another named interface; branch `prove-k8s`)

- **The gap.** `go.UnderlyingEq` (`≤u`, `Perennial/Golang/Theory/PostLifting.lean`) has only the
  reflexive instance and one `<u` step (`unfold_to_underlying_eq`), unlike `↓u` (`is_underlying_unfold`
  chains). So converting a value to an interface type declared as another named interface (apimachinery's
  `type Codec Serializer`) does not step: `convert_to_interface` needs `Codec.ty ≤u go.InterfaceType _`,
  two `<u` steps away.
- **Worked around locally.** The one place it is needed (`unstructured`'s initializer,
  `UnstructuredJSONScheme runtime.Codec = unstructuredJSONScheme{}`): a local `haveI` of the two-step
  instance (`etc/gen-init.py`, `Proof/k8s_io/apimachinery/pkg/apis/meta/v1/unstructured/Init.lean`).
- **Proposed (general).** A transitive instance `[t <u t'] [t' ≤u u] : t ≤u u` (as for `↓u`; `<u` is
  directed, so search terminates). **Status.** Recorded only.

## 2026-11-20: `time.After` and the timers have no clock content (clockwork's real clock)

**Done (2026-11-21, prove-clock; Perennial `2a3d3f7d1`):** Perennial models the runtime's monotonic
clock (a model-only cell allocated by `asynctimerchan`'s trusted initializer, readings a CAS loop
that only advances it), `time.After` waits for it, `time.clockLb n` is its lower bound, and
`time.After.spec` gives `T ≥ n` and values carrying `Ψ T` derived from `clockLb (T + d)`
(`time.After.spec_pkgInit` is the old shape). clockwork's axioms are definitions over it.
`runtimeNano`/`runtimeNow`/the other timers still read arbitrary values (future work: their specs
would take `isPkgInit time`).

- **The gap.** Perennial's `time.After(d)` spec gives a bag of times with no logical content
  (`isChanBag γ ch (fun _ => True)`), and `time.Now` arbitrary readings; there is no ghost clock that
  a receive on `After`'s channel bounds from below. The model (`TrustedCode/time.lean`) agrees: `NewTimer`'s
  goroutine sends `arbitraryTime` at once, whatever `d`, and `runtimeNano`/`runtimeNow` return arbitrary
  integers. clockwork's `NewRealClock` (`After` is `time.After`) therefore cannot be proved to give
  `clockwork.clockOk` (`After`'s values come only once `clockLb γc (T + d)`), and its ghost predicates
  (`clockLb`, `stampAt`, `realClock` and their laws, 9 axioms with `NewRealClock.wp_proof`) stay axioms.
- **Re-checked (prove-b64clock, 2026-11-20).** etcd uses `NewRealClock` (`v3compactor.New`), `Clock.Now`
  and `Clock.After` (`periodic.go`, `revision.go`), nothing else. clockwork v0.5.0's real clock is thin
  wrappers (`clockwork.go`: `After` is `time.After(d)`, `Now` is `time.Now()`, the rest likewise), so with
  clock content in Perennial's `time` specs, `NewRealClock` is a short proof over translated bodies. Over
  the current model no definition of `clockLb`/`stampAt` makes `NewRealClock` provable and keeps time
  content: `After`'s channel delivers without the model's clock advancing, so `clockLb (T + d)` must hold
  for every `d` without time passing, i.e. be trivial (`clockLb := True`, `stampAt P T := P`), which empties
  the compactor's results (C1's "at least `period` old") of their time content. So it needs this change.
- **Worked around locally.** The clockwork axioms (`Proof/github_com/jonboulle/clockwork/Defs.lean`).
- **Proposed (concrete).** A monotonic ghost clock in Perennial's `time`, the clock that
  `runtime.nanotime` reads (the source of `Time`'s monotonic reading and of the timers' `when`):
  1. *Model* (`TrustedCode/time.lean`): a model-global cell `monoNow : w64` (allocated by `time`'s trusted
     initializer). `runtimeNano` advances it by an arbitrary non-negative amount (a CAS loop on
     `ArbitraryInt`) and returns it; `runtimeNow`'s monotonic component is a `runtimeNano` reading (its wall
     component stays arbitrary: the wall clock jumps). `NewTimer(d)` reads `start := runtimeNano()` before
     forking, and its goroutine spins `for runtimeNano() < start + max(d, 0) {}` before each send (Go's
     `when(d)`, `time/sleep.go`; partial correctness, so the spin's termination is irrelevant); `After` is
     `NewTimer(d).C` as now; `Sleep(d)` spins the same way; `NewTicker(d)`'s k-th send waits for
     `start + k·d`. Faithful because Go's runtime fires a timer only once `nanotime() ≥ when`
     (`runtime/time.go`, `timer.unlockAndRun`), and `nanotime` is monotonic.
  2. *Ghost state* (`Proof/time/Base.lean`): `isInit` gains `inv (∃ n, monoNow ↦ n ∗ mono_nat_auth γclk n ∗
     stampsAuth γst n)`, `γclk` a fixed name (from `time`'s `isPkgInit`). Exported:
     `time.clockLb n := mono_nat_lb γclk n` (persistent; `clockLb_le`; `clockLb_zero`), and
     `time.stampAt P T` (persistent): `∃ γ, savedProp γ (□ P) ∗ stamp γst γ T`, where `stampsAuth γst n` is a
     ghost map of stamps all at times `≤ n`, inserted only by the model's clock reads at the current `n`
     (so a stamp cannot be made up afterwards: `stampAt_intro` is no law), with `stampAt_elim` (`P` back,
     under a later from the saved prop's agreement) and `stampAt_clockLb`. Iris-Lean has both pieces
     (`Iris/BI/Lib/MonoNat.lean`, `Iris/Instances/Lib/SavedProp.lean`).
  3. *Specs* (strengthened posts; the one weakened premise is `isPkgInit time`, which `After`, `NewTimer`,
     `NewTicker`, `Sleep` and `AfterFunc` would need to reach the invariant; their callers here hold it:
     the `examples/raft/kv*` replicas' `sleep`/`tick`, the etcd examples' `holdToken`/`stop`/`check`, the
     leases' `MainLinked`): `Now` returns `t` with `∃ m ≥ n, clockLb m` (`n` any bound the caller holds)
     and `t`'s monotonic reading `m`; `After(d)` takes `clockLb n` and `□ P` and returns `∃ T ≥ n,
     stampAt P T ∗ isChanBag γ ch (fun _ => clockLb (T + sint.Z d))`, likewise `NewTimer`'s `C`;
     `Sleep(d)` returns `clockLb (T + d)`; optionally `Time.Sub` of two monotonic times is the difference of
     their readings (which would also give the compactor's first sample, timed by `Now()`, its full bound).
  4. *Here*, after the pin bump: `clockwork.clockLb γc n := time.clockLb n`, `stampAt γc P T := time.stampAt P T`
     (the clock name unused: `realClock` any name; etcd has no fake clock), their laws theorems; translate
     `realClock`'s `Now`/`After` and `NewRealClock` (`Code/github_com/jonboulle/clockwork.toml`) and prove
     `NewRealClock.wp_proof`: the 9 axioms go, `clockOk` and every compactor statement unchanged. (The
     package's initializer: `keyClock` is translated since 2026-11-20; `ErrFakeClockDeadlineExceeded`'s
     `fmt.Errorf("...: %w", ...)` stays in `opaqueInitsOk` until Perennial's `Errorf` models `%w`.)
- **Remark (soundness, re-read 2026-11-20).** The axioms are true of clockwork v0.5.0's real clock but for
  one corner: Go's `when(d)` saturates at `maxWhen = 2^63 - 1` (`time/sleep.go`), so for `T + d ≥ 2^63`
  the timer fires at `2^63 - 1` ns while `clockOk` promises `clockLb (T + d)`; reachable only after 292
  years of monotonic time. The proposal's model should saturate the same way (the posts then say
  `clockLb (min (T + d) (2^63 - 1))`, or premise `T + d < 2^63`).
  **Status.** Proposed; for the user to sequence (a Perennial change: model, ghost state and specs).

## 2026-11-20: `time.Duration.Seconds` is names-only (x/time/rate's `Every`)

- **The gap.** `Duration.Seconds` (`float64(sec) + float64(nsec)/1e9`) is not translated in Perennial's
  `time`, and a float constant (`rate.Inf = Limit(math.MaxFloat64)`) translates opaque, so
  `rate.Every` (`1 / Limit(interval.Seconds())`) cannot be stepped; its axiom stays.
- **Proposed (general).** Translate `Duration.Seconds` (and `Minutes`, `Hours`) over the uninterpreted
  `FloatOps`; float constants as their bits. **Status.** Recorded only (prove-smalllibs).

## 2026-11-20 · Deleting from and clearing a nil Go map

The WAL lock-release loop deletes a file from a map that is allocated only when
recovery encounters an old segment name. At Perennial pin `c44b74871`,
`delete_map` checks the key and then reads the map at its address. On nil the
read gets stuck. The sibling `clear_map` similarly attempts a store to nil.
On the builder, Go returned normally for both operations on a nil
`map[any]int` with a valid key and panicked for `delete(m, []int{1})`.

Perennial commit `15145e014` checks the key before testing for nil in delete
and returns immediately on nil in both builtins. The map length and lookup
rules already handle the nil map at the builtin boundary. The WAL verification
needs the valid-key case for a pointer key. The WAL release proof passed against the merged commit. [Perennial PR #645](https://github.com/mit-pdos/perennial/pull/645)

The Grove pin is `0b791a28f`, the reviewed change cherry-picked onto Grove's previous Perennial revision `c44b74871`. The intervening upstream translation of `reflect.Type` changed instance selection in 32 trust collections. The backport keeps those collections comparable.

## 2026-11-21: `time.Unix` is names-only (zap's `_minTimeInt64`/`_maxTimeInt64`)

- **The gap.** Perennial's `time` translates `Now` and the `Time` methods but not `Unix` nor `unixTime`
  (`time.go`: the seconds/nanoseconds normalization, then `Time{uint64(nsec), sec + unixToInternal, Local}`),
  so zap's package variables `_minTimeInt64 = time.Unix(0, math.MinInt64)` and `_maxTimeInt64` cannot be
  stepped: they stay in zap's `opaqueInitsOk` (prove-initleft, which translated zap's other variables).
- **Proposed (general).** Translate `Unix` and `unixTime` (as `Now`, which reads `Local` too) and prove
  `time.Unix.spec` (some `Time`, no panic: the divisions are by the constant `1e9`). **Status.** Recorded only.
  (srvloops2, 2026-11-21) **Done**: Perennial's pin `c8e356cb1` has `Unix` and `time.Unix.spec`; zap's two
  variables are translated and in zap's fact (`Proof/go_uber_org/zap/PkgInit.lean`, `etc/gen-init.py`).

## 2026-11-21: `Time.Location` is names-only (`zap.Time`, `ensureLeadership`'s debug log)

- **The gap.** `zap.Time(key, val)` builds its field from `val.UnixNano()` and `val.Location()`; Perennial's
  `time` did not translate `Time.Location` (`l := t.loc; if l == nil { l = UTC }`), so `zap.Time` had no
  provable spec, and `EtcdServer.ensureLeadership` (which logs `zap.Time` twice) stayed an axiom.
- **Change (general).** `Time.Location` translated, `time.Time.Location.spec` (some `*Location`, `t.loc` when not
  nil) proved over `UTC`'s global, held by time's `isInit`. **Status.** Landed on Perennial `lean` as
  `7103946b3` (2026-11-21, srvloops2), in the pin since `5dab16ec2`: with it
  `zap.Time.wp_proof` and `EtcdServer.ensureLeadership.wp_proof` (written and checked against it but the
  `Location` call, branch `prove-srvloops2`'s follow-up) retire `EtcdServer.ensureLeadership.wp_proof`.

## 2026-11-21: Goose emits no field steps for a trusted struct layout (`os.file`, `os.fileStat`)

- **The gap.** goose writes a translated struct's field steps (`get_f`/`set_f`: `StructFieldGet`/`StructFieldSet`
  on its underlying struct type) into `T.TypeAssumptions`, hence into its package's `Assumptions`, which every
  closed statement binds through its program's package. A trusted struct (its layout in `TrustedCode`, as
  `os.file`'s and `os.fileStat`'s in `TrustedCode/os.lean`) gets none, and the semantics has no generic step
  for a field of a `go.StructType`. So `TrustedCode/os.lean` states them by hand as two classes,
  `os.file.FieldAssumptions`/`os.fileStat.FieldAssumptions`, which every closed statement reaching `os`'s
  files binds separately (`mvccfull`, `mvccrand`, `bboltfs`, `walfs`, `crashlog`; since wal-nostorageok,
  2026-11-21, also `etcd_robust`/`etcd_safe`, `etcd_leaseexpiryN`, `k8s_robust`/`k8s_safe`, in place of the
  premise `rnNewStorageOk`; since the single-process renames, 2026-11-23, their `_single_process` names; and
  `putget_safe`'s member boot `member_boot`, with `putget_safe_of_s2` taking them as its hypothesis `HOs` while
  `putget_safe.spec` binds neither them nor `rnNewStorageOk`: to be settled by etcd-dist, 2026-11-24).
- **Proposed (general).** A Goose configuration entry giving a trusted type's layout (field names and types),
  from which goose emits the same `get_f`/`set_f` fields into `T.TypeAssumptions`; the hand-written classes
  then go, and the closed statements lose the two binders. **Status.** Recorded only (option (B) of
  `questions.md` Q1, wal-nostorageok).
  `Location` call) retired `EtcdServer.ensureLeadership.wp_proof` (2026-11-22, `prove-srvloops2b`).

## 2026-11-21: Goose refuses unnamed struct types with field tags (v2stats' `ServerStats`)

- **The gap.** Goose refused an unnamed struct type whose fields have tags (`glangType`, `anonStructOf`,
  `translate_types`' `util/autotypes.go`): tags are part of such a type's identity in Go and `go.field_decl`
  had no tag, so dropping them would identify types Go distinguishes. etcd's `v2stats.serverStats.LeaderInfo`
  is one, so `NewServerStats` and `ServerStats`' `RecvAppendReq`, `SendAppendReq`, `BecomeLeader` were
  trust-boundary axioms (and `serverStats` an opaque type).
- **Proposed (general).** mit-pdos/perennial#651 (the design), PR mit-pdos/perennial#655, revised after
  upamanyus' review (2026-11-22): a tag on every field declaration, as Go's `FieldDecl = (IdentifierList Type |
  EmbeddedField) [Tag]`: `go.field_decl.Field`/`Embedded name type tag` (the empty tag when there is none, which
  Go does not tell from an absent one), with `FieldDecl`/`EmbeddedField name type` the `match_pattern`
  shorthands for the untagged field, which goose writes as before; tagged fields of unnamed struct types are
  written `Field name type "tag"`. The semantics, `Countable`, the type fingerprint and the struct tactics ignore
  the tag. A defined struct type's underlying type stays untagged, and no tag-ignoring conversion rule: such
  conversions are stuck (Perennial's `docs/KNOWN_LIMITATIONS.md`). Only v2stats has tagged fields in this
  repository's translations. **Status.** PR open (head `fdce65a04`); etcd-grove's side on
  `prove-ps2-v2stats/2026-11-21`, regenerated with it (`etc/goose.py --perennial`) and its v2stats and rafthttp
  modules built against it (`--packages`); waits for the pin bump.

## 2026-11-20: goose imports a vendored package by its import path (the net/http model, phase 5.2 of `notes/dsverify-net-port-plan.md`, branch `models-rpc-http-lean`)

- **The gap.** net/http imports `golang.org/x/net/http/httpguts`, which the toolchain vendors as
  `vendor/golang.org/x/net/http/httpguts`. goose translates that package, and names its declarations,
  by its package path (`Net.Code.vendor.golang_org.x.net.http.httpguts`, namespace
  `Perennial.vendor.golang_org.x.net.http.httpguts`), but the importing file's `import` line uses the
  import path (`Net.Code.golang_org.x.net.http.httpguts`), a module that does not exist; and its `imports`
  filter (`Code/**.toml`) matches the import path too.
- **Worked around locally.** Project models-net's lean root `golang.org/x/net/http/httpguts=Net` and two
  hand-written forwarding modules, `Net/{Code,GeneratedProof}/golang_org/x/net/http/httpguts.lean`
  (one `public import` each of the vendored translation); `Net/Code/net/http.toml` lists both paths in
  `imports`.
- **Proposed (general).** goose emits the import of a vendored package by its package path (the
  `types.Package.Path()` of the resolved package, as it already does for the names). Small, general
  (any translation of a standard-library package that imports a vendored one: net/http, crypto/tls, ...).
  **Status.** Recorded only.

## 2026-11-20: goose refuses a named type declared over `rune` (the encoding/json model, `Delim`)

- **The gap.** `type Delim rune` (Go's encoding/json) fails: "[unsupported]: Unknown basic type rune"
  (`goose/types.go`, `basicLeanType`), though `rune` is an alias of `int32`, which goose takes.
- **Worked around locally.** The model (`models/encoding/json/v2_stream.go`, marked MODEL) spells it
  `type Delim int32`: the same type in Go (an alias), so no program observes a difference.
- **Proposed (general).** Map the predeclared alias `rune` to `int32` (and `byte` to `uint8`, if not already)
  in `basicLeanType`. **Status.** Recorded only.

## 2026-11-21: extension state access at generation start (`goose_crash_adequacy`; the WAL tester, branch `wal-safe`)

- **Missing.** `goose_crash_adequacy`'s `Hwp` (`Perennial/GooseLang/CrashAdequacy.lean`) makes each
  generation's WP and crash frame from `P` and `threadTok` alone. It cannot touch the extensions' local
  interpretation before the WP, though the adequacy proof holds the state interpretation there (after
  `goose_init`, and after `goose_crash_step`). The Linux file extension's switch to its shared mode
  (`wp_osShareE`) needs that interpretation, so a program switches at its first step. Its crash frame
  is fixed before that, gets no later (crashes need not be separated by steps), and so can take nothing
  the switch made: not the invariants a client allocates in the shared mode (the WAL tester's `TInv`,
  `walInv`, `durInv`). A crash between generation start and the switch is unprovable for such a client.
- **Worked around locally.** `GooseLang/Ext/Fs/CrashAdequacyAcc.lean`: a copy of `goose_crash_adequacy`
  (with `_blang` and `goose_crash_preservation`, at Perennial `d648cfe22`) whose `Hwp` is given
  `∀ w, extsLocalCtx w ={⊤}=∗ extsLocalCtx w ∗ (WP ∗ crash frame)`, one update of the extensions' local
  interpretation (`bstate_extsLocal_acc`). Over it, `GooseLang/Ext/Fs/AdequacyShared.lean`'s
  `fsSQ_crash_adequacyShared` switches every generation before its WP. Untrusted, and `#print axioms` is
  standard. No statement of any closed theorem changes.
- **Proposed (general).** The same change in Perennial's `goose_crash_adequacy`, and likewise
  `goose_adequacy`: `Hwp` takes the extensions' local interpretation for one update. Existing callers
  adapt by ignoring it (`Hwp … $$ HP Htok` under an `iintro %w Hext; iframe Hext`). The repository's copy
  then goes.
- **Status.** Worked around locally (2026-11-21); proposed only. The Perennial branch is for later (the
  coordinator's (b3)).

## 2026-11-22: `errors-facts` re-cut as `errors-facts-2` (wal-safe session 11)

- **What.** The two `errors` commits of the 2026-11-14 entries above (`58e04c5c0`: `newVar` keeps the `errorString`'s
  field, `errors` records `ErrUnsupported`; `601b7fb5d`: `errors.Is`/`is` at comparable targets), cherry-picked onto
  Perennial `lean` `0e10295a1` as branch `errors-facts-2` (`94d5c61e5`, `98a9ca318`; worktree
  `/shared/perennial-errors-facts-2`), without the `errors.As` commit `7533cf64a` (#26/#29's area: the conflicts in
  `Proof/errors/Base.lean`/`Results.lean` were resolved by dropping its `AsFirst`/`wp_As_first`). The touched modules
  and the ten package Links that import them build (2107 jobs). **Not pushed** (the user pushes Perennial).
- **What it costs here.** Against a d648-based copy of the same two commits (`errors-facts-2-d648`, local only,
  manifest `/shared/tmp/manifest-ef2d.json`) the WAL cone breaks in three places, all `newVar`'s/`wp_New_errorString`'s
  extra conjunct (`x.[errorString, "s"] ↦□ msg`): `etc/gen-init.py`'s io/fs initializer, `errOk_newVar`, `closeAll`.
  Fixed on the local branch `wal-safe-errors`; the pin move must do the same across the tree (every `newVar`
  destructuring and every `as %x #M` of `wp_New_errorString` that uses `#M` as the `Error()` WP).
- **Status.** Branch ready for the user's push and Perennial's landing workflow; the pin move then goes through #9.
## 2026-11-21: no `Timeless` instance of `ownSliceCap` (the lessor's expiry notifier cell)

- **The gap.** `Perennial/Golang/Theory/Slice.lean` has `ownSlice_timeless` but no instance for
  `ownSliceCap`, so a queue (`queueAt`: a slice, its capacity, its items) in an invariant cannot be
  taken out from under `▷` by timelessness.
- **Worked around locally.** `lease.ownSliceCap_timeless'` (`Proof/go_etcd_io/etcd/server/v3/lease/NotifCell.lean`),
  by unsealing (`ownSliceCap_unseal`).
- **Proposed (general).** `instance ownSliceCap_timeless` beside `ownSlice_timeless`. **Status.** Recorded only.

## 2026-11-22: `wp_apply` turns a failed post-processing into a silent `sorry` (remote's `Serve`)

- **The gap.** Inside a `wp_for` body, `wp_apply wp_serveConn R c cn a sys op cd d tok $$ […]` fails in
  its post-processing (`wp_apply_post`) with "unknown free variable" (`tok`, a variable of the goal's
  context). `wp_apply +noauto` and `wp_apply_core` report the error; plain `wp_apply` reports none: the
  branch becomes a `sorry`, visible only as "declaration uses `sorry`" (and "this tactic is never
  executed"). A proof can thus look finished in an editor that hides warnings; `lake build` and
  `#print axioms` (`sorryAx`) still show it.
- **Worked around locally.** `wp_apply_raw`, then the steps by hand
  (`Net/Proof/.../lib/remote/Serve.lean`, with a comment).
- **Proposed (general).** `wp_apply` re-raises its post-processing's error instead of admitting the
  goal. **Status.** Recorded only.

## 2026-11-22: `sync.OnceFunc`'s spec says nothing of calling the function it returns (`hash/crc32`'s arch hooks, etcd-grove#14)

- **The gap.** `Perennial/Spec/sync/OnceFunc.lean` (the pins `d648cfe22` and `c14cca87a`, and Perennial
  `lean`'s head on 2026-11-22): `OnceFunc(f)` returns some `g` with postcondition `True`, and no spec says what calling `g`
  does (nor for `OnceValue`/`OnceValues`). `Once.Do` (`isOnce o P Q`) and `atomic.Bool.Load`/`Store`
  (`ownBool`) have specs; `OnceFunc` is translated with its body (`Once`, `wrapDeferRecover`).
- **Who needs it.** The fix of etcd-grove#14 that upamanyus approved: translate crc32's `MakeTable`,
  `update`, `castagnoliInitOnce`, `slicingMakeTable`, `slicingUpdate` and the package state, and trust
  only `archAvailableCastagnoli`/`archInitCastagnoli`/`archUpdateCastagnoli`. At go1.27.3,
  `castagnoliInitOnce` is `sync.OnceFunc(func() {...})` (`crc32.go:83`) and `MakeTable(Castagnoli)`
  calls it (`crc32.go:122`), so `MakeTable`'s proof needs what that call does.
- **Workaround here.** None: the work stopped on this gap (branch `crc32-arch-hooks/2026-11-22`, notes
  only). The trusted `MakeTable`/`update` of `0c72a382a7` stay, with the deviation their file header
  documents (a fresh table per `MakeTable`).
- **Proposed (general).** A spec of the returned function in `Once.Do`'s style: given `P` and
  `{P} f() {Q}` with `Q` persistent, `OnceFunc(f)` returns `g` with a persistent `isOnceFunc g Q`, and
  `{isOnceFunc g Q} g() {Q}` (a panicking `f` is excluded by `f`'s triple); proved over the translated
  `OnceFunc`. The same for `OnceValue(s)`, with the value.
- **The crc32 plan once it lands** (worked out statically, 2026-11-22):
  (a) The real code reads package globals (`castagnoliInitOnce`, `haveCastagnoli`, `castagnoliTable`,
  `IEEETable`), so the specs of `MakeTable`, `update`, `Update` and `digest.Write` gain the premise
  `isPkgInit pkg_id.hash.crc32`; their callers (the WAL's initializer, `pkg/v3/crc`'s `digest.Write`, mvcc's
  `newKVHasher` and `kvHasher.WriteKeyValue`) have to supply it. Otherwise the statements stay unchanged. (kaashoek
  on #14: the WAL proofs use crc32 only through these specs, so the WAL proofs are affected only by this
  premise.)
  (b) crc32's fact gains an invariant: `haveCastagnoli`'s `ownBool`, and, once it is true,
  `castagnoliTable ↦□ t ∗ t ↦□ castagnoliTableArr` plus `updateCastagnoli ↦□ u` with `u`'s WP computing
  `crc32c`. The once's `P` is the cells of `castagnoliTable`, `castagnoliTable8` and `updateCastagnoli`.
  `update` reads `castagnoliTable` only after `haveCastagnoli.Load()` is true (Go's `&&`).
  (c) The `tab == IEEETable` branch is impossible: `tab ↦□ castagnoliTableArr` agrees with `IEEETable`'s
  `↦□ ieeeTableArr`, which differs (`ieeeTableArr_ne`). The default branch is `simpleUpdate`, which has
  to be translated as well.
  (d) `slicingUpdate` equals `crcUpdate` of `t[0]` only by the slicing-by-8 identity, which follows from
  the table's linearity (`crcBit (a ^^^ b) = crcBit a ^^^ crcBit b`, for `bv_decide`).
  (e) Goose translates the hooks from `crc32_amd64.go` (`trusted` in `Code/hash/crc32.toml`). In Go,
  `archInitCastagnoli` is not a no-op: it fills `castagnoliSSE42TableK1/K2`, which only
  `archUpdateCastagnoli` reads. That is harmless because the model's `archUpdateCastagnoli` reads no
  table.
- **Status.** Resolved by Perennial #679 (`101637598`, the pin since 2026-11-22): `sync.OnceFunc.spec`
  returns a single-use update that, given `{P} f() {Q}` with `Q` persistent, gives the persistent
  `{True} g() {Q}`. The crc32 plan above is carried out on branch `crc32-hooks2/2026-11-22`, with two
  changes: (b)'s once has `Q = castagnoliReady` (the table set up) and `haveInv` is a separate
  invariant, opened by `update`'s `Load` and the once's `Store`; and (a)'s premise reaches past
  `pkg/v3/crc`'s `Write` (whose spec gains it) into the WAL's `walCrcTable` and `ownDecCrc`, which now
  hold `isPkgInit hash/crc32`. `internal/byteorder.LEUint32` is translated (project k8s-apiserver's
  `byteorder.toml`) for `slicingUpdate`.

## 2026-11-22: `math.Float64bits` is names-only (`zap.Float64`, `Client.roundRobinQuorumBackoff`)

- **The gap.** Perennial's `math` translation has `Float64bits` (and presumably `Float64frombits`) as names
  only, so zap's `Float64(key, val)` (`Field{..., Integer: int64(math.Float64bits(val))}`) has no spec, and
  `clientv3.Client.roundRobinQuorumBackoff`'s closure, which logs `zap.Float64("jitterFraction", ...)`,
  stays a trust-boundary axiom (its other callees, `Endpoints`, `GetLogger`, `zap.Uint`/`Duration`,
  `Debug`, `jitterUp`'s `rand.Float64` and float operations, have specs).
- **Worked around locally.** Not: the axiom stays (prove-ps2-client, 2026-11-22).
- **Proposed (general).** mit-pdos/perennial#675 (prove-ps2-succ's, in review) translates `Float64bits` and
  `Float64frombits` with specs. **Status.** #675 merged and pinned (`74471ecd8`, 2026-11-22); the axiom can now be proved.

## 2026-11-22: `%+v` of a map is arbitrary in the `fmt` model (`clientv3.streamKeyFromCtx`)

- **The gap.** `SprintfOut` formats `%s`/`%v` of strings and the integer verbs; any other directive's
  output is arbitrary (`SprintfOut.other`), so `fmt.Sprintf("%+v", map[string][]string(md))` (the watch's
  stream key) has no determined result, and `streamKeyFromCtx`'s spec (the key is a function of the
  outgoing metadata, `streamKeyOf`) is unprovable over it.
- **Proposed (general).** `%v`/`%+v` of a map: Go prints `map[` then the entries sorted by key (`fmt`'s
  `internal/fmtsort`), `k:v` separated by spaces, then `]`. **Status.** Recorded only.

## 2026-11-22: extension state access at generation start, distributed (`goose_dist_mixed_crash_adequacy`; etcd-dist D3, branch `dist-crash-bridge`)

- **Missing.** The distributed counterpart of the 2026-11-21 entry "extension state access at generation
  start" (branch `wal-safe`, `goose_crash_adequacy`). In `Perennial/GooseLang/DistAdequacy.lean`, a
  crashing node's generation is made by `BootWp` (`Hwp`: `P i L -∗ threadTok ={⊤}=∗ WP ∗ crashFrame`),
  its first one through `nodeStart` and `goose_nodes_init_gen`, and a stable node's by `nodeWpBody`;
  none of them can touch the node's extensions' local interpretation, though the proof holds the node's
  state interpretation at each point (`goose_nodes_init_gen` after allocating `L`; `dist_crash_node`
  after `goose_crash_step`, its `Hσ`). So a crashing machine over the Linux file extension cannot switch
  to the shared mode (`treeCtx_switchG`) before its WP, and its crash frame cannot take what the shared
  mode allocates. The bridge `robust_of_netFsBoot` (`Net/Statement/NetFsBridge.lean`) is therefore in
  the legacy mode only; D4 (etcd's bundle, shared-mode generations) needs the change.
- **Proposed (general), with the single-node one.** `BootWp`'s conclusion becomes
  `P i L -∗ threadTok ={⊤}=∗ ∀ w, extsLocalCtx (L := L) w ={⊤}=∗ extsLocalCtx (L := L) w ∗
  (gooseWptp [e] … ∗ crashFrame T es P i L)`, and so does `goose_dist_mixed_crash_adequacy`'s `Hwp`
  (and `goose_dist_crash_adequacy`'s); `nodeWpBody` likewise for stable nodes. In `dist_crash_node`, apply
  it to the node's part of `Hσ` before `bstateInterp_split` (with `wal-safe`'s `bstate_extsLocal_acc`); in
  `goose_nodes_init_gen`, where the node's `nodeInterp` is made. Callers adapt by ignoring it
  (`iintro %w Hext; iframe Hext`). No statement of an adequacy theorem's conclusion changes.
- **Not worked around** (D3's scope: record and stop): a local copy would duplicate `dist_soundness`,
  `goose_nodes_init_gen`, `dist_crash_node` and the mixed theorem (several hundred lines of
  `DistAdequacy.lean`); D4 decides between the copy and waiting for the Perennial change.
- **Status.** Proposed only (2026-11-22). To be designed with the single-node change as one Perennial
  branch.

## 2026-11-22: goose `[[skip]]` cannot name a blank variable of a cgo-generated file (`net`; #23, branch `prove-ps2-skip/2026-11-22`)

- **Limitation.** perennial#669 names a blank package variable by `"_@file.go:L"`
  (`declfilter.BlankName`, `blankNameRx = ^_@[^/:@]+\.go:L$`), and a package that skips one must
  list all of them. `net` (translated with cgo) has a blank in a cgo-generated file, which the build
  cache names by a hash without `.go` (`var _ syscall.Errno`, reported as
  `_@1c315fb5…d355-d:15`): goose demands that name be listed, and the config parser refuses it.
- **Workaround here.** `net`'s blank variables are not skipped (its other variables are): its four
  `«_».init`s stay in `net.opaqueInitsOk`.
- **Proposed.** Name a blank of a generated file by the position its `//line` directive gives (the
  cgo source, `cgo_unix_cgo.go`), or accept the build-cache name (any base name) in `blankNameRx`.
- **Status.** Not filed yet.
**Update (2026-11-22, kvraft's top level, branch `kvnet-proof`):** kvraft needs, besides the extensions' local
interpretation before each generation's WP, **one later credit in the crash obligation** (`£ 1`, or a step): the
crash opens the generation's file invariant (allocated at the boot) and must take its contents (raft's sealed
`raftState`, `kdFileState`) without the later. The coordinator routed both to a Perennial session (branch
`crash-genstart`: PR mit-pdos/perennial#683, awaiting review; its exact shapes are in `TopBridge.lean`'s header). kvraft's proof states the bridge it expects as `RobustOfNetFsBootG`
(`KvRaft/Proof/.../kvraft/TopBridge.lean`) and uses it as a hypothesis until then; its boot and crash lemmas
(`TopBoot.lean`: `kvGen_boot`, `kvGen_crash`) are proved against those shapes.

## SPSC receive that keeps the consumer after the close; `go.IntoValInj Unit` (prom-registry, 2026-11-22)

- **Limitation.** `wp_spsc_receive` (`Chan/Idioms/Spsc.lean`) hands the consumer token to the invariant on
  the receive that sees the channel closed and drained (taking `R`), so no later receive can be proved.
  client_golang's `(*Registry).Register` receives again after its loop saw the close (its deferred
  `for range descChan {}`).
- **Workaround here.** `Proof/github_com/prometheus/client_golang/prometheus/SpscPeek.lean`:
  `EtcdGrove.spsc_rcv_au_peek`/`wp_spsc_receive_peek`, a copy for a persistent `R` whose closed case
  returns `R received ∗ spscConsumer γ received` (R duplicated, put back).
- **Proposed general fix.** The same lemma in Perennial's `Spsc.lean` (for `[∀ l, Persistent (R l)]`).
- **Also:** Perennial has no `go.IntoValInj Unit` instance (maps of `struct{}` values need it for
  `ownMap_agree`); a local instance is in `RegInv.lean` (`unit_intoValInj`). Proposed for Perennial's
  `IntoValInj` instances. Status: proposed only.
## 2026-11-22: two facts of Perennial's channel idioms proved locally (net/rpc client, branch `models-rpc-client`)

- **Limitation.** The future idiom (`Golang/Theory/Chan/Idioms/Future.lean`) fulfils a promise only
  by a blocking send (`future_fulfill_au`, `wp_future_fulfill`); Go's `net/rpc` `Call.done` fulfils it
  by a non-blocking one (`select` with a `default`). And nothing says two `isChan` of one channel
  agree on its capacity (a channel made then turned into a future by `start_future` loses its names).
- **Workaround here.** `future_fulfill_nb` (`Net/Proof/net/rpc/Call__done.lean`: the future's
  fulfilment as `nonblockingSendAuInner`, the `Buffered` and `RcvPending` cases of
  `future_fulfill_au`) and `isChan_cap_agree` (`Net/Proof/net/rpc/Client__Call.lean`, from the
  `cap` field's persistent points-to).
- **Proposed.** Both in Perennial, next to `future_fulfill_au` and `isChan_not_null`; or
  `start_future` stating the future's channel names (`γmf.chanName = γ`).
- **Status.** Not filed yet.

## 2026-11-23: `errors.New.spec` does not say its result implements `error` (net/rpc client, branch `models-rpc-client`)

- **Limitation.** `errors.New.spec` (`Perennial/Spec/errors/New.lean`) returns some `err : GoInterfaceOk` with
  `IsPointerError err` (a pointer type, any `T`) and its `Error()`. A caller that passes the error on as
  `errAny` (`models_lab/Errors.lean`: its dynamic type in `error`'s type set,
  `go.typeSetContains err.ty go.error`) cannot show it: the spec leaves the type open.
- **Workaround here.** `wp_errors_New'` (`Net/Proof/net/rpc/Errs.lean`, since 2026-11-23 shared with the server; first in `Client__input.lean`): the same triple with the
  result `interface.mkOk (*errorString) #x`, proved from `errors.New`'s body as `errors.New.wp_proof` is (no
  axiom); `Client.input.wp_proof` uses it instead of taking `errors.New.spec`.
- **Proposed.** `errors.New.spec`'s post also gives `go.typeSetContains err.ty go.error = true` (true of
  `*errorString`, which `errors.New.wp_proof` returns), or names the type outright.
- **Status.** Not filed yet.

## 2026-11-23: `log`'s `Logger` methods, `Default`, `Fatalf`, and `Printf` of error arguments (go-craq; branch `dsv-craq`)

- **Limitation.** Perennial's `log` model (`Code/log.toml`) trusts `Printf` and `Println` only: `log.Default`,
  `log.Fatalf` and the methods of `*log.Logger` (`Printf`, `Println`) are names only, so a call is stuck.
  go-craq's node logs through a `*log.Logger` (`n.log.Printf`, `n.log.Println`, 30 calls; `log.Default()` in
  `node.New`; `log.Fatalf` in `Start`'s backfill failure). And `log.Printf.spec` takes `fmt.ArgsWf` (predeclared
  basic types only), while go-craq's coordinator passes errors with `%v` (Go calls their `Error()`) and the node
  errors and struct pointers with `%#v`/`%+v` (Go's `%#v` calls only a `GoString()` method, which none of these
  values has; `%+v` of a `*store.Item` or `*transport.NodeMeta` calls none).
- **Work-around here.** None yet: the node's and the coordinator's proofs are not ported (notes/dsv-craq.md). The
  plan: specs of these as hypotheses of the closed statement (the lab had its own `log` model, `Harness/Code/log.lean`).
- **Proposed (general).** `*log.Logger`'s `Printf`/`Println`/`Print`, `log.Default`, `log.New` in the log model
  (as `Printf`); `fmt.ArgsWf` widened to error arguments whose `Error()` has a spec (`%v`, `%s`) and to `%#v`/`%+v`
  of values without formatting methods. **Status.** Not started.
## 2026-11-23: `os.Unsetenv` has no model (the environment as machine-local state; `putget_safe`, branch `putget-dist`)

`examples/etcd/dist/env.ClearProxy` (called first by `etcd_safe`'s and `putget_safe`'s machine programs) unsets the
proxy variables and `ETCD_VERIFY` with `os.Unsetenv`, which Perennial's `os` translation has names only
(`Perennial/Code/os.lean`): no WP for a call to it. With a model of the process environment as machine-local state
(`Getenv`/`Setenv`/`Unsetenv` over it; upamanyus's note on #24 that the environment is an `os` model question),
`ClearProxy`'s spec gives `envVerifyOff` (and "no proxy variable", which net/http's and grpc's proxy readers need) as
a fact of the program, where today only the single-process start axiom `goose_adequacy_start` hands out
`envVerifyOff`. Local workaround: `env.ClearProxy.spec` is a hypothesis of the member's boot WP
(`notes/putget-dist-plan.md`, section 3). General fix: an `os` environment model in Perennial, designed on its own.

## 2026-11-23: distributed adequacy's thread bound over every execution (`putget_safe`, branch `putget-dist`)

`goose_dist_adequacy` takes `DistThreadsBelow T n` (every execution of up to `n` steps keeps fewer than `T`
threads), not the bound along the given execution (`Robust`'s `DistCrashNstepsBelow`); the bridge
(`Net/Statement/DistBridgeExts.lean`) meets it with `T = n + 2`, so `threadBound GF = receiptBound GF + 1` and a
proof that needs `threadBound ≤ 2 ^ 28` (etcd's server) bounds the statement's steps by `2 ^ 28 - 1`. The general
fix is the distributed analogue of `goose_adequacy_below` (`AdequacyAlong.lean`): the thread bound along the
execution. Also local, for Perennial: `Exts.globalStart`'s projection at an extension's position
(`extIn_globalStart_get`, `hasExt_globalStart`, proved in `DistBridgeExts.lean`), beside
`ExtIn.globalCtx_acc`.
## 2026-11-23: `strings.LastIndex` and `log.Print` have no model (net/rpc server, branch `models-rpc-server`)

- **Limitation.** Perennial's `strings.toml` translates or trusts neither `LastIndex` (names only: its Go body
  is Rabin-Karp over `internal/bytealg`), and `log.toml` trusts `Printf` and `Println` but not `Print`. A call
  of either is stuck. The net/rpc model's server calls both: `readRequestHeader` splits every request's
  `"Service.Method"` with `strings.LastIndex(sm, ".")`, and `register` and `Accept` log with `log.Print` before
  returning an error (`register`: no name, not exported, no methods; `Accept`: the listener's error).
- **Workaround here.** `register`'s logging paths are excluded by its premises (`regNameOk`, `rcvrIs`'s
  methods; ledger 2026-11-23); `Register`, `RegisterName` are proved and linked. The request loop
  (`readRequestHeader`, hence `ServeCodec`, `ServeConn`) and `Accept` are not proved: no axiom is stated for the
  two functions (the branch adds none).
- **Proposed.** In Perennial: `LastIndex` trusted with a GooseLang model (a loop from the end comparing the
  substring, `Index`-style; or `LastIndexByte` translated and `LastIndex` of a one-byte `substr` modelled on it)
  and a spec (`strings.LastIndex.spec`: the largest `i` with `substr` at `i`, or `-1`); `Print` trusted as
  `Println` is (`λ: "vs", #()`), with a spec like `log.Printf.spec`'s (`fmt.ArgsWf` arguments).
- **Status.** Not needed by this repository any more (2026-11-23): the net/rpc model replaced both by code
  Perennial models (commit `e84c1d63c9`: `strings.LastIndex(sm, ".")` as a backwards byte loop, the same
  index; `log.Print` of one string as `log.Println`, the same output), and the request loop and `Accept` are
  proved over them. The general change (models of `LastIndex` and `Print`) stays proposed for other users.
  Perennial states `log.Printf.spec` but no `log.Println.spec`: stated and proved here
  (`Net/Spec/log/Println.lean`, `wp_start; wp_end` on the trusted no-op model), to move to Perennial
  beside `Printf`'s. Not filed yet.
## 2026-11-23: bufio's generic specs over an `io.Writer` contract and slice helpers kept locally (dsv-bufio, #24, branch `dsv-bufio`)

- **Limitation.** Perennial has an `io.Reader` contract (`io.readerOk`, `Perennial/Proof/io/Reader.lean`)
  but no `io.Writer` counterpart with short writes; and a few slice facts `*bufio.Reader`/`*bufio.Writer`
  need (a sub-slice accessor `[r, w)`, the suffix accessor `b[n:]`, advancing a slice `p = p[k:]`,
  `copy` within one slice) are not in its slice library.
- **Workaround here.** `io.streamWriterOk wi J Q Ew` (`Proof/io/StreamWriterOk.lean`: `Write` accepts a prefix of the
  bytes, `nil` only for all of them; `Q` closed under prefixes, `io.prefixClosed`) with `io.wp_streamWriter_Write`;
  the slice facts in `Proof/bufio/Base.lean` (`bufio.ownSlice_sub_acc`, `bufio.suffix_acc`,
  `bufio.slice_advance`, `bufio.flush_shift`, ...).
- **`io.ReadFull`/`io.ReadAtLeast`** are translated and proved in Perennial at the pin (`io.wp_ReadFull`,
  `io.wp_ReadAtLeast`, over `io.readerOk`). Through a `*bufio.Reader` they apply unchanged
  (`bufio.ownBufReader_readerOk`, `Proof/bufio/ReaderLaws.lean`: its condition `0 < m → Pre R m` is
  vacuous at `m = 0`). Directly over a connection they do **not** (corrected 2026-11-23 after the review
  on #24, C1; this entry said they did): `net.conn_readerOk`'s condition is `0 < len(p)`, and their
  premise asks `Pre` at `ys.length = len(buf)` too, an empty read. See the next entry. The `copy` count
  trap (#24 item 4) is gone at the pin (`wp_slice_copy_int` states `sint.Z n = min ...`); it remains in
  the net model's `Conn.Read` spec (`ReadOut`: `sint.nat k = min ...`), the reason for `0 < len(p)`.
- **Proposed.** `io.streamWriterOk` next to `io.readerOk` in `Perennial/Proof/io/`; the slice facts in
  `Perennial/Proof/` slice library; `bufio.wand_pure_persistent` (`Proof/bufio/Own.lean`: `□ (∀ _ : φ, P)`
  from `⌜φ⌝ -∗ □ P`, a general Iris fact, review round 2 on #24, N6) in Perennial's (or iris-lean's)
  BI lemmas.
- **Status.** Not filed yet.

## 2026-11-23: `io.ReadAtLeast`/`io.ReadFull` ask `Pre` of a read they never make (dsv-bufio, #24 review C1) -- DONE (Perennial `af905abba`, in the pin `580868e54`, 2026-11-24, branch `pin-bump-580868e54`)

- **Done (2026-11-24).** The pin `580868e54` has `readatleast-prefix`. The three local copies are now
  Perennial's specs and proofs under their old names: `Dsverify/Proof/raxos/IoReadFull{,Spec}.lean`
  (`raxos.ioLt.*`), epaxos's `Interface/IoReadFullPre.lean` and `replica/IoReadFull.lean`
  (`ioReadAtLeastPre`, `ioReadFullPre`), rabia's `ConnRead.lean`/`ConnReadFull.lean`
  (`io.ReadFull.specLt`, `wp_proofLt`; its `ReadAtLeast.specLt` copy deleted). Callers of Perennial's
  specs over a `*bufio.Reader` (`raxos/Proxy/NetUnmarshal.lean`) re-prove the weaker premise
  (`Nat.le_of_lt`).

- **Limitation.** `io.ReadAtLeast.spec`'s premise is `∀ ys, ys.length ≤ len(buf) → Pre (r0 ++ ys)
  (len(buf) - ys.length)` (`io.ReadFull.spec`'s the same), so at `ys.length = len(buf)` it asks `Pre` of an
  empty read. The code reads only while `n < min` (`io.go`), so no such read happens when
  `min ≤ len(buf)`. A reader whose condition refuses `len(p) = 0` (a `net.Conn`, `net.conn_readerOk`'s
  `0 < m`) cannot be read with `io.ReadFull` directly.
- **Who needs it.** The dsverify kits' `io.ReadFull(conn, …)` without a `*bufio.Reader` in between.
- **Workaround here.** Read through a `*bufio.Reader` (`bufio.ownBufReader_readerOk`); the claim that it
  works directly was removed from `Net/Proof/net/ConnIo.lean`'s header.
- **Proposed change.** Ask `Pre` only at `(ys.length : Int) < sint.Z min ∧ ys.length < len(buf)`
  (`ReadFull`: `ys.length < len(buf)`); both proofs change by one line. (The first version asked it at
  `ys.length < min` alone: with `min > len(buf)`, the `ErrShortBuffer` path, which reads nothing,
  Nat subtraction then asked `Pre _ 0`; round 2 of the review on #24, N3.) Alternative (not taken: Upamanyu's `Net/` spec, 64 importers
  and the `KvRaft/` copies): make `net.Conn.Read`'s `ReadOut` exact (`sint.Z k = min …`), so a connection's
  condition can be `True`.
- **Status.** On Perennial branch `readatleast-prefix` (`af905abba`, after `d5cdfc558`, off `lean`
  `7b2259a12`, pushed; the io modules built, `#print axioms` of both proofs: Lean's three), not landed. On the pin bump, the
  callers of Perennial's `io.ReadFull.spec`/`ReadAtLeast.spec` here re-prove their (weaker) premise; the
  WAL uses its own `Spec/io/ReadFull.lean`.
- **dsv-epaxos (2026-11-23).** `replica.serveConn` calls `io.ReadFull(conn, b[n:n+1])` on the
  `net.Conn` itself. Workaround: `Dsverify/Proof/github_com/imdea_software/swiftpaxos_epaxos/replica/IoReadFull.lean`
  copies `readatleast-prefix`'s two specs and proofs verbatim under the names `ioReadAtLeastPre`,
  `ioReadFullPre` (over the same translated `io` code, proved, no axiom); drop it for Perennial's on the
  pin bump that has the change.

## 2026-11-23: `io.ReadFull` directly over a connection, local workaround (dsv-rabia) -- DONE (pin `580868e54`, 2026-11-24: the copy is Perennial's proof; entry above)

- **Problem.** The rabia kit's `sendConf`/`awaitConf` call `io.ReadFull(conn, buf)` on a `net.Conn`
  (no `bufio`). Perennial's `io.ReadFull.spec` asks the reader's condition `Pre` at every
  `ys.length ≤ len(buf)`, the full buffer included (`m = 0`), which a connection's contract
  (`net.conn_readerOk`, `0 < m`) does not give: the entry above (`readatleast-prefix`).
- **Workaround (local).** `Dsverify/Proof/rabia/examples/rabianet/ConnReadFull.lean`: a copy of
  Perennial's `ReadAtLeast`/`ReadFull` proof with the premise asked only below the buffer's length,
  as the `readatleast-prefix` branch states it. To delete when that branch lands (then use Perennial's).

## 2026-11-23: `make([]byte, size)` at sizes Go refuses (dsv-bufio, #24 review W6; a question)

- **Question.** Real Go panics in `make` for a size too large to allocate (`bufio.NewWriterSize` and
  `NewReaderSize` pass the caller's `size`). If Perennial's `wp_slice_make2` does not model that panic,
  every spec built on it (bufio's constructors' `size` premise-free statements among them) inherits the
  gap: a Perennial-wide question about `make`'s model, not one for the bufio specs.
- **Status.** Unchecked; recorded for Perennial's `make` model.

## 2026-11-23: `sync.Map`'s typed points-to is `sorry` (dsv-quepaxa, #24, branch `dsv-quepaxa`)

- **Limitation.** `Perennial/GeneratedProof/internal/sync.lean` (pin `7b2259a12`):
  `HashTrieMap_typed_pointsto` and `HashTrieMap_into_val_typed` are `sorry -- axiomatized type`.
  `sync.Map` has a `HashTrieMap` field, so its generated `Map_typed_pointsto`/`Map_into_val_typed`,
  and those of any struct with a `sync.Map` field (QuePaxa's `ClientBatchStore`), depend on
  `sorryAx`. A proof that merely steps through such a struct's methods with `wp_auto` picks these
  instances up (opportunistically: with them erased, the same proofs go through) and its `#print
  axioms` shows `sorryAx`.
- **Work-around here.** `Dsverify/Proof/raxos/StoreInst.lean`: high-priority instances of
  `sync.Map` from the deployment's hypothesis vocabulary (`QpVocab.map.tp`, the points-to, and
  `MapHyp.ivt`, its `IntoValTypedUnderlying`; `Hyp.lean`) and `ClientBatchStore`'s restated over
  them; `Proxy/Store.lean` erases the generated (`sorry`) instances of `sync.Map`,
  `HashTrieMap` and `ClientBatchStore` (`attribute [-instance]`). `store_add_proof`,
  `esp_handlerOk`, `fetch_handlerOk`: Lean's three axioms. (The lab's `StoreInst.lean` did the
  same over its own `sync.Map` model.) So `MapHyp.ivt` is a hypothesis about Perennial's model
  (it stands in for the `sorry` instances), not about Go's `sync.Map`; it is a premise of the
  results until Perennial gives the instances (audit, 2026-11-23; `Hyp.lean`'s `MapHyp` says so).
- **Proposed (general).** Perennial gives `internal/sync.HashTrieMap` (or `sync.Map` directly) a
  model: a translated or hand-written `HashTrieMap`, or `sync.Map` as an opaque handle with a
  heap-cell points-to and specs of `Load`/`Store`/`Delete`/`Range` (the shapes of `MapHyp`).
  **Status.** Not proposed yet.
- **Update 2026-12-01 (quepaxa-plain plan §9 axioms 11-17, branch `quepaxa-qp-srv/2026-12-01`; each
  axiom needs Upamanyu's approval).** Still `sorry` at the pin `d76fe0fd5` and on Perennial
  `origin/lean` (`603071c59`, `c8f01164b`), and Perennial still translates no `sync.Map` method. In
  place of quepaxa's `MapHyp` premise, the main tree now states the gap as seven named interim axioms
  over a fixed opaque `syncMapOwn` (namespace `Perennial.EtcdGrove`), shared by etcd and dsverify:
  `syncMapHtm_tp` and `syncMapHtm_ivt` (Perennial's two `sorry` instances, word for word, at
  `HashTrieMap[any, any]`, high-priority instances), `syncMapOwn_timeless`, `syncMap_own_zero`
  (`Proof/sync/MapDefs.lean`, with `sync.Map`'s generated instances restated over the first two:
  `syncMap.syncMap_typed_pointsto`, `syncMap_into_val_typed`, the field accesses), and
  `sync.Map.{Load,Store,Delete}.wp_proof` (`Spec/sync/Map__*.lean`, `Proof/sync/Map__*.lean`: logically
  atomic, string keys). Joint consistency: `Proof/sync/MapWitness.lean` (11-12 are Perennial's
  statements; 13-14 hold of `own := True`; 15-17 have no in-logic model). Go evidence:
  `examples/stdlib/syncmap` (`-race`). **Proposed**, to retire all seven: Perennial gives
  `HashTrieMap` instances (or `sync.Map` a model) and specs of `Load`/`Store`/`Delete` (and `Range`,
  `LoadOrStore`) over it.
- **Update 2026-12-01 (h66, after h65's independent review; same branch).** `syncMapOwn` was not
  indexed by the heap, so an ownership made in one process (a generation, a machine) could be carried
  through an invariant to another whose map sits at the same location (a package-level `var M
  sync.Map`, at the same `globalAddr` in every process): **refuted** (h65; Go witness
  `notes/axiom-review/syncmap-crash/`, `notes/axiom-review/quepaxa-serve-wild-syncmap.md`). Fixed:
  `syncMapOwn` takes `[hG : HeapGS hlc GF]`, so do `syncMapOwn_timeless`/`syncMap_own_zero` (through
  it) and the Load/Store/Delete specs (`syncMapOwn (hG := hG)`); the `True` witness still holds at
  every `hG`. **`syncMapHtm_tp` did not take `hG`** (`#check`ed on the VM: `[GooseExts] → {GF} →
  TypedPointsto (HashTrieMap GoInterface GoInterface)`; `syncMapHtm_ivt` did, through its section
  variables): `TypedPointsto` has no heap parameter and Lean drops a section variable the type does
  not mention (`include hG in` too, on an `axiom`), so the whole `sync.Map` typed points-to (its other
  field is `noCopy`'s `True`) was process-independent, and a kept generation-1 `globalAddr M ↦ zero`
  would give generation 2 a second `syncMap_own_zero`. Fixed: `syncMapHtm_tp` has its own binder
  `[hG : HeapGS hlc GF]` (now `[GooseExts] → [GooseInterp] → {hlc} → {GF} → [HeapGS hlc GF] →
  TypedPointsto …`); Perennial's instance still inhabits it at every heap (`MapWitness.lean`).
  **Perennial's own `sorry` instances have the same shape** (`HashTrieMap_typed_pointsto`, and every
  `sorry -- axiomatized type` `TypedPointsto`: heap-independent, the `sorry` mentions no `hG`); harmless
  while they are `sorry`, but their replacement (a model, #79) must be heap-indexed. Draft Perennial
  issue (not filed): `notes/axiom-review/syncmap-perennial-issue-draft.md`. See also etcd-grove #79 (a
  verified Go model of `sync.Map` in Perennial), which must give heap-indexed instances.
## 2026-11-23: `strings.LastIndex` and `log.Print` have no model (net/rpc server, branch `models-rpc-server`)

- **Limitation.** Perennial's `strings.toml` translates or trusts neither `LastIndex` (names only: its Go body
  is Rabin-Karp over `internal/bytealg`), and `log.toml` trusts `Printf` and `Println` but not `Print`. A call
  of either is stuck. The net/rpc model's server calls both: `readRequestHeader` splits every request's
  `"Service.Method"` with `strings.LastIndex(sm, ".")`, and `register` and `Accept` log with `log.Print` before
  returning an error (`register`: no name, not exported, no methods; `Accept`: the listener's error).
- **Workaround here.** `register`'s logging paths are excluded by its premises (`regNameOk`, `rcvrIs`'s
  methods; ledger 2026-11-23); `Register`, `RegisterName` are proved and linked. The request loop
  (`readRequestHeader`, hence `ServeCodec`, `ServeConn`) and `Accept` are not proved: no axiom is stated for the
  two functions (the branch adds none).
- **Proposed.** In Perennial: `LastIndex` trusted with a GooseLang model (a loop from the end comparing the
  substring, `Index`-style; or `LastIndexByte` translated and `LastIndex` of a one-byte `substr` modelled on it)
  and a spec (`strings.LastIndex.spec`: the largest `i` with `substr` at `i`, or `-1`); `Print` trusted as
  `Println` is (`λ: "vs", #()`), with a spec like `log.Printf.spec`'s (`fmt.ArgsWf` arguments).
- **Status.** Not needed by this repository any more (2026-11-23): the net/rpc model replaced both by code
  Perennial models (commit `e84c1d63c9`: `strings.LastIndex(sm, ".")` as a backwards byte loop, the same
  index; `log.Print` of one string as `log.Println`, the same output), and the request loop and `Accept` are
  proved over them. The general change (models of `LastIndex` and `Print`) stays proposed for other users.
  Perennial states `log.Printf.spec` but no `log.Println.spec`: stated and proved here
  (`Net/Spec/log/Println.lean`, `wp_start; wp_end` on the trusted no-op model), to move to Perennial
  beside `Printf`'s. Not filed yet.

## 2026-11-23: `io.WriteString` is not translated (net/rpc model, HTTP path)

Perennial's `io` translates `WriteString` as a name only, so a translated body that calls it is stuck. net/rpc's
`DialHTTPPath` and `ServeHTTP` write their handshake with `io.WriteString(conn, s)`. Worked around in the model
(`models/net/rpc/{client,server}.go`, MODEL): `conn.Write([]byte(s))`, what `io.WriteString` does for a writer without a
`WriteString` method (net's `*TCPConn`). The general fix: translate `io.WriteString` (its body: a type assertion to
`io.StringWriter`, else `Write` of the string's bytes) with a spec over the writer's `Write` and `WriteString`
contracts.

## 2026-11-23: `strings.Cut` and `strings.TrimLeft` are names only (net/http model, `ReadResponse`)

Perennial's `strings` translates `Cut` and `TrimLeft` as names only (see "`strings.Cut` has no model", 2026-11-08), so
net/http's `ReadResponse` and `parseRequestLine`, which call them with a one-byte separator, were stuck. Worked around in
the model (`models/net/http/textproto_model.go`, MODEL): `modelCutByte(s, c)` and `modelTrimLeftByte(s, c)`, Go's `Cut`
(through `Index` of a one-byte separator, its first index) and `trimLeftByte` (what `TrimLeft` runs for a one-byte ASCII
cutset), translated with their bodies and proved (`Net/Proof/net/http/`). The general fix: `Cut` trusted (as
`HasPrefix`: `Index` runs `bytealg`) and `TrimLeft` translated in Perennial, with specs. Not filed yet.
**Superseded (2026-11-23, the user's decision):** the stand-ins are removed; the model calls `strings.Cut`/`TrimLeft`
as Go does, and their callers' proofs take `Spec/strings/Cut.lean`/`TrimLeft.lean` (Go's pure result) as callee
hypotheses (`links_pending` in `Net/Proof/net/{http,rpc}/Results.lean`). Perennial's branch `strings-cut-lastindex`
(`8ff6a1c79a`) translates their bodies (`bytealg`'s assembly as Go models); once it lands with proofs of these specs,
the pending hypotheses are discharged.
**Landed (2026-11-24, phase 7 S5 batch 7):** Perennial `52d62e83c` (pin bump `af4fd74b00`) proves `strings.Cut`
(over `internal/stringslite.cut`) and `strings.TrimLeft` (an ASCII cutset; `strings.trimLeft`). The callers' proofs
take Perennial's specs (`cut_single`/`trimLeft_single` in `Net/Proof/net/http/Defs.lean` restated over them), the
Links pass `strings.wp_Cut`/`wp_TrimLeft`; `Spec/strings/{Cut,TrimLeft}.lean`, `Proof/strings/CutDefs.lean` and
the hypotheses `h_Cut`/`h_TrimLeft` are deleted.

## 2026-11-23: `runtime.Version` has no name (etcdserver's `init.0`, claim #39, branch `etcd-small-3`)

- **Limitation.** Perennial's `runtime.toml` translates nothing but `Gosched` (trusted), so `runtime.Version`
  has no Lean name: goose emits `FuncResolve _root_.Perennial.runtime.Version` for a call to it, which does
  not elaborate. etcdserver's first `init` (`metrics.go:167`, etcd `edc800c6f262`) ends with
  `currentGoVersion.With(prometheus.Labels{"server_go_version": goruntime.Version()}).Set(1)`, so it cannot
  be translated, and its metric registrations stay under the trust-boundary axiom `initFuncsOk` (narrowed
  on this branch to `init.«0»`: `init.«1»`/`init.«2»`, the `expvar.Publish`es, are trusted no-op models).
- **Proposed.** In Perennial: `runtime.Version` trusted, as a GooseLang model reading `buildVersion` (a
  package variable the linker sets: the toolchain's version, e.g. `go1.27.3`, or `devel ...`), with a spec
  returning an ASCII string (what `GaugeVec.With`'s `labelMapOk` premise needs: valid UTF-8). The value is
  fixed by the build, so the model can read a variable whose initial value is any ASCII string.
- **Then here.** Translate `init.0` (`etcdserver.toml`) and prove it in `etc/gen-init.py` over
  `MustRegister`'s spec with the metric-name rights (`register(SPECIAL[etcdserver], ...)`, etcdserver joins
  `PRE_RES`; the coordinator approved adding its 19 names to the closed theorems' `namesUnclaimed`, claim #39),
  plus `GaugeVec.With`/`Set` for the two version gauges (`version.Version` from api/version's fact). After
  `prom-registry` (#15) lands, on its `reg_steps`.
- **Status.** Not filed.

## 2026-11-24: `sync.Once.Do` lends its closure nothing of the caller's (k8s compactor `Stop`, branch `prove-ps2-clientrdlock`)

- **Limitation.** Perennial's `sync.Once.Do.spec` is `{{ isOnce o P Q ∗ {{ P }} f() {{ Q }} }} o.Do(f) {{ Q }}`: the
  closure gets only the once's `P`. k8s' `compactor.Stop` calls `stopOnce.Do(func() { ...; c.onClose(); ... })`, and
  the `onClose` that `StartCompactorPerEndpoint` installs calls `Client.Endpoints()`, which (decision 1b) needs the
  caller's `levelTok 0`. Go runs the closure on the caller's goroutine and `Do` returns after it, so the caller can
  lend it any resource.
- **Worked around here.** `Proof/sync/OnceLend.lean`: `wp_Once_Do_lend` (and `wp_Once_doSlow_lend`),
  `{{ isOnce o P Q ∗ R ∗ {{ P ∗ R }} f() {{ Q ∗ R }} }} o.Do(f) {{ Q ∗ R }}`, proved over `Do`'s and `doSlow`'s
  translations by the argument of `Once__Do.lean`/`Once__doSlow.lean` (no axiom; `isOnce_unseal` is public).
- **Proposed.** The same two theorems in Perennial's `Proof/sync/` (a spec `sync.Once.Do.specR` beside `Do.spec`,
  `Do.spec` its instance at `R = True`), proved there; no trusted change.
- **Status.** Not filed.
## 2026-11-24: real `fmt` stage 1's verified subset leaves verified call sites out (branch `prove-ps2-fmtstage1`, #9)

- **Limitation.** Perennial's spec of the translated `fmt.Sprintf` (`50596346c`) covers literal text, `%%`,
  `%d %v %x %0Nd %0Nx` of predeclared integers, `%v` of bool/nil, `%s %v %x` of strings and of `Error()`/
  `String()` values, `[]byte`. Verified call sites outside it: `%p` (etcd `Client.dial`, bbolt `Options.String`),
  `%t` (bbolt `Options.String`), `%.2X` (otel `propagation`'s init), `%q` (k8s `NewNotFound`, `NewAlreadyExists`,
  `NewConflict`, `conditionsToAppliedErroredUnevaluated`, `field.ErrorType.String`; net/http
  `modelReadMIMEHeader`; grpc's `Server.handleMalformedMethodName`, `%q` of a string, #81 stage B5,
  2026-12-04: the caller needs only some string), `%#v` (k8s `field.Error.ErrorBody`), a method-less named string `%v` (k8s
  `Preconditions.Check`'s `types.UID`).
- **Also missing.** Bridge lemmas from the trusted model's premise `fmt.argOk` (method-set facts and
  `stringMethodSpec`) to `fmt.isArg … (.method _)`: written here (`Proof/fmt/SprintfPure.lean`:
  `fmt.isArg_error`, `fmt.isArg_stringer`, `fmt.PureArgs`, `fmt.wp_Sprintf_pure`); general facts about
  Perennial's definitions, to be proposed to Perennial.
- **Status.** Reported on #9.
## 2026-11-24: no step rule for `i == nil` on a variable interface (bootstrap #34, `bootstrapSnapshot`)

- **Limitation.** `InterfaceSemantics.go_eq_interface` steps `GoOp GoEquals (go.InterfaceType _)` to a
  `match i1, i2 with ...`, which does not reduce when `i1` is a variable, so `wp_auto` cannot evaluate
  `err != nil` on an error a spec returns as any `GoInterface` (`wp_if_destruct`: "no `decide` or
  Boolean variable"). `CoreComparisonSemantics` has the analogue for functions
  (`go_op_go_equals_func_nil_l/r`: `f == nil` steps to `#(decide (f = func.nil))`).
- **Needed by.** `bootstrapSnapshot.wp_proof` (`RemoveMatchFile`'s `err`, three times); any proof that
  branches on an unconstrained error without casing on it first.
- **Workaround here.** A theorem-instance `go_eq_interface_nil_r` in
  `Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapSnapshot.lean`, derived from `go_eq_interface` by
  cases on `i` (no new assumption).
- **Proposed change.** Derived instances (not semantics fields) in Perennial's `Golang/Defn/Interface.lean`
  or its proof lemmas: `⟦GoOp GoEquals (go.InterfaceType elems), (#i, #interface.nil)⟧ ⤳[under]
  #(decide (i = interface.nil))` and its mirror.
- **Status.** Open.

## `fmt.Fprintf.spec` hides which bytes reach `Write` (2026-11-24, phase 7 S5 batch 12)

- **Limitation.** `fmt.Fprintf.spec`'s `fmt.writeSpec ii P Q` is quantified over every byte string the writer may
  be given (`∀ sl bs Φ, P -∗ sl ↦* bs -∗ …`), not the one Fprintf formats (`SprintfOut format xs bs`), although
  Perennial's proof knows it before calling `Write`. A writer that may only write some bytes (a connection end
  under a protocol: net/http's `400` answer in `conn.serve`) cannot be given to Fprintf.
- **Needed by.** `conn.serve.wp_proof` (`fmt.Fprintf(c.rwc, "HTTP/1.1 400 Bad Request…")`).
- **Workaround here.** `wp_Fprintf_noVerb` (`Net/Proof/net/http/ServeLemmas.lean`): Fprintf of a format with no
  `%` and no arguments writes the format; proved over Perennial's `fmt.wp_doPrintf`, `fmt.wp_printerBuf`,
  `fmt.wp_retire` as `fmt.Fprintf.wp_proof` is (no new assumption).
- **Proposed change.** `writeSpec` (or `Fprintf.spec`) gives the writer `⌜SprintfOut format xs bs⌝`.
- **Status.** Open.

## `log.Printf.spec` admits no argument with an `Error()`/`String()` (2026-11-24, phase 7 S5 batch 13)

- **Limitation.** Perennial's `log.Printf.spec` takes `fmt.ArgsWf` arguments (Go calls no method of them), while
  `Server.Serve`'s retry after a temporary `Accept` error logs `"http: Accept error: %v; retrying in %v"` of an
  `*OpError` and a `time.Duration` (Go calls their `Error()` and `String()`).
- **Work-around here.** `Net/Proof/net/http/ServeLoopLemmas.lean`'s `wp_logf_argOk`: `log.Printf` on arguments with
  `fmt.argOk` (Perennial's own condition for its proved `fmt` formatting: a method `fmt.stringMethodSpec` covers),
  proved from Perennial's model of `log.Printf` (`TrustedCode/log.lean`, which returns), as dsv-gryff's
  `log.wp_Printf_logArg`; `opError_argOk` (over `wp_OpError_Error`) and `duration_argOk` (over
  `time.Duration.wp_String`) give the two arguments.
- **Proposed (general).** `log.Printf.spec` over `fmt.argOk` arguments (or `log.Printf` over the real `fmt.Appendf`),
  reviewed as a change to the trusted model's claim. **Status.** Not filed.

## `copy` within one slice: its count's sign (2026-11-25, dsv-vr, the encoding/json model's `Decoder`)

- **Limitation.** Perennial has `wp_slice_copy_within` (`Perennial/Golang/Theory/Slice.lean`: `copy(s[a:b], s[c:d])`
  over one points-to of `s`, as the encoding/json model's `Decoder.fetch` makes, `copy(buf[:cap(buf)], buf[k:])`;
  this entry first said there was no such spec, wrongly). Its count is stated as `sint.nat n = min ...`, which says
  nothing of `n`'s sign when the minimum is `0`, and `fetch` slices with it (`dec.buf[:n]`, which needs `0 ≤ n`): the
  `copy` count trap (#24 item 4) that `wp_slice_copy_int` fixed for `wp_slice_copy`.
- **Work-around here.** `encoding.json.wp_slice_copy_within_int` (`Proof/encoding/json/SliceLemmas.lean`), a copy of
  its proof stating `sint.Z n = min ...` (`wp_copyForward` gives it); used by `Decoder.fetch_conn.wp_proof`.
- **Proposed (general).** `wp_slice_copy_within` states `sint.Z n` (as `wp_slice_copy_int`), or a
  `wp_slice_copy_within_int` beside it. **Status.** Not filed.
## `MapKeys`/`SafeMapKey`: say that a non-pointer interface is never a `SafeMapKey` at the default keys (2026-11-25 · `notes/axiom-review/ctx-readerrs-vacuity.md`)

- **Limitation.** Since P8c a `SafeMapKey` interface at `mapKeys_interface` is `nil` or a pointer, so stating `SafeMapKey go.error e` of a comparable struct error is `False`; two specs here did, unnoticed for a month. **Proposed.** One line in `Golang/Theory/Map.lean`'s `mapKeys_interface` doc warning of it (and pointing to a local instance). **Status.** Not filed.

### `cmp.Less` is specified only at `uint64` and `string` (2026-11-25, sortslice2, claim #18)

- **Limitation.** Perennial's `cmp.Less.spec` (`Perennial/Spec/cmp/Less.lean`) covers `uint64` and `string`;
  `slices.Sort` of an `[]int64` needs `lessImplements` at `int64` (`slices.Sort.spec`).
- **Needed by.** mvccrand's `writer.genLease` (`slices.Sort(ids)`, `ids []int64`).
- **Workaround.** A local spec and proof at `int64`, `Spec/cmp/Less.lean`, `Proof/cmp/Less.lean` (as
  `Spec/cmp/Compare.lean`).
- **Proposed change.** Move both (`cmp.Less` and `cmp.Compare` at `int64`, with `lessImplements_int64`
  beside `lessImplements_uint64`) to Perennial, and drop the local copies.
- **Status (2026-11-25, mvccrand retired, #49).** No longer needed here: mvccrand was the only user, and
  `Spec/cmp/Less.lean`, `Proof/cmp/Less.lean` are deleted with it (`cmp.Compare` at `int64` stays).

### A wait group's `Add(n)` for `n` goroutines (2026-11-25, mvccrand retired, #49)

- **Limitation.** Perennial's join idiom (`sync.join`, `WaitGroupJoin.lean`) adds one goroutine per `Add(1)`.
- **Needed by.** `examples/etcd/all`'s drivers (`wg.Add(n)` before the `go` statements).
- **Workaround.** `Proof/sync/WaitGroupAddMany.lean` (`waitGroup.wp_Add_many`; until 2026-11-25 mvccrand's
  `RunChecksJoin.lean`), with a copy in `Net/` (`acceptloop/Join.lean`).
- **Proposed change.** `wp_Add_many` beside `WaitGroupJoin`'s `wp_Add_of`, and drop both copies. **Status.** Not filed.

## `TrustedCode/log.lean`'s no-op `Printf`/`Println` has no argument condition, and a proof here steps it with one too wide (2026-11-25, dsv-fix6)

- **Limitation.** Perennial models the package-level `log.Printf`/`log.Println` as `λ: "format" "vs", #()` /
  `λ: "vs", #()`: the model returns whatever the arguments are, while Go formats them through `fmt`, which calls an
  operand's `Format` (every verb), `GoString` (`%#v`), `Error`/`String` (method verbs, every `Println` operand), and
  the same methods of the exported fields, elements and top-level pointee it visits. Perennial's own
  `Spec/log/Printf` asks for `fmt.ArgsWf`, but the trusted body is what a proof unfolds, so the spec's condition
  does not bind a proof that steps the body. etcd-grove#56 records the model's gap and the rule ("every new proof
  that reaches `log.Print*` must take a spec with `fmt.ArgsWf` or an equivalent no-method premise, never the bare
  no-op") and says no proved path passes such an argument.
- **What #56 misses.** craq does: `LogHyp.wp_Printf`/`LogHyp.wp_Println`
  (`Dsverify/Proof/github_com/despreston/go_craq/Craq/LogHyp.lean`) are proved by `wp_start; wp_end` over the
  no-op, for craq's `argOk` arguments, whose third disjunct admits any type with neither `Error` nor `String`
  (so a `Formatter` or `GoStringer`) and whose `errAny` disjunct admits an error type with a `Format`
  method. They are used by the coordinator's `log.Printf("...: %v", ..., err)` calls. The axiom review of the
  same `argOk` for `*Logger`'s methods (`notes/axiom-review/dsv-fix4/log-logger.md`, "Also reached without these
  axioms") exhibits the program: `log.Printf("%v", T{p: x})` with `T.Format` writing `*x`, then a check of `*x`,
  is provably safe from the trusted model alone and panics in Go. No bug in go-craq (its arguments have no such
  methods); the gap is in the trust base of `craq_remote_robust`.
- **Work-around here (dsv-fix6, planned).** craq's restated `argOk` (`notes/dsv-fix6.md`) excludes
  `Format`/`GoString` recursively; `LogHyp.wp_Printf`/`wp_Println` then take the narrowed condition, so the
  no-op is stepped only where it is faithful.
- **Proposed (general).** The model is stuck (or the spec is the only entry: the body sealed) outside `fmt`'s
  argument condition (`fmt/Args.lean`'s `argOk`, which requires `Format = none`); or `log.Printf`/`Println`
  over the real `fmt.Appendf`/`Appendln` once #56's plan lands. **Status.** Not filed (no post: dsv-fix6 brief).

## `wp_apply Hdv` on a wand from an `ihave … $$ [defer]` chain silently replaces a bullet's proof by `sorry` (2026-11-25, etcd-safe-n9b, recorded by dsv-fix6)

- **Limitation.** In `etcd-safe-n9b`'s `RunLeaseExpiry.lean` (before `598eedecc1`), `Hdv` was a wand obtained
  through an `ihave … $$ [defer]` chain, and `wp_apply Hdv` in a bullet closed the bullet with no error: the
  bullet's proof became `sorry`. The only traces were Lean's "declaration uses sorry" on the theorem and a
  "never executed" linter warning on the tactic after it. No error, no unsolved goal: a reader of the build log
  who does not look for the warning takes the proof as complete (the TCB report catches the `sorryAx`, a
  `lake build` does not fail).
- **Work-around.** `iapply Hdv; iexact HΨ` (apply the wand by hand, then discharge its premise) works and leaves
  no `sorry`. A proof that uses `wp_apply` on a hypothesis from a deferred `ihave` should be checked with
  `#print axioms` (or `etc/tcb-report.py --check`).
- **Proposed (general).** `wp_apply` (or the `ihave … [defer]` machinery under it) must fail with an error when it
  cannot discharge a deferred goal, never elaborate it to `sorry`; a minimal reproduction is the first step.
  **Status.** Not filed (no post: dsv-fix6 brief); no reproduction outside `RunLeaseExpiry.lean` yet.

## goose emits a negative literal constant as an expression, so `wp_auto` cannot step a large table (2026-11-25, dsv-retire-2, #49 step 2)

- **Limitation.** goose translates a negative integer constant in a composite literal (`rngCooked`, math/rand's
  607-entry `[rngLen]int64` table, `rng.go`) as `Convert go.untypedInt go.int64 (GoUnOp GoNeg go.untypedInt
  #(n : Int))`, an expression to evaluate, where a positive one is the value `#(W64 n)`. The initializer is then
  hundreds of `Let`s over pure steps, and a plain `wp_auto` over `math/rand`'s initializer reached 41 GB.
- **Who needs it.** Perennial's own `math/rand` initializer proof (branch `retire2-codes-uuid-rand`, `e609d80e7`),
  now that `rngCooked` is translated for `New(NewSource(seed))` (dsverify's `math.rand.NewSource`/`New`/
  `rngSource.Int63` axioms).
- **Workaround.** A lemma path for the chain of lets (`Perennial/Proof/math/rand/LetChain.lean` on that branch),
  not `wp_auto`.
- **Proposed change.** goose folds a constant expression to its typed value (`#(W64 (2^64 - n))`), as Go's type
  checker already has it (`types.TypeAndValue.Value`), so a table of constants is a list of values whatever
  their signs. A goose change, reviewed on its own.
- **Status.** Open.

## `go.slice_array_step` is untagged, so no named array type can be sliced (2026-11-25, dsv-retire-2, #49 step 2)

- **Limitation.** `ArraySemantics.slice_array_step` (`Perennial/Golang/Defn/Array.lean`) gives the step of
  `Slice (ArrayType n t)` untagged (`⤳`), where `index_ref_array` is tagged `⤳[under]`. `go.slice_underlying`
  (`PostLang.lean`) gives `Slice t` for a named `t` only from a `⤳[under]` step of its underlying type, so
  slicing an addressable value of a named array type (Go's `uuid[0:4]` on `type UUID [16]byte`) has no step:
  `wp_auto` stops at `Slice UUID.ty`, and no instance of `⟦Slice UUID.ty, …⟧ ⤳ _` is found.
- **Who needs it.** dsverify's `github.com/google/uuid` (its model `models/uuid`: `NewRandom` slices
  `uuid[0:8]`, `uuid[8:16]`, `UUID.ID` slices `uuid[0:4]`), to prove `uuid.New` and `UUID.ID`.
- **Workaround.** A local instance `slice_array_step_under` (`Dsverify/Proof/github_com/google/uuid/Base.lean`),
  the same step tagged `under`, built from `go.slice_array_step` (a theorem: the tag is a label for instance
  search only; nothing is assumed).
- **Proposed change.** Tag `slice_array_step` and `fullSlice_array_step_pure` `⤳[under]`, as `index_ref_array`,
  so that named array types slice as their underlying type (with a goose example slicing a named array).
  A Perennial change, reviewed on its own.
- **Status.** Open.

## `time.Time` comparisons specified as some `bool` (2026-11-26, time-compare, perennial#642)

- **Limitation.** Perennial's `Time.Before`/`After`/`Equal` specs returned some `bool`, `sec`/`nsec` some
  integer and `stripMono` some new value, so no client could use what a comparison of times returns.
- **Change (general).** Perennial branch `time-compare-specs`: the six specs return Go's functions of the
  fields (`Perennial/Proof/time/Base.lean`: `Time.hasMono`, `Time.secOf`, `Time.nsecOf`, `Time.before`,
  `Time.after` (`before` swapped), `Time.equal`, `Time.stripMonoOf`), proved over the translated code; no
  precondition changed. Here only the callers' `wp_apply … as %b -` change (the result is no longer an
  existential; `generalize` where the proof cases on it), on branch `time-compare/2026-11-26`.
- **Status.** Proposed (the pin bump waits for the coordinator).

## `strconv.AppendInt`/`AppendUint`/`AppendBool`/`AppendFloat` are names only (2026-11-26, dsv-retire-3, #49 step 3)

- **Limitation.** Perennial's `strconv.toml` translates `FormatInt`/`FormatUint`/`FormatBool` (over
  `internal/strconv`'s `formatBits`, `small`) but not the `Append*` forms, so no spec exists for them.
  zerolog's JSON encoder (`internal/json/types.go`: `AppendInt`, `AppendInts`, `AppendInt64`, `AppendUint32`,
  `AppendBool`, and `appendFloat` → `strconv.AppendFloat(dst, val, 'f', -1, 64)`) calls them, so six of the
  sixteen zerolog function axioms (`Event.{Int,Ints,Int64,Uint32,Bool,Float64}.wp_proof`) cannot be proved
  from zerolog's translation.
- **Workaround.** None: the six stay trust-boundary axioms (`Dsverify/Proof/github_com/rs/zerolog/Event__*.lean`).
- **Proposed change.** Translate and prove `AppendInt`, `AppendUint` (over the translated `formatBits` with
  `append_ = true`, and `small`) and `AppendBool` (two `append`s): small. `AppendFloat` is `genericFtoa`
  (Ryu, `%e`/`%f`/`%g` formatting, the decimal fallback): large; a spec "appends some bytes" over a model of
  it, or its translation, reviewed on its own.
- **Status.** Resolved. `Event.Bool` uses Perennial's `AppendBool` spec; since the pin `1d74e75ce` (2026-12-23,
  Perennial #767), `Event.Int` and `Event.Uint32` use its `AppendInt`/`AppendUint` specs (base 10; the local copies
  are gone). Perennial has an `AppendFloat` spec too (`Perennial/Spec/strconv/AppendFloat.lean`).

## `io.isInit` hides `io.Discard`'s value (2026-11-26, dsv-retire-3, #49 step 3)

- **Limitation.** Perennial's `io.isInit` holds `∃ w : GoInterface, Discard ↦□ w`, not
  `Discard ↦□ interface.mk discard.ty #discard.mk` (what io's initializer stores), and Perennial has no spec of
  `discard.Write`/`WriteString`. A client that writes to `io.Discard` (or to `io/ioutil.Discard`, which copies
  it) therefore cannot prove the call: zerolog's `Event.Msg` writes the event to its logger's writer, which
  for `New(nil)` is `levelWriterAdapter{ioutil.Discard}`, so `Event.Msg.wp_proof` cannot be proved from
  zerolog's translation (its `New(nil)` and the level methods only copy the writer: provable).
- **Workaround.** None needed since the pin `1d74e75ce` (perennial#767): `io.isInit` gives `Discard`'s value and `discard.Write` has a
  spec, so `Event.Msg.wp_proof` is proved (p2-assumed14, 2026-12-23).
- **Proposed change.** `io.isInit`'s `"#HDiscard"` names the value (`Discard ↦□ interface.mk discard.ty
  #(discard.mk)`; raft's initializer, which loads it, is unaffected), and specs of `discard.Write`,
  `WriteString` and `ReadFrom` (`Write` returns `(len p, nil)` and reads nothing of `p`).
- **Status.** Open.

## `strconv.Atoi`'s spec does not give the number (2026-11-27, hraft S5, #48)

- **Limitation.** Perennial's `strconv.Atoi.spec` (and `internal.strconv.Atoi.spec`) give only the error
  (nil, `ErrSyntax` or `ErrRange`), not the number parsed. A parser of what `strconv.Itoa` wrote cannot show
  it gets the number back: the hraft kit's FSM (`examples/dsverify/hraft/examples/hraftnet/service`,
  `Store.Restore`) panics unless `Atoi` of its snapshot's index succeeds with a non-negative number.
- **Workaround.** `Spec/strconv/Atoi_dec.lean` (`strconv.Atoi_dec.spec`: `Atoi(fmtInt n 10)` of `n ≥ 0`
  returns `(n, nil)`), a hypothesis of `service.Store.Restore.wp_proof`, unproved: no axiom.
- **Proposed change.** A functional spec of `internal.strconv.Atoi`: its result is `parseInt s 10 64`'s
  (the slow path is `ParseInt`'s, already functional; the fast path, 1 to 18 bytes, a digit loop), so that
  `Atoi(Itoa(n)) = (n, nil)` follows from `parseInt_fmtInt10`. Mechanical (a proof over the translated body).
- **Status.** Landed in Perennial `e2eda8223` (2026-11-28; pin bump requested on #9): `internal.strconv.Atoi.spec`
  and `strconv.Atoi.spec` give `parseInt s 10 0`'s result (stronger posts; the errors unchanged), proved over the
  translated body (`Perennial/Proof/internal/strconv/AtoiBasics.lean`: the fast loop's invariant); corollary
  `internal.strconv.parseInt_fmtInt10_0`. Here `Atoi_dec` is proved from it (`Proof/strconv/Atoi_dec.lean`), once
  the pin includes it.

## A struct of comparable fields is not a safe map key without a hand proof (2026-11-28, K9-10)

- **Limitation.** `SafeMapKey key_type k` (`Perennial/Golang/Theory/Map.lean`) has one generic
  instance, `safeMapKey_of_go_eq`, which needs `⟦GoOp GoEquals key_type, (#k, #k')⟧ ⤳ #(decide (k = k'))`
  as one step. A struct's `==` is `go_eq_struct` (`Defn/PostLang.lean`), a chain of `if`s over its
  fields, so no struct key gets the instance: each proof here steps the fields by hand
  (`ikey_safeMapKey`, `ckey_safeMapKey` in `etcd3/SharedDefs.lean`, 3 and 4 fields). K9's `stepIdx` keys
  its memo by `wkey`, whose `Input` has 33 fields, one an `Obj` of 8.
- **Workaround.** `split_field_eq` (`Proof/.../k8s/etcd3/WMemo.lean`): a tactic that splits on the
  first field comparison `decide (a = b)` left in the goal and rewrites it; `wkey_safeMapKey` is
  `wp_pures; repeat' (split_field_eq <;> try wp_pures)`, closed by the structures' `ext` lemmas.
  No axiom, no trusted text.
- **Proposed change.** A generic instance in `Theory/Map.lean`: for a struct type whose Lean record
  has a `TypeRepr`, every field strictly comparable (`IsStrictlyComparable`, or recursively a struct
  of such fields), `GoEquals` on it is a `PureWp` to `#(decide (k = k'))` (induction over
  `fds_unsealed` with the field getters), so that `safeMapKey_of_go_eq` (or a `PureWp` variant of it)
  applies to every such key, generated structs included. Independent of this proof; to be designed and
  reviewed in Perennial.
## 2026-11-28: `sync/atomic`'s Load/Store atomic updates as crash-token updates (hraft_robust, #48)

- **Limitation.** `sync.atomic`'s `LoadUint64`/`StoreUint64` specs take a plain atomic update (`|={⊤,∅}=>`), so a
  client cannot open an invariant shared with later generations (`inv N (P ∨ crashed ∗ Q)`, `inv_nc_acc`) at the
  atomic's linearization point. hraft's `termCell`/`cidxCell` openings must also open `srvDurInv` there.
- **Workaround.** `Dsverify/Proof/github_com/hashicorp/raft/DurHelpers.lean` (stage R4a, branch
  `hraft-robust-r4a/2026-11-28`): `sync.atomic.wp_LoadUint64_nc`/`wp_StoreUint64_nc`, proved over the TrustedCode
  impls with `wp_atomic_nc` (no axiom).
- **Proposed change.** The atomic specs' atomic updates become `ncfupd`s, as the channel specs' already are
  (`ChanAuBase`): a plain update is one (`ncfupd_of_fupd`), so existing clients are unaffected.
- **Status.** Not yet proposed.

## Slice literals of expressions (2026-11-28, hraft deployment value, helper A)

- **Limitation.** Perennial's `pure_wp_array_lit` and `wp_slice_literal`/`wp_slice_literal_nonnull` step a
  slice literal only when its elements are values, or a list of values fixed before it runs. A literal
  whose elements are expressions (struct literals, inner slice literals: a deployment's
  `[]Member{{RPC: …, Conf: …}, …}`) needs its elements chosen as it evaluates.
- **Who needs it.** The deployment literals of the examples' top-level theorems: etcd/dist's
  (`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/DeploymentLit.lean`) and the hraft kit's
  (`Dsverify/Proof/github_com/hashicorp/raft/examples/hraftnet/DeploymentLit.lean`).
- **Workaround.** `Proof/SliceLit.lean` (imports only Perennial; moved unchanged out of etcd/dist's
  `DeploymentLit.lean`): `arrayLitKEe`, `arrayLiteralSize_unkeyed`, `wp_arrayLit_exprs_set_val`,
  `wp_arrayLit_exprs_set`, `wp_arrayLit_exprs_fold`, `wp_slice_literal_exprs_ex` (etcd/dist's
  `wp_slice_literal_ex`, renamed: the tcb report loads the Dsverify part's roots together, and raxos's
  copy declares `Perennial.wp_slice_literal_ex`), `wp_sliceLit_exprs`, and the
  helpers `bigSepL2_ownSlice_persist`, `bigSepL2_eq_map`. No axiom. Similar local copies:
  `Dsverify/Proof/raxos/Proxy/SliceLit.lean`, `Proof/.../mvccfull/SliceLiteralEx.lean` and raft's
  `LemmasEnts.lean` each prove a `wp_slice_literal_ex`.
- **Proposed change.** These lemmas in Perennial's `Golang/Theory/ArrayLit.lean`/`Slice.lean` (one
  `wp_slice_literal_ex`, the copies here retired onto it), `bigSepL2_eq_map`/`bigSepL2_ownSlice_persist` with
  the big-op and slice lemmas. Facts about GooseLang only; no model change.
- **Status.** Not yet proposed.

## A non-blocking receive on a bag channel, `Alt` form (2026-11-30, #68 H2b helper tx)

- **Limitation.** `Chan/Idioms/Bag.lean` has the blocking receive's atomic update (`bag_recv_au`) but no
  non-blocking one; a `select` with a `default` on a bag (the tracer's `flushReply`) needs `nonblockingRecvAuAlt`.
- **Workaround.** `bag_nb_recv_au_alt` in `Dsverify/Proof/github_com/hashicorp/raft/examples/antithesis/tracer/TxDefs.lean`
  (the `Alt` form, with the not-ready resource); raft's `ChanLemmas.bag_nonblocking_recv_au` proves the `Inner` form.
  No axiom.
- **Proposed change.** Both in `Bag.lean`, next to `bag_recv_au`. Facts about the channel model only.
- **Status.** Not yet proposed.

## Starting an SPSC channel whose predicate names the channel (2026-11-30, #68 H2b helper da)

- **Limitation.** `Chan/Idioms/Spsc.lean`'s `start_spsc` takes the value predicate `P` before it allocates the
  `SpscNames`, so `P` cannot mention them. Hook class (a) (a response's `done` names its channel's spsc names) needs a
  response channel whose predicate is a function of its own names.
- **Workaround.** `respCh_start` in `Dsverify/Proof/github_com/hashicorp/raft/iface/Net.lean` (for `RPCResponse`): the
  same proof as `start_spsc`, with `P` and `R` functions of the names, and the names' `chanName` the channel's. No axiom.
- **Proposed change.** `start_spsc_dep` (generic in `V`) in `Spsc.lean`, next to `start_spsc` (which it generalizes).
  Facts about the channel model only.
- **Status.** Not yet proposed.

## Two `syscall` translations in one program: `crypto/rand`'s `sysrand` overlay (2026-12-02, pin bump `82b1a1e51`)

- **Limitation.** etcd-grove translates its own `syscall` (`Code/syscall.lean`, `TrustedCode/syscall.lean`: Errno,
  constants and the `fsExt` stubs that our `os` calls), with the same Lean names as Perennial's. At `7904bb071`
  Perennial's `crypto/internal/sysrand` overlay ended a failed read with `syscall.Exit(2)`, so `crypto/rand` (which
  raft imports) pulled Perennial's `syscall` into every raft closure: "environment already contains
  'Perennial.syscall.Exit.impl'".
- **Change (landed, `82b1a1e51`).** The overlay's exit branch is an empty loop (`AngelicExit`'s executions: the
  goroutine never returns, no deferred function, no recover; only the exit status unobserved), so `sysrand` imports no
  `syscall`. Reviewed OK (review-trusted, twice); approved by coordinator-E for Upamanyu (#76 7331209209).
- **Still open.** Any other Perennial package a program imports beside our `os` must not import Perennial's
  `syscall`/`os`; a general fix would be one `syscall` translation shared by both (Perennial's, extended with the
  file-system extension's stubs), not yet proposed.

## An atomic update that may use `notCrashed` (2026-12-03, etcd_safe K-7, `notes/etcd-crash-t7.md` § "K-7")

- **What is missing.** Iris's `AU <{…}> @ Eo, Ei <{…, COMM Q}>` (Perennial's `atomic_update`) has a plain fancy
  update for its accessor, so a client's update cannot use the generation's crash token `notCrashed`
  (`GooseLang/CrashToken.lean`), which the state interpretation owns and `wp_notCrashed_acc`/`wp_ncfupd`
  (`GooseLang/NotCrashed.lean`) lend only around a WP step. A client whose update opens an invariant shared with
  later generations (`inv N (P ∨ crashed ∗ Q)`) therefore cannot refute the crashed side inside a library's atomic
  update (the backend's crash commit invariant inside bbolt's `Tx.Commit`, `DB.Begin`, `DB.Close`). Perennial's
  channel specs already solve this for their own updates (`sendAu`, `recvAu`, ... are `ncfupd`s, `NotCrashed.lean`'s
  header), but not for `AU` in general.
- **Local workaround.** bbolt's three specs (proved in this repository) take the update as `ncAU nc A` (`if nc then
  notCrashed -∗ A⁺ else A`, `A⁺` committing `notCrashed ∗ Q`), and bbolt's proofs take the token with `wp_ncfupd` at
  each fire point; no Perennial change, no axiom (K-8, K-9).
- **Proposed general fix.** An `AU` variant whose accessor is an `ncfupd` (`|NC={Eo, Ei}=>`), with `aupd_aacc`/commit
  lemmas and `wp_atomic_nc`-based introduction, so that any library's atomic update can be used by a crash-aware
  client; `ncAU` would then be an instance. Not needed for the local workaround; to be designed and reviewed on its
  own (CLAUDE.md, "Changes to Perennial").

## `wp_step_ncfupd` (2026-12-03, K-8b, etcd-crash)

`wp_step_fupd` whose closing update (after the step) is a crash-token update `|NC={E2,E1}=>`: the state
interpretation the step holds owns `notCrashed`, as `wp_atomic_nc` uses before an atomic step. Needed by bbolt's
page-pool lock (`Proof/go_etcd_io/bbolt/Open/PoolNew.lean`, `dp_lock`: leases under the invariant's later are refuted
after the step, with the token), whose step is not atomic. Proved locally there (unfolds `wp.pre` once); belongs in
Perennial's `GooseLang/NotCrashed.lean` beside `wp_atomic_nc`.
### goose: names-only generic function signatures name their type parameters (2026-12-02, grpc-model)

- **What.** Goose translating `math/rand/v2` names-only emits the package's function table with
  `N`'s signature `go.signature.Signature [Int'] false [Int']`. That names the type parameter `Int`
  (a `GoString`) where a `go.GoType` is expected, so the module does not compile.
- **Workaround here:** grpc's model imports `math/rand/v2` only in its trusted choice points, so
  `grpc.toml` excludes the import (`"!math/rand/v2"`).
- **Proposed change (Perennial, goose):** a names-only generic function's signature uses its
  constraint or `go.any` for type parameters, or the function is left out of the table.
### goose: an alias of an imported alias is spelled out, not named (2026-12-03, pb37-h-pbfix)

- **What.** `protoadapt.MessageV2 = proto.Message` (itself `= protoreflect.ProtoMessage`) translates to
  `MessageV2.ty := go.GoType.Named go!"google.golang.org/protobuf/reflect/protoreflect.ProtoMessage" []`, while
  `proto.Message.ty := protoreflect.ProtoMessage.ty` (irreducible). The two are equal, but the instances
  (`TypeAssumptions`, the allocation's) are keyed on `ProtoMessage.ty`, so `wp_auto` makes no progress on
  `GoAlloc MessageV2.ty`.
- **Workaround here:** `protoadapt.MessageV2Of.wp_proof` rewrites `MessageV2.ty = proto.Message.ty` (proved by
  unfolding) before stepping.
- **Proposed change (Perennial, goose):** an alias whose target is a named type of another package translates to
  that package's `<T>.ty` (as `proto.Message`'s does), whatever chain of aliases leads there.

### Package init: no run-time read of a cell an initializer wrote through an init-time invariant (2026-12-03, #81 group D stage 3)

- **What.** `resolver`'s registry map and `grpclog/internal`'s logger cells live in init-time invariants
  (`Proof/runtime/InitInv.lean`), which only a holder of `ownGoState` (a package initializer) can open. Run-time
  code reads them:
  - `grpc.NewClient` → `getResolver` → `resolver.Get` reads the registry;
  - `logger.Infof` → `grpclog.InfoDepth` reads the logger cells.
  Freezing the cells into persistent points-tos would make an inserter (`passthrough`'s and `unix`'s `init`) refute a
  "frozen" state. That needs "my package is not initialized yet", and the init lemmas carry only lower bounds
  (`ownInitLb`, `wp_package_init_lb`).
- **Workaround here:** none. `grpc.NewClient` stays an axiom.
  `/shared/tmp/zeldovich-proving-3/grpc/d7/REGISTRY.md` has the options.
- **Proposed change (Perennial `Golang/Theory/Pkg.lean`, or this repository's `PkgInit.lean` plus `etc/gen-init.py`):**
  - an init body learns `σ !! self = some false`;
  - an import's `wp_initialize'_lb` preserves the entries of the packages it does not reach, and returns its own
    entry `true`.
  Then an importer's initializer (grpc's) can freeze a registry its imports filled.

## The process environment out of core GooseLang (2026-12-04, #80; Perennial branch `issue80-env-out-of-core`, `e50b44ef2`)

- **What.** Removes the core `state.env`, `GetEnvOp`/`GetEnvS`, `Crash.env`, `goose_env`/`goEnv`, `wp_GetEnv` and the
  adequacy theorems' `goose_env = σ.env` (the core half of `3d7ac3016`, reverted); `syscall.envGet.impl` becomes
  `ExternalOp "os" "Getenv"`, stuck without an extension named `os` (etcd-grove's `fsExt` provides it). Docstring of
  `crypto.fips140.godebugFips140`: why it stays opaque (GODEBUG combines the binary's default with the launch
  environment, which lives in an OS extension).
- **Cost in Perennial.** The specs and proofs of `syscall.envGet`, `syscall.Getenv` and `os.Getenv` (and their linked
  results) are deleted: in Perennial the `syscall.Getenv` Go model and `os.Getenv` go from proved to translated-only.
  Why: `envGet` is an extension operation Perennial cannot prove a spec of, and Perennial's `etc/gen-link.py` has no
  notion of a callee spec without a result there (a parametric `envGet.spec` would need a special case for this one
  stub); nothing in Perennial used them, and etcd-grove proves its own copies over `fsExt` (coordinator-E's OK,
  #80 7402175805).
- **Needed by.** Upamanyu's ruling (#80): the environment is OS-specific, not core. etcd-grove side: `notes/decisions.md`,
  "The process environment is the Linux extension's state".

## A slice's new capacity is zero: `make3`, `append`, `sliceGrow`, `Value.Grow` (2026-12-04, json-slice)

**Needed by** the encoding/json model's slice route (`unmarshalSlice`, `Unmarshal.spec.3`, posted on
#85 7411780165): into a nil `*[]*T` it calls `sv.Grow(1)` at the capacity, then `sv.SetLen(sv.Cap())`,
and decodes element `n` through `unmarshalPtr(sv.Index(n), …)`, which decodes INTO the element if it is
a non-nil pointer. The spec says each element is a fresh `T`; that needs every element in the grown
capacity to be nil. Go zeroes it (`growslice` allocates zeroed memory for pointer types), and so does
Perennial's semantics (`append_slice`'s growth branch is `make3 new_len new_cap`), but no spec says so:

- `wp_slice_make3`'s post has `ownSliceCap V sl` (the capacity past `len` with arbitrary values),
  where the semantics gives zeros;
- `wp_slice_append` likewise for the capacity of the new array when `append` grows;
- `internal.reflectcore.sliceGrow` (`append(s[:cap(s)], make(n-(cap-len))...)[:len]`) and so
  `SliceGrow`, `reflect.Value.grow`, `reflect.Value.Grow` return `ownSliceCap V s'` only.

So after `Grow(1)` and `SetLen(cap)` the elements past the first are unknown pointers, and the route's
spec is unprovable at `fce958def`. **The general fix** (a Perennial change on its own, not shaped by
this proof): a capacity predicate with known contents, `ownSliceCapVals V s vs dq` (`ownSliceCap` is
`∃ vs`), and posts that give `List.replicate _ (zero_val V)` where the semantics allocates (`make3`;
`append`'s growth branch; `sliceGrow`'s new part, the old capacity region keeping its values;
`Value.Grow` when `len + n > cap`). Status: not started; no workaround here (an axiom would be
trust; the spec cannot be weakened to stale elements without losing what both callers need).

Status (2026-12-04, js2): **done** as Perennial `slice-cap-zero` (`e52e4905b`, queued to land): the
predicates `ownSliceCapZero V s dq` and `ownSliceCapZeroFrom V s k dq` (`Golang/Theory/Slice.lean`),
`make3`/`MakeSlice` give the former, `Value.Grow` the latter from the old capacity on. The pin is at it
on `json-slice/2026-12-04`; the only break here was a name clash (bbolt's `slice_prefix_len`, renamed
`bbolt_slice_prefix_len`).

## `io.ReadAll` over a reader that fails: a spec with no `Read` from the failed state (2026-12-05, #85 hashkv3)

**Needed by** `http.ReadAll_ok` (`Proof/net/http/Axioms.lean`), the trust-boundary `io.ReadAll` of a request body.
Since the body reader has a failed state with no `Read` triple (`http.bodyFailed`, coordinator-E #85 7426660907;
`notes/axiom-review/http-bodyread-failed.md`), `ReadAll_spec` takes `prefixReaderOk rd Src Fail B e`, whose `Read`
leaves `Fail` after an error other than `EOF`. Perennial's proved `io.ReadAll.spec` takes `io.readerOk`, a `Read`
triple from every state the reader reaches, so `ReadAll_spec` is no longer an instance of it (it was, modulo
`ptrTyped` and the `2^60` bound, `notes/axiom-review/http-readall-src.md`). True of Go regardless: `io.ReadAll`
(`io/io.go:709-750`) returns at the first error.

**The general fix** (a Perennial change on its own): a reader contract "up to the first error" in `Proof/io/Reader.lean`
(this repository's `http.readerOkUntil Out ri S F E`: `io.readerOkOut`'s triple from `S`, an error leaving `F`), with
`io.readerOkOut ⊢ readerOkUntil` at `F := S`, and `io.ReadAll.spec` (and `io.ReadFull`, `io.Copy`, which also stop at
an error) proved over it, giving back `F` on an error. With it, and the request body's missing length bound (the
`2^60` premise), `http.ReadAll_ok` would be proved.

## `threadPool.giveBackL` for a copy under a later (2026-12-05, #85 h37)

**Needed by** `etcdhttp.peerLend_*` (`Proof/.../etcdhttp/PeerLend.lean`): a peer request borrows the gRPC run pool's
item (`threadPool.borrowL`, which gives `▷ R`) and, the item not being timeless, keeps the parts it does not use
under that later until the give-back; `giveBackL` takes `R`. Worked around locally by `etcdhttp.giveBackL_later`
(`isThreadPoolL N l γ R ∗ ownThreadLoan γ ∗ ▷ R ⊢ |={E}=> levelTok l`, `giveBackL`'s proof: the invariant keeps its
copies under its later anyway). **The general fix**: that lemma in `Perennial/Proof/ThreadPool.lean` beside
`giveBackL` (and the same for `giveBack`, `giveBackC`), `giveBackL` a corollary.

## A leveled wait-group join with the slot's level as a parameter (`tokJoinL` at slot level `s`) (2026-12-05, #84 cachelin bound (6))

**Needed by** perclient's `History` (`Proof/.../lintest/perclient/History.lean`): it runs one goroutine per client,
`wg.Add(1); go ...` (perclient.go:52-58). `WaitGroup`'s counter is an `int32` of the goroutines added and not done,
and the cache workload has `2w` clients with no bound below `2^31` (`RunCache.spec`; coordinator-E/Upamanyu, #84
7448747328, 7448942926). So the counter has to be bounded by the live goroutines (thread tokens), as Perennial's
`sync.tokJoinL` does. But `tokJoinL`'s slot keeps the fresh token's level `0` (the goroutine runs with
`threadTokFrom 1`), and `History`'s client goroutines lend `apply` their levels `0` and `1` (`perclient.applyTok`):
the cache's `Get` (with the client v3 specs) takes level `0`, and the cache workload's reader pool level `1`.

**Workaround** (temporary): `Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/perclient/TokJoinLS.lean`, a proved
copy of `Perennial/Proof/sync/WaitGroupTokJoinL.lean` (namespace `sync.tokJoinLS`) with the slot's level a
parameter `s`. The invariant holds the started goroutines' level-`s` tokens, `start` takes a level-`s` token, and
`Done` returns one. `start_threadTok`/`wp_fork` are not copied (the caller splits the fresh token). There is one new
lemma, `pending_two`: a level-`p` token besides a pending one gives `2 < threadBound GF`, so a caller can split levels
up to `2` off the fresh token. `History` uses it at pending level `0` (the adder's) and slot level `2`.

**The general fix**: parametrize `sync.tokJoinL` by the slot level (`tokJoinL` today is `s = 0`), with `start` at
level `s`, `wp_fork` splitting the fresh token at `s` (a `threadTok ⊣⊢ levelTok s ∗ (the other levels)` lemma in
`GooseLang/Threads.lean`), and `pending_two`. Existing users are unchanged at `s = 0`. Then `TokJoinLS.lean` goes,
and `History` names Perennial's join.
## `bytes.Reader`'s functions translated (`NewReader`, `Len`, `Read`) (2026-12-05, T5(b) of `notes/ttlhttp-plan.md`)

**Needed by** `leasehttp.TimeToLiveHTTP` and `RenewHTTP`: each sends `http.NewRequest(POST, url, bytes.NewReader(lreq))`.
- Perennial translates `bytes.Reader`'s type (fields `s`, `i`, `prevRune`), but `NewReader` is names-only (`Perennial/Code/bytes.lean:306`, no body).
- Worked around locally by the trust-boundary axiom `bytes.NewReader.wp_proof` (`Spec/bytes/NewReader.lean`, `Proof/bytes/NewReader.lean`; post `bytes.readerAt l bs`, `Proof/bytes/Reader.lean`).
- Review: `notes/axiom-review/bytes-newreader.md`. Coordinator-E, #89 7441270222.

**The general fix** (a Perennial change on its own): translate `bytes/reader.go` with its bodies (at least `NewReader`, `Len`, `Read`, `Size`), as `bytes.Buffer`'s are since mit-pdos/perennial#670. With it, `bytes.NewReader.wp_proof` is proved over the translation (`&Reader{b, 0, -1}`), and the axiom retires.

## `GMap`: lookups after folding inserts (2026-12-06, #88 W1)

**Needed by** `stateOfA_dumpA` (`Proof/.../examples/bbolt/etcdapi/ModelLemmas.lean`): a state rebuilt from its dump
is the state. Worked around locally by `foldl_insert_lookup_nmem` (inserting a list's entries leaves a key not in it
alone) and `foldl_insert_lookup_mem` (with distinct keys, each key maps to its entry's value), stated for `GoString`
keys. **The general fix**: both lemmas in `Perennial/Std/GMap.lean` for any key type.
## `DFrac` scaling: `dfScale d q` and its laws (2026-12-06, i88b R6)

**Needed by** bbolt's loan ledger (`Proof/go_etcd_io/bbolt/Inv/LoanDefs.lean`: `loanAuth g q` holds every lent
slice's bytes at its lent share scaled by `q`, so that the ledger is fractional and splits with the writer's state).
Iris's `DFrac` has composition but no scaling by a fraction. Worked around locally by `dfScale : DFrac → Qp → DFrac`
(`.own a ↦ .own (a * q)`, `.discard ↦ .discard`, `.ownDiscard a ↦ .ownDiscard (a * q)`) with `dfScale_one`
(`dfScale d 1 = d`) and `dfScale_add` (`dfScale d (p + q) = dfScale d p • dfScale d q`), in that file. **The general
fix**: `DFrac.scale` with these two laws (and `Fractional (fun q => l ↦*{dfScale d q} v)` as a corollary) in
iris-lean's/Perennial's `DFrac` module. Not proposed yet.

## `ghostMapElem_op`: a ghost map entry splits at any `DFrac` composition (2026-12-06, B4-R (P1))

**Needed by** the file extension's path claims at an unknown fraction (`GooseLang/Ext/Fs/TreeSharedClaims.lean`:
`osNames_dfracHalf`, `osSpine_dfracHalf`, `osPathS_dfracHalf`), which B4-R (P1)'s `crashK.srvOpen0Lent` uses to keep a
share of a `nameAtFQJ`'s directory side (whose `osPathS` is at an existential `DFrac`). Perennial's
`Perennial/Ghost/GhostMap.lean` has the `own` case (`ghostMapElem_fractional`) and the joining direction at any `DFrac`
(`ghostMapElem_combine`), not the splitting direction. Worked around locally by `Fs.gElem_op`
(`GooseLang/Ext/Fs/Ghost.lean`, marked as a local copy): `gElem hL γ k (dq1 • dq2) v ⊣⊢ gElem hL γ k dq1 v ∗ gElem
hL γ k dq2 v`, proved as `ghostMapElem_combine` is (`HeapView.frag_op_eqv`, `Agree.idemp`, `own_op`). **The general
fix**: `ghostMapElem_op (k γ dq1 dq2 v) : k ↪[γ]{dq1 • dq2} v ⊣⊢ k ↪[γ]{dq1} v ∗ k ↪[γ]{dq2} v` in `GhostMap.lean`
(perhaps with a `CombineSepAs`/`IntoSep` instance); `gElem_op` becomes a one-line corollary. Not proposed yet.

## `io.writerOkLe`: an `io.Writer`'s contract up to a length bound (2026-12-06, #88 W3e)

**Needed by** bbolt's `Tx.WriteTo.spec` (premise `io.writerOkLe w boltMaxMapSize …`, coordinator-E #88 7457573510)
and `server.snapshot` of the etcd-API workload, which writes a snapshot to a `*os.File`: a file's writer contract holds
only up to the model's bound (`io.writerStream`'s `lim`, `o0 + lim < 2 ^ 62`). Kept here beside `io.writerOk`
(`Proof/io/SectionReader.lean`: `io.writerOkLe`, `io.writerOk_le`). **The general fix**, to be proposed to Perennial
separately (designed on its own, not shaped by this proof): `io.Writer` contracts in Perennial's `io` with a length
bound, and their bridge from `*os.File`'s `Write`; move these definitions there when it lands. Propose it in its
final W/B form (`io.writerOkLe w L Wr B E`: a failed `Write` leaves the client's broken state `B`; coordinator-E #88
7458132819).

## `Fs`: rmdir of an empty directory takes the parent's whole call permission (2026-12-06, #88 W3e; for later, not this item)

**Found by** `server.snapshot` of the etcd-API workload (directory-claim route, coordinator-E #88 7460783217, option 3):
`wp_osRmdirS` (`GooseLang/Ext/Fs/TreeShared.lean`) needs `osCallPerm (callKey R d) 1` and `osCallS … 1`, where
unlink and the non-empty rmdir (`wp_osRmdirS_nonemptyW`) take any share. Linux needs less: removing an empty
directory `d/b` changes only the resolution of paths through `d/b`, which the caller's whole claim on `b`'s names
(`osNames J (.except []) (own 1)`) already covers. **The general fix**, an `Fs` change designed and reviewed on its own
(trusted-semantics-adjacent: the call log's `WholeG`): an empty-rmdir rule over a share of the parent's key plus the
directory's whole names claim. Not proposed yet; this item proceeds without it.

## `crypto/sha1`: specs of `New` and `(*digest).Sum` (2026-12-12, chord phase 3)

**Needed by** chord's `chordnet.VnodeId` (`sha1.New()`, two `Write`s through `hash.Hash`, `Sum(nil)`). Perennial
proves `Sum`, `digest.Reset`, `digest.Write` and `digest.checkSum` but has no spec of `New` or of the digest's `Sum`
method. Proved here, in the part `Chord/` (`Chord/{Spec,Proof}/crypto/sha1/{New,digest__Sum}.lean`, from
Perennial's `Reset`, `checkSum` and `boring.Unreachable`); `Sum` only at `in = nil`. **The general fix**, to be
proposed to Perennial separately: `New.spec` and `digest.Sum.spec` over any `in` (`in ↦* bs ∗ ownSliceCap`, result
`bs ++ sha1 m`), in `Perennial/Spec/crypto/sha1/`; then drop the local copies (`notes/chord-chordnet-notes.md`).

## time.AfterFunc: the callback's goroutine has no thread token (chord, 2026-12-12)

`time.AfterFunc.spec` takes the callback's WP without a `threadTok`: its proof forks the callback with
`wp_fork`. A callback that takes an `RWMutex` reader token from a thread pool (`RWMutexThreads`) needs
one. Proposal: `AfterFunc.spec`'s callback WP is `threadTok -∗ WP f() {{ ⌜no panic⌝ ∗ threadTok }}`,
proved with `wp_fork_tok_body` (a strengthening: the old form follows by framing the token). Local
workaround: `Chord/Spec/time/AfterFuncTok.lean`, proved from Perennial's `when`/`newTimer` specs.

## `math/rand.Float64` is not translated: a call is stuck (chord, 2026-12-12)

go-chord's `randStabilize` (`util.go`) calls `rand.Float64()` for the stabilization delay.
Perennial's `math/rand` translates the generator's integer functions only (`Code/math/rand.toml`:
`Float64` named, no body; `TrustedCode/math/rand.lean`: "a call of one is stuck"), so no spec can be
proved for `randStabilize`, and, the call being stuck, the robustness statement over chordnet cannot
be proved while it is reached (every node's stabilization timer reaches it). Needed: `Float64`
translated (`float64(r.Int63n(1<<53)) / (1<<53)` in Go's source; Goose's float conversions) or
modeled with a spec (any value in `[0, 1)`), and `randStabilize`'s float arithmetic
(`time.Duration(r*float64(max-min) + float64(min))`). Meanwhile: the named `sorry`
`randStabilize.wp_proof` (`notes/chord-gochord-notes.md`).
**On hold (2026-12-12, the user's decision, relayed by the chord coordinator):** no Perennial change
and no fork change is proposed for it; `randStabilize.wp_proof` stays a marked `sorry`.
**Resolved here (2026-12-12, the user's decision):** the fork computes the delay with `rand.Int63n`
(`notes/chord-plain-plan.md` §5, Q5), proved over Perennial's `Int63n` spec; chord no longer needs
`Float64`. A translation or model of `Float64` remains a general gap (Go's source uses `goto`).

## `encoding/binary.Write`: no spec (chord, 2026-12-12)

go-chord's `genId` writes a `uint16` into a `hash.Hash` with `binary.Write(hash, binary.BigEndian,
idx)`. Perennial translates `Write` with its body (the fast path: `intDataSize`, `encodeFast`, the
writer's `Write`) but specifies none of them, nor `bigEndian.PutUint16`. Proposal: `Write`'s spec for
fixed-size integers (the fast path) over `io.Writer`'s contract. Meanwhile: local specs under
`Chord/Spec/encoding/binary/` (in progress).
## `time.Time.addSec.spec`/`Add.spec`: what a stripped monotonic reading leaves (2026-12-09, #90 r20)

**Needed by** `Lease.refresh.spec`'s "the new expiry is never the zero `Time`" (`lessorTimeMuT`'s primacy conjunct):
Perennial's `addSec.spec` and `Add.spec` say only what a result *with* a monotonic reading is. Go's `stripMono` puts
`t.sec()` (`wallToInternal` plus the seconds field) in `ext`, and `addSec` then adds `d` saturated, so for `d ≥ 0` a
stripped result has `0 < ext`. Kept here: `Proof/time/AddMonoInterim.lean`'s `time.Time.addSec_strong` (Perennial's
`addSec` proof with that post), `time.Time.secOf_mono_pos`, and `time.Time.Add.monoSpec`'s new conjunct. **The general
fix**, to be proposed to Perennial separately: `addSec.spec`'s post stating the result's `ext` in both strip paths
(`secOf t + d` saturated), and `Add.spec` the stripped result's seconds (which the expiry tie's no-mono arm would also
read, note `lease-stage-b.md` r20 (3)). (#90 r23) A second local post now: `addSec_strong` gives `59453308800 + 2^33 ≤ ext'` for a
result `addSec` stripped (the seconds field left `[0, 2^33 − 1]`), and `Add.monoSpec` the same when `t.ext + d` did not
wrap; the general fix above would subsume both.

## The extensions' ghost state from the program's one `AllG` (2026-12-10, #90 P3, the clock tie)

**Needed by** the lease-timing cache's clock tie: the server's real-time bounds (`realTimeLbK`) are at the program's
`AllG`, the clock extension's (`ownRealTime`, `realTimeLb`) at `gooseClockGlobalGS.allG`, which `goose_init`
(`GooseLang/Adequacy.lean`) allocates from `Exts.global_init exts _ hPre.goosePreGExts`, a field of `GooseGpreS`
separate from `goosePreGAllG`; `Hwp` learns only `gooseInvGS = Hinv`, so `gooseClockGlobalGS = ⟨inferInstance, γ⟩` is
not provable (two `AllG GF` can differ in `ElemG`'s slot). **Workaround here**: a mirror invariant
(`Proof/.../leasetiming/ClockTie.lean`, `clockTieInv`: an authority over the KV names' clock at `n` with the extension's
`realTimeLb n`), allocated at the start (`clusterAllocN_tie`); coordinator-E's option (a), #84 7577991271. **The general
fix**, to be proposed to Perennial separately: `goose_init` allocates the extensions' global (and local) ghost state from
the one `AllG` (as Perennial's "one `AllG`" decision did for the receipts and threads): for an extension whose `PreG` is
`AllG GF`, `goose_init` passes `goosePreGAllG` and tells `Hwp` that its `GlobalGS`'s `allG` is the program's (or the
clock's `ClockGlobalGS` drops its own `allG` and uses `gooseAllG`). Then a clock's `realTimeLb` is directly an
`AllG`-level `monoNatLbOwn timeName` and the mirror can go. Status: recorded, not started.
## `fmt.Errorf` without `%w`: its result distinct from a given target error (2026-12-10, F12 (D1))

**Found by** `WAL.ReadAll`'s `hard` post as first approved (`errors.Is(err, io.ErrUnexpectedEOF)` answers `false`,
coordinator-E #84 7589013315, since superseded by 7589433193): one of the errors `ReadAll` can return is
`snapshotPrefix`'s `fmt.Errorf("wal: discontinuous segment sequence at %s", names[i])` (S/wal.go:922, through
`reopenAtRecord`), which has no `%w`. Go's result is a fresh `*errors.errorString`, so `errors.Is(e, t)` is `false` for
any target `t` allocated before it (`io.ErrUnexpectedEOF`), but Perennial's `fmt.Errorf` spec (`errorfErr`) gives no
distinctness of the result's pointer from an existing one, so neither `errTreeNot e t` nor `errIsNot e t` is provable
(the header of `Spec/fmt/ErrorfErrsNot.lean` leaves this case out). Not worked around: the route was dropped (the
Repair route instead). **The general fix**, to be designed on its own: `fmt.Errorf`'s post, when the format has no
`%w`, gives the result as an `*errors.errorString` at a freshly allocated location (e.g. its `s` field's points-to
owned, or a `⌜e ≠ t⌝` for every `t` whose cell the caller holds persistently), from which `errTreeNot e t` follows for
every pointer target `t` (`errTreeNot_errorString`). Not proposed yet.

## `sort.Sort` of sorted input stores nothing; `context.WithTimeout(context.TODO(), d)` (2026-12-11, m1-adv)

**Found by** `config.ServerConfig.advertiseMatchesCluster` (`server/config/config.go:261-267`), proved on the m1-adv
branch. (1) `urls.Sort()` sorts the configuration's own entry of `InitialPeerURLsMap` in place, a slice the proof holds
read-only (`↦*□`). Perennial's `sort.Sort` spec asks for a `Swap` that stores, so no spec says that on input already in
order (by `Less`) `sort.Sort` stores nothing (insertion sort swaps only on `Less(data[j], data[j-1])`; pdqsort's first
round sees `increasingHint` and `partialInsertionSort` returns without a swap). **Worked around** locally:
`sort.Sort.specShort` (`Spec/sort/Sort.lean`, proved in `Proof/sort/Sort.lean` over the code): a list of at most one
element, where `Sort` returns after `Len()`; the deployments give each member one URL (`config.advOk`). **The general
fix**: a `sort.Sort` spec over a read-only receiver whose `Len`/`Less` say the data is sorted, with no `Swap` called.
(2) Perennial proves `WithCancel(TODO())` (`wp_WithCancel_TODO_of`) and `WithTimeout(Background())`
(`wp_WithTimeout_Background`) but not `WithTimeout(TODO())`. **Worked around** by a local copy of Perennial's
`Background()` proof with `TODO()` (`Proof/context/WithTimeoutTodo.lean`: `deadlineSpec_todo`,
`wp_propagateCancel_todo_any_of`, `isParentCtx`'s `TODO()` case, all Perennial's). **The general fix**: the `TODO()`
cases of `WithDeadlineCause`/`WithDeadline`/`WithTimeout` in `Perennial/Proof/context/WithDeadlineBackground.lean`
(the same proof, parametrized by the empty parent). Not proposed yet.
## MonoNat: discard the authority (2026-12-12, G5, raftcrash)

**Found by** the WAL keep's commit bound (ledger 5a7264a25f): at a crash, the keep discards the authority
`monoNatAuthOwn γ 1 c`, so that lower bounds minted before the crash still check `j ≤ c` afterwards.
`Perennial/Ghost/MonoNat.lean` has no persistent/discarded authority and no lemma to discard it. **Worked around
locally** in `InvWalCrash.lean`, clearly marked: `rnCommitFrozen γ c := own γ (MonoNat.auth DFrac.discard
(MaxNat.ofNat c))`, `rnCommit_freeze` (Iris's `MonoNat.auth_persist` via `own_update`), and `rnCommitFrozen_lb`
(`MonoNat.both_dfrac_valid`). **The general fix**: `monoNatAuthOwn` over a `DFrac` (or a `monoNatAuthDiscarded`),
with `mono_nat_own_persist : monoNatAuthOwn γ q n ==∗ monoNatAuthDiscarded γ n`, its `Persistent` instance, and
`monoNatLbOwn_le_discarded`. Status: recorded; to propose on a Perennial branch once G5 is green (coordinator).

## `go.GoStringLt` is a strict total order (2026-12-15, chord O1)

`Perennial/Golang/Defn/String.lean` defines `GoStringLt` (byte strings, lexicographic) with no lemmas.
chord's `RingOrder.lean` proves `goStringLt_irrefl`, `goStringLt_trans` and `goStringLt_trichotomy` locally
(by induction on `List.Lex`) for its ring order. **The general change**: these three next to the definition
in Perennial (with `GoStringLe`'s reflexivity and totality), and `compareResult`'s readings as `GoStringLt`
(chord's `RingOrderB.lean`: `cmp_eq_one`, `cmp_eq_neg`, `cmp_ge`) next to `bytes.Compare`'s spec. Status:
recorded, to propose on a Perennial branch.

## Interface values carry no typing (2026-12-15, #94 N2, `CloseIdleConnections`)

`GoInterfaceOk` (`Perennial/GooseLang/Lang.lean:438`) is a pair `(ty, v)` with no invariant, so nothing says that the
`v` of an interface whose `ty` is `ptr T` is a location `#l`, or even not a panic value; `intoVal_not_panic` covers
only `#x`. `http.CloseIdleConnections_implOk` therefore keeps the typing claim `∃ tr, ⌜ti.v = #tr⌝` in its post (Go's
typing, not the body's), and has no witness: a model body cannot apply a raw `val` that might be `PanicV` (`AppLCtx`
needs `v.isPanic = false`). **A design item, not a request**: an invariant on `GoInterfaceOk` (every interface value Go
makes has a well-typed `v`), or a typing judgment on values interfaces carry, would make such facts lemmas. Analysis:
`notes/axiom-review/pinN2-http.md`, "`CloseIdleConnections`". Status: recorded; no Perennial change proposed.

## `strings.Fields`'s axiom was false on non-ASCII input (2026-12-16, #94 pinP) -- DONE (Perennial `02603731b`, perennial#748; pin bump `p2-pinP-fields/2026-12-16`)

Perennial's `strings.Fields.wp_proof` axiom was false: its `splitFields` split only at ASCII white-space bytes,
while Go's `Fields` also splits at U+0085, U+00A0 and the White_Space code points (`strings.Fields("a b")`
is `["a" "b"]`). Retired by proof in Perennial (`Fields`, `FieldsFunc`, `unicode.IsSpace` translated with bodies;
`splitFields s := fieldsFunc unicode.isSpace s`; Perennial `notes/false-axioms.md`). Our one caller,
`grpc.parseServiceConfig`, only compacts fixed ASCII strings and was unaffected (ledger,
`notes/specs-only/ledger.md`, 2026-12-16).

## fmt: `%v` of a value with no `String`/`Error` method (a struct holding a map) is stuck (2026-12-19, #99 boot)

- **Limitation.** `pp.printValue` is a stuck trusted stub (`Perennial/TrustedCode/fmt.lean`, `pp.printValue.impl`),
  so `fmt.Sprintf`'s spec covers only its verified subset (`Spec/fmt/Sprintf.lean`, `fmt.Arg`: integers of the
  predeclared types, bools, nil, strings, `[]byte`, values with `Error()`/`String()`). Any other argument
  (a struct, a map, a named string or integer type) reaches `printArg`'s default case, `handleMethods` (false),
  then `printValue`: no WP can be proved through it.
- **Where it bites.** etcd's `(*featureGate).SetFromMap` (`pkg/featuregate/feature_gate.go:247`) ends with
  `f.lg.Info(fmt.Sprintf("feature gates: %v", f.enabled))`, `f.enabled` an `atomic.Value` (`struct{ v any }`
  holding a `map[Feature]bool`; Go prints `{map[CompactHashCheck:true InitialCorruptCheck:false]}`). The dist
  server's `featureGate` (#99, f8b106da6e0) calls it, so `etcd_safe`'s boot needs it. Its `Warn` lines
  (`%s` of the named `Feature`) are stuck too, but `SetFromMap.spec` excludes them (GA and deprecated
  features only; the server's are alpha).
- **Workaround here.** None that keeps the approved Go: `SetFromMap.spec`
  (`Spec/go_etcd_io/etcd/pkg/v3/featuregate/featureGate__SetFromMap.lean`) is stated, its proof is not written
  (and `SetFromMap` is not translated yet: `featuregate.toml`). Program alternative, needing approval:
  `featureGate` through `OverrideDefault` (no `%v` line for an alpha feature; `Enabled` then answers the new
  default, as it would the set value).
- **Proposed change.** A model of `printValue` for the kinds etcd prints: structs (`{f1 f2}`), interfaces (the
  dynamic value), maps with string-kind keys sorted (`internal/fmtsort` on strings) and bool/string/integer
  values, named string and integer types (their underlying value) -- over Perennial's reflect model, with a
  `fmt.Arg` case per kind (or one `Arg.any` whose output is unspecified but which never gets stuck, enough for
  log lines). General, not shaped by this caller: every `%v` of a struct in a log line hits it.

## A fully owned slice of structs is shorter than `maxAddr` (2026-12-20, #99 gate)

- **Where.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/KvHashSliceBound.lean` (local), for
  `corruptionChecker.uncheckedRevisions`: `slices.SortFunc`'s spec needs `≤ 2^62` elements, and the slice is
  `Hashes()`'s, of unknown length.
- **Limitation.** `ownSlice_length_lt_maxAddr_of_cells` (`Golang/Theory/SliceBounds.lean`) needs each element's
  points-to to be one heap cell holding `#v`; a struct (or any integer: `bytesPointsto`) is not.
- **Proposed change.** Its statement for a cell `h l` of value `g v` the element's points-to contains
  (`ownSlice_length_lt_maxAddr_of_cellsF`, same proof), and an instance-level lemma giving such a cell for every
  `TypedPointsto` of a nonzero-size type (a struct's first field, an integer's first byte). General: every
  `SortFunc` of a slice built elsewhere needs it.
- **Partly done** (perennial#786, in the pin since `e02d097ba`, 2026-12-28): `ownSlice_length_lt_maxAddr_of_fields` bounds a slice of structs
  through a field that is one heap cell. `KvHashSliceBound.lean` is not ported to it.

## `fmt.Sprintf`'s result is not known to be shorter than the address space (2026-12-28, `RaftCluster.String`)

- **Where.** `membership.RaftCluster.String` (`cluster.go:213`) joins the members' `%+v` texts with `strings.Join`, whose spec needs the total length.
- **Limitation.** `fmt.Sprintf.spec` says what the text is (`Out`), not how long. The printer's buffer is a `[]byte` it owns, so the text is
  shorter than `maxAddr`.
- **Workaround here.** `Spec/fmt/SprintfLen.lean` and its proof: `Sprintf`'s proof again, with that bound in the post (`fmt.Sprintf.wp_proofLen`).
- **Proposed change.** The bound in `fmt.Sprintf.spec`'s own post, and in `Sprint`'s and `Sprintln`'s. Not proposed yet.

## `strings.Join`'s spec stops at `2^61` bytes, not at Go's limit (2026-12-28, `RaftCluster.String`)

- **Where.** `peersMax` (`rafthttp/Net.lean`) is `2 ^ 13` for now, `2 ^ 20` until 2026-12-28: `RaftCluster.String` joins the members' texts, each
  known only to be shorter than `2 ^ 47` bytes.
- **Limitation.** Go's `Join` panics when the length overflows an `int`, at `2 ^ 63`. The spec's `2 ^ 61` is `Builder.Grow`'s: it allows for any
  capacity the builder has, and `grow` doubles it. `Join`'s builder is new and has none.
- **Proposed change.** `Grow`'s spec at the builder's capacity, and `Join`'s at Go's limit (with the check on `len(sep)`, which is a little stricter).
  By count, `2 ^ 16 - 1` members then fit. Not started. `2 ^ 20` also needs a bound on the members' names and URLs in the bootstrap contract.

## `fmt.Fprintf` to a `strings.Builder` has no spec (2026-12-28, `RaftCluster.String`, grpc's `Peer.String`)

- **Limitation.** `fmt.Fprintf.spec` takes any writer with a spec of its `Write`; the instance for a `*strings.Builder` is each user's to prove.
- **Workaround here.** `Proof/fmt/FprintfBuilder.lean` (`fmt.wp_Fprintf_builder`), shared by the two users.
- **Proposed change.** The lemma in Perennial, beside `strings.Builder`'s specs. Not proposed yet.

## Goose evaluates a `case` list from right to left (2026-12-24, real start-up, a soundness gap)

- **Where.** `goose/goose.go`, `switchStmt` (line 1399 at `cef3bd01c`): the condition of `case e0, e1` is built as
  `getCond(1) || getCond(0)`, so `e1` is evaluated first, and `e0` not at all when `e1` matches. Go evaluates them from
  left to right and stops at the first match.
- **Why it matters.** `var a []int; switch 0 { case a[0], 0: }` panics in Go; its translation tests `0` first and does
  not. Seen in etcd's `newListener` (`client/pkg/transport/listener.go:66`, `case lnOpts.IsTimeout(),
  lnOpts.IsSocketOpts():`), where both calls only read, so its proof is right either way.
- **Workaround here.** None needed. Read from the translator's code and the generated `newListener`; no Go program was run.
- **Proposed change.** `X: cond, Y: getCond(i)` in that loop. Every translated `case` with a list changes.

## `bytes.Buffer.Cap` is not translated (2026-12-24, real start-up, cmux) -- DONE (perennial#772, pin `9d4e66fab`, 2026-12-25: `Spec/bytes/Buffer__Cap.lean` deleted, `cmux_links` without the hypothesis)

- **Where.** cmux v0.1.5's `bufferedReader.Read` (`buffer.go`), which every connection of a cmux listener reads through:
  once sniffing is over it tests `s.buffer.Cap() != 0`. Perennial lists the methods of `bytes` it translates
  (`Perennial/Code/bytes.toml`), and `Cap` is not one, so the call is stuck.
- **Proposed change.** Add `"Buffer.Cap"` to that list, with a spec: under `bytes.ownBuffer l bs`, it returns some
  `n` with `bs.length <= n`, and gives the buffer back. The body is `return cap(b.buf)`; nothing trusted.

## `io.MultiWriter` is not translated (2026-12-24, real start-up)

- **Where.** grpc's `grpclog.NewLoggerV2(io.Discard, os.Stderr, os.Stderr)`, which etcd's `Config.SetupGlobalLoggers` calls: `combineLoggers` hands two writers
  that are not `io.Discard` to `io.MultiWriter`. `Perennial/Code/io.toml` translates its type `multiWriter` and not the function, so the call is stuck.
- **Done (pin `9d4e66fab`, 2026-12-25; perennial#772).** Perennial translates and proves it; `Spec/io/MultiWriter.lean` is proved from its spec
  (`Proof/io/MultiWriter.lean`), and `strings.LastIndexByte` likewise. What follows was before that.
- **Workaround here.** The spec `Spec/io/MultiWriter.lean` was a hypothesis of `embed.Config.SetupGlobalLoggers.wp_linked` and `etcdmain.startEtcdOrProxyV2.wp_linked`.
- **Proposed change.** Add `"MultiWriter"` to that list, with the spec; nothing trusted. Tried on a copy of the pinned Perennial: goose translates the body, and the spec
  was proved over it with no axiom of either repository.

## `log.New(io.Discard, ...)` is not known to discard (2026-12-25, real start-up)

- **Where.** etcd's `embed.serveCtx.serve` gives its HTTP server `log.New(io.Discard, "etcdhttp", 0)` as `ErrorLog`. `httpSrvCfgOk` (branch `p2-su-serve-fix`), what the
  axiom of `(*http.Server).Serve` asks of the configuration, wants that logger's `isDiscard` to be true. `log.ownLogger`, the post of `log.New.spec`, only says that
  `isDiscard` holds some boolean.
- **Proposed change.** `ownLogger` takes the boolean, and `Logger.SetOutput` and `New` give `out = io.Discard` for it. Nothing trusted: both bodies are translated.
## `bytes.IndexByte` is not translated (2026-12-25, real start-up, cmux)

- **Where.** `bufio.(*Reader).ReadSlice`, so `ReadLine`, with which cmux's matcher `HTTP1` reads a connection's first line. `Perennial/Code/bytes.toml` lists
  neither `IndexByte` nor the import `internal/bytealg`, so the call is stuck. Its body is `return bytealg.IndexByte(b, c)`, which Perennial does translate
  (from Go's generic version), without a spec (it has `IndexByteString`'s).
- **Workaround here.** The spec `Spec/bytes/IndexByte.lean` (the first index of `c`, or `-1`; the slice only read) is a hypothesis of `bufio.Reader.wp_ReadLine`
  (`Proof/bufio/ReadLineLinked.lean`) and `cmux.wp_HTTP1` (`Proof/github_com/soheilhy/cmux/HTTP1Linked.lean`).
- **Proposed change.** Add `"IndexByte"` and the import `internal/bytealg` to `bytes.toml`, with this spec and `internal/bytealg.IndexByte`'s; nothing trusted. Not tried.

## `time.Duration.String` is only known to return some string (2026-12-25, real start-up)

- **Where.** `mainArgs` (`examples/etcd/dist/server/MainArgs.lean`), the command line for a member run by etcd's own `main`, has the text of a period (`--corrupt-check-time`), which etcd
  reads back with `time.ParseDuration`. A Go program builds that text with `Duration.String`. Perennial translates `String`, `format`, `fmtInt` and `fmtFrac` with their bodies, but its
  specs say how many bytes are written, not which.
- **Workaround here (proved, no axiom).** `Spec/time/{fmtInt,fmtFrac,Duration__format,Duration__String}.lean`, with their proofs and `Proof/time/DurationLinked.lean`: `String` returns
  `time.durationString`, the text of any duration, `-` included. `time.durationText` was here already (`Spec/time/ParseDuration.lean`).
- **Proposed change.** These four specs in place of Perennial's, with the definitions of the text and `Proof/time/{DurationTextFacts,DurationFormat}.lean`. General facts of the standard
  library: they belong there. A caller that names the result of `String` and drops the postcondition (`as %s -`) has to be adapted. Nothing trusted.
- **Retired (2026-12-27).** Landed as mit-pdos/perennial#778, in the pin since `3fb1bba0f`: our copies are deleted, and `time.Duration.String.argOk`
  (`Spec/time/Duration__String.lean`) is stated over Perennial's spec.
