# #94 batch S, sub-batch misc: semver.NewVersion, types.NewURLs, encoding/gob's `?[?]`, QuePaxa's registrations (2026-12-16, zeldovich-proving-2)

Coordinator-E's rulings on #94: pin a names-only function to an `opaque` body and restate its axiom over it, with a
witness that produces the axiom's real post where one is honest (7742502006), a finding where it is not (7742572960);
a witness takes no class its axiom lacks (7752184518).

| axiom (new) | was | rows | outcome |
|---|---|---|---|
| `semver.NewVersion.implOk` | `semver.NewVersion.wp_proof` | `unpinned … semver/v3.NewVersion` | **pinned**, no witness (finding below) |
| `types.NewURLs.implOk` | `types.NewURLs.wp_proof` | `unpinned … types.NewURLs` | **pinned + witness** `types.NewURLs.implOk_witness` |
| `raxos.msg.pb{ProposerMessage,DecideRequest,Decisions}T_reqReg`, `pb{RecorderResponse,DecideResponse,Empty}T_repReg` | unchanged | 18 `dyn-cb` (`.Error`, `.Get`, `.Put`) | **witnesses** `<axiom>_witness` (statements unchanged) |
| `encoding.gob.{NewEncoder,NewDecoder,Encoder.EncodeW,Decoder.Decode}.implOk` | unchanged | 4 `unpinned … ?[?]` | **finding: a gate artifact** (below); nothing changed |

## `semver.NewVersion` (semver v3.5.0, `version.go:176`)

**Proved instead?** No: `NewVersion` calls `coerceNewVersion` (`version.go:249`), whose first step is
`looseVersionRegex.FindStringSubmatch(v)` (`regexp`, untranslated; the package variable is names-only, its
initializer `init.1` a no-op model), then `strconv.ParseUint`, `strings.TrimPrefix`, `validatePrerelease`,
`validateMetadata`, `fmt.Errorf`. Without a translated `regexp` the body cannot be proved.

**Pinned.** `Code/github_com/Masterminds/semver/v3.toml`: `trusted` gains `NewVersion`; `opaque NewVersion.impl`
in `TrustedCode/github_com/Masterminds/semver/v3.lean` (NEW trusted entry, Go `version.go:176`); the axiom is
`semver.NewVersion.implOk [semver.Assumptions] : semver.NewVersion.implSpec NewVersion.impl` (`implSpec` = the old
`spec` with the body in place of `@! NewVersion`); `semver.NewVersion.wp_proof` is a theorem from it
(`func_unfold`). Callers unchanged (`MustParse`, `version.Cluster`, `InitLinked`, the Links: they already had
semver's `Assumptions`).

**No witness: witness needs a GooseLang model of `semver.parse`.** The post is functional (`semver.parse s = some x`
with `v ↦□ x`, the error exactly when `semver.parse s = none`), so a closed body must compute `semver.parse`
(`Parse.lean`: the length bound, the optional `v`, the split at `+`/`-`/`.`, `ParseUint`'s bound, the identifier
checks, `validatePrerelease`'s leading zeros) in GooseLang. Feasible (a loop over the bytes), not small. The
transliteration `examples/axiomcx/semverparse` is Go; translating it as the model (a goose project of its own) and
proving it equal to `semver.parse` is the route.

## `types.NewURLs` (etcd fork, `client/pkg/types/urls.go:28`)

**Proved instead?** No: the body calls `strings.TrimSpace` (Perennial's `strings`: names only, no spec) and
`net.SplitHostPort` (the main tree's `net`: names only). Proving it would trade this axiom for two new
trust-boundary axioms over names-only functions (themselves unpinned rows), not strictly better. Everything else
it calls has a proof here: `url.Parse` (translated, `Spec/net/url/Parse.lean`), `URLs.Sort`, `errors.New`.

**Pinned.** `Code/go_etcd_io/etcd/client/pkg/v3/types.toml`: `trusted = ["NewURLs"]`; `opaque NewURLs.impl` in the
new `TrustedCode/go_etcd_io/etcd/client/pkg/v3/types.lean` (NEW trusted entry, Go `urls.go:28`), with its empty
`ManualProof/go_etcd_io/etcd/client/pkg/v3/types.lean`; the axiom is
`types.NewURLs.implOk [types.Assumptions] : types.NewURLs.implSpec NewURLs.impl`; `types.NewURLs.wp_proof` is a
theorem from it, taking `types.Assumptions` (the server's Link has it, as for `types.ID.wp_String`).

**Witness** `types.NewURLs.implOk_witness [types.Assumptions] (hParse : url.Parse.spec) : types.NewURLs.implSpec
netutil.stringsToURLs.impl`: the model is the **translated body of etcd's `netutil.stringsToURLs`**
(`pkg/netutil/netutil.go:207`: `url.Parse` of each string, appended to a fresh slice), proved over `url.Parse`'s spec
(a spec over a translated body, pinned by `types.Assumptions`' `import_url_Assumption`), with
`netutil.parseURL_plainPeer`. It produces the axiom's whole post: as many URLs as strings, each
`netutil.peerURLOf s`, so `types.parsedPeerURL s`; the input slice given back; a nil error. The class it takes is
the axiom's (added to the axiom, premise only: 7752184518).

Go evidence for the post (all return paths of `NewURLs` on `plainPeerURL` strings, `urls.go:28-58`): `len(all) > 0`
(`ss ≠ []`) so not the `"no valid URLs given"` return (`:30-32`); `TrimSpace` is the identity (no space byte);
`url.Parse` succeeds with scheme `http` (`netutil.parseURL_plainPeer`), so not `:36-38`; `SplitHostPort(u.Host)` of
`host:port` with one `:`, no brackets, a non-empty host succeeds (`net/ipsock.go:165`), so not `:42-44`; `u.Path ==
""`, so not `:46-48`; the `default` arm (`:51`) is not taken; `us.Sort()` and `return us, nil` (`:55-57`).

## The QuePaxa registrations (`QuePaxa/Proof/raxos/replica/src/PerTypeConsensus.lean`)

**What the rows are.** Each axiom is an equation `grpcReqModelOf GF T = some rec` (or `grpcRepModelOf`) over the
`opaque` registry. The record's `send` field names `isPkgInit` of the `src` package, whose package facts (`os`'s and
`io/fs`'s `fmtErrorOk`, i.e. `fmt.stringMethodSpec`'s `.Error`; grpc `mem`'s `defaultPoolOk`, `.Get`/`.Put`) the
walk meets inside an equation, which has both polarities (`dyn-cb`: class X of the dyn proposal). The equation
claims nothing about those facts: both sides hold the same record.

**Reshaped or witnessed?** Witnessed, statements unchanged. `consensusReqModel` / `consensusRepModel` (same
arguments as the registries) map the service's three request (reply) types to their records and every other type to
none; `<axiom>_witness : consensusReqModel GF T = some rec` (by `simp`, the types' names distinct). One model per
role for its three axioms, so the three registrations hold together. Lean's axioms only; no hypotheses (the witnesses
take fewer classes than the axioms: no `HasExt netExt`, no package `Assumptions`). A valid witness clears the
axiom's `dyn`/`dyn-cb` rows. Reshaping (moving the facts out of the record) would change `ProtoMsgT`'s fields, shared
with every grpc message model: not done.

## encoding/gob's `?[?]` rows: a gate artifact (not fixed here; for the gate's owner)

`etc/pin-check.py -v`'s raw output (`/shared/tmp/ps2/pingate4/rawNew.jsonl`, the same on this base) for each of the
four: `{"key":"?[?]","kind":"func","via":"Perennial.ReflectOpStep","where":"concl","implName":"_pinCheckVar.impl"}`.
The four axioms are the only ones in the tree stated at a **concrete** extension list: `SwiftPaxos/Proof/encoding/
gob/ImplOk.lean` has `attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp …` (the SwiftPaxos
part's vocabulary, `swiftLibsOf π`, `HasExt … netShaExtsSemantics …`, is built over it). Their Hoare triples unfold
to `wp` at `netShaExtsSemantics`, a reducible definition the walk unfolds down to `reflect_semantics`'s
`ReflectStep`/`ReflectOpStep` (`Perennial/GooseLang/Ext/Reflect/Impl.lean:238`), whose `"FuncResolveAt"` case steps
to `GoInstruction (FuncResolve f ts)` for an **existentially bound** `f` (a translated `internal/reflectcore` helper the
program names by `go.funcAtArg f`). The walk keys that `FuncResolve` `?[?]` and no pin can match it.

It is not a claim of the axiom about a table entry: it is the semantics of the reflection extension, which every
axiom stated over abstract `[GooseExts] [GooseSemantics]` binders also runs under without the walk seeing it (an
`opaque` body can call `FuncResolve` on anything either way). A witness does not clear it (the gate clears only
`dyn`/`dyn-cb` by witness; `Decoder.Decode.implOk_witness` is rejected anyway, "`Decoder.Decode.impl` applied to
non-variables").

Fixes, for the gate's owner or E: (1) the walk does not descend into an extension's step relation
(`ExtSemantics.step`, `ReflectOpStep`), as it does not for an abstract `GooseSemantics`; or (2) restating the four
axioms over abstract instance binders, which means rebasing the SwiftPaxos part's vocabulary (`Vocab.lean`,
`Defs.lean`, `Base.lean`'s `SwiftLibs` over `HasExt … netShaExtsSemantics …`) off the concrete `netShaExts`: a
refactor of a part no headline result reaches, out of this batch's scope.

## NEW trusted entries (for E)

- `semver.NewVersion` (goose `trusted`, `opaque github_com.Masterminds.semver.v3.NewVersion.impl`): semver v3.5.0
  `version.go:176`.
- `types.NewURLs` (goose `trusted`, `opaque go_etcd_io.etcd.client.pkg.v3.types.NewURLs.impl`): etcd fork
  `client/pkg/types/urls.go:28`.

No new axiom: both `implOk` are restatements of the old axioms over the opaques.

## Checked

`etc/PinCheck.lean` on the three modules (VM, 2026-12-16, after a targeted build): `types.NewURLs.implOk` no unpinned
entry, witness valid (`NewURLs.impl := stringsToURLs.impl`, no extra class); `semver.NewVersion.implOk` no unpinned
entry; the six registrations' witnesses valid (`grpcReqModelOf := consensusReqModel`, `grpcRepModelOf :=
consensusRepModel`, no extra class), which clears their `.Error`/`.Get`/`.Put` rows. The Links that apply
`types.NewURLs.wp_proof` (now taking `types.Assumptions`) and `semver.NewVersion.wp_proof` are left to the lead's
full build.

**2026-12-23 (#102 item 12, coordinator-E #91 8012782627):** `types.NewURLs` is translated with its body and proved with the same
statement, over `strings.TrimSpace`, `url.Parse`, `net.SplitHostPort` (translated and proved with it), `URL.String` and `sort.Sort`;
its axiom, witness and opaque body are gone.
