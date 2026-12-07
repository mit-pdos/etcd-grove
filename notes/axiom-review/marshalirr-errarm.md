# Axiom review: `proto.MarshalIRR.spec`'s strengthened error arm (2026-12-06)

Independent, non-author review. Branch `p2-a3/2026-12-06`, commits `8b72e4b881` and `8e28eac81e`
(cherry-picks of `2e70693f2e` and `46aa7559dd`): `Spec/google_golang_org/protobuf/proto/MarshalIRR.lean`,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/IrrModel.lean` (`irrStrings`, `irrUtf8Ok`). The error arm
went from `⌜err ≠ nil⌝ ∗ applyErrIs err` to

    ⌜err ≠ nil ∧ ¬ apply.irrUtf8Ok rq⌝ ∗ applyErrIs err ∗ notCtxTree err ∗ ⌜proto.marshalErrIs err⌝ ∗
      v3rpc.errMsgP err proto.marshalErrMsg

Pins: protobuf-go v1.36.12, etcd fork `a86c6b48653c` (`etc/goose.py:609`), Go 1.27.3. Go evidence:
`marshalirr-errarm-gotest/` (module `marshalerrarm`; `errarm_test.go.txt`, `extra_test.go.txt`, `followup_test.go.txt`, `go.mod.txt`: rename to run), output `marshalirr-errarm-gotest/test-output.txt`
(`GOTOOLCHAIN=go1.27.3 go test -v -count=1 ./...`, PASS). No Lean was run (instructed not to); the
counterexample's Lean proof is sketched, not written.

## Verdict

**REFUTED** (check 4): the new claim "Marshal fails only if `¬ irrUtf8Ok rq`" is false of Go, because
the premise `internalRaftRequestIs p rq` does not cover everything `proto.Marshal` reads: a field outside
the footprint (`CompactionRequest.Physical`) can be written by another goroutine during `Marshal`, which
then fails with a size mismatch on a request with no string field at all. The old arm admitted that
error (an `*errors.errorString` leaf); the new arm does not (`marshalErrIs`, `marshalErrMsg`, and
`¬ irrUtf8Ok` are all false of it). Checks 1-3 are otherwise sound: the content of the arm is exactly
right for the UTF-8 errors.

## Check 1: failure iff a proto3 `string` field is invalid UTF-8 — SOUND (as a list of positions)

- Descriptor walk from `etcdserverpb.InternalRaftRequest` (`TestStringPositions`): 38 message types
  reachable, all proto3, no map fields, no extension ranges (`v2` is `reserved`,
  `raft_internal.proto:28-29`; `etcdserver.proto` is proto2 but holds only `Metadata`, unreachable). 26
  `string` fields reachable, exactly `irrStrings`' 25 positions plus `DowngradeVersionTestRequest.ver`
  (`rpc.proto:1178`); one repeated (`membershippb.Attributes.client_urls`), no maps. Field by field
  against the Lean list: each `irrStrings` entry names the field the per-request predicate binds to that
  model component (`InvRequest.lean:215-422`: `headerIs` Username, `authenticateIs` Name/Password/
  SimpleToken, `authUserAddIs` Name/Password/HashedPassword, `memberAttrSetIs` Name and `ClientUrls`'s
  elements, ...). The model's `GoString × GoString × GoString` of `authRoleRevokePermission` takes only
  `.1` (role); key and range end are `bytes` (`rpc.proto:1329-1330`). Correct.
- Every position, six invalid strings (`\xff`, `a\x80b`, overlong `\xc0\x80`, surrogate `\xed\xa0\x80`,
  `\xf4\x90\x80\x80`, truncated `\xe6\x97`), the repeated one as `["ok", bad]`: `proto.Marshal` fails on
  the generated type (fast path, `impl.errInvalidUTF8`) and on `dynamicpb` over the same descriptor
  (reflective path, `*errors.prefixError` naming the field). Six valid strings (incl. `""`, `\x00`,
  `U+10FFFF`) succeed and round-trip (`TestEachPositionFails`).
- Every `bytes` field invalid UTF-8 (keys, values, range ends, compare values, nested txn, revoke-
  permission key), a nil `LeaseCheckpoint` element and raw unknown bytes: Marshal succeeds
  (`TestBytesNotChecked`): only string fields are validated. Validation is `strs.EnforceUTF8` =
  `fd.Syntax() == Proto3` (`internal/strs/strings.go:19-26`), check at `codec_gen.go:5041-5049`.
- `utf8Valid` (`Proof/unicode/utf8/Valid.lean:31-45`, the same predicate `UnmarshalUser.spec` uses)
  transcribed to Go equals `utf8.Valid` on all 21.8 M strings of length ≤ 3 and 5 M random strings of
  length 4-9 over the boundary bytes (`TestUtf8ValidMatchesGo`).
- `irrUtf8Ok`'s first conjunct (coordinator's 1): `DowngradeVersionTest{Ver:"\xff"}` alone fails with
  `errInvalidUTF8{}` (so `¬ irrUtf8Ok` is true, by the first conjunct). With `Ver:"3.6.0"` Marshal
  succeeds (11 bytes) although `¬ irrUtf8Ok` also holds: harmless, the arm constrains only failures, the
  success arm is taken. The omitted `ver` makes the claim weaker (unconstrained), never false.
- Other failure sources of `proto.Marshal` (`proto/encode.go:173-209`): `checkInitialized` (no required
  fields in proto3), message-set (none), and `errors.MismatchedSizeCalculation` (`codec_field.go:170`,
  wrapped at `encode.go:200-202`), which needs the message to change between `Size` and the encoding:
  see check 4.

## Check 2: the two errors — SOUND

Built by the real paths on an invalid `Header.Username` (and `AuthUserAdd.Name`, `client_urls`):

| | fast path (etcd's, `v3_server.go:1127`) | reflective path (`dynamicpb`) |
|---|---|---|
| `%T` | `impl.errInvalidUTF8` (struct, 0 fields, `IsZero`) | `*errors.prefixError` (`google.golang.org/protobuf/internal/errors`) |
| `Error()` | `"string field contains invalid UTF-8"` | `"proto: field etcdserverpb.RequestHeader.username contains invalid UTF-8"` in two builds, `"proto: field …"` (byte `0x20`) in another |
| unwrap chain | `→ *errors.errorString("protobuf error")` → nil | same sentinel pointer |
| `errors.Is` ctx errs | false, false | false, false |

- `marshalErrIs`: first disjunct for the fast path; second for the reflective (pointer, elem type
  `prefixError` ≠ `errors.errorString`). `marshalErrMsg`: the literal, or a `"proto:"` prefix; the prefix is
  chosen per binary by `detrand` (`internal/errors/errors.go:26-34`), and both variants were observed
  across rebuilds; both start with `"proto:"`.
- Against `toGRPCErrorMap`'s 53 keys (`v3rpc/util.go:35-96`, copied verbatim: 52 `*errors.errorString`, 1
  `context.deadlineExceededError`): no `==`, no `errors.Is` either way, no map hit; `status.FromError` not
  ok; `togRPCError` (copied, `util.go:98-108`) gives `codes.Unknown` with `desc = err.Error()`.

## Check 3: `notCtxTree` unfolded — SOUND

`notCtxTree err` (`apply/Base.lean:274`) = at `Canceled`'s and `DeadlineExceeded`'s values,
`errors.noMatchTree P ctxFreeNode err target` (`Proof/errors/CtxErr.lean:214`): ∃ `S M`, `errorIsTree S M
target` (`perennial/Proof/errors/Base.lean:543`: every node's `Is(error) bool`, if any, returns `b`
with `b → M`; its `Unwrap() error` returns a member of `S`; `Unwrap() []error` members of `S`; else
nothing), `S err`, the typing `P S` (`TreeTyped S c`: nodes of `*errorString` type are pointers;
`deTyped S`: nodes of type `deadlineExceededError` are its zero value), every node ≠ target and `¬ M`,
and every node `ctxFreeNode`: `plainErrNode` (no `As`, `GRPCStatus`, `Format` in the method set) ∗
`errMsgOk` (a fixed string from every `Error()` call). So beyond "no context error in the tree" it pins:
the tree is closed under `Unwrap`, no node has those three methods, no node's `Is` answers true, and
`Error()` is stable. Real errors (`TestNodeMethodSets`): `errInvalidUTF8` {Error, InvalidUTF8, Unwrap}
(value and pointer method sets the same), `*prefixError` {Error, Unwrap}, sentinel `*errorString`
{Error}; no `Is` anywhere, so `M := False` works; `S = {err, sentinel}` is closed (both `Unwrap`s return
the package variable `errors.Error`, `errors.go:16,40-42`, `codec_field.go:21`); sentinel ≠ `Canceled`;
no `deadlineExceededError` node; `Error()` stable (three calls equal; `prefix` fixed at init, `e.s` never
written). All met.

## Check 4: attack — REFUTED

`compactionIs` (`InvRequest.lean:222`) owns `CompactionRequest.Revision` only. `Physical`
(`rpc.pb.go:1601`) is outside `internalRaftRequestIs`'s footprint, so a program may keep its points-to
and write it from another goroutine while `Marshal` runs. Go's `Marshal` computes `Size` (caching the
nested size), then encodes, then compares (`codec_field.go:162-171`); a flip of `Physical` in between
fails with `fmt.Errorf("marshaling %s: %v")` (`encode.go:200-202`), an `*errors.errorString`.

Program (`attackMain`, `extra_test.go`):

    c := &pb.CompactionRequest{Revision: 5}
    r := &pb.InternalRaftRequest{ID: 1, Compaction: c}
    go func() { for { c.Physical = !c.Physical } }()    // (with a stop channel)
    for i := 0; i < N; i++ {
        if _, err := proto.Marshal(r); err != nil { panic(...) }
    }

Go: unrecovered panic in 20/20 child runs (`TestAttackPanics`):
`panic: Marshal failed on a request with no string field: *errors.errorString marshaling
etcdserverpb.InternalRaftRequest: size mismatch (see https://github.com/golang/protobuf/issues/1609):
calculated=2, measured=4`; in-process, 93109/200000 calls failed. (A bool is one machine word: each read
sees some written value, so this is defined Go behaviour, not a torn read; it is a data race, but one
that makes the program panic.)

Proof sketch (not run): fork the writer with `Physical ↦`; give `Marshal` the `↦□` of IRR's fields, the
`Compaction` pointer and `Revision` (`rq` = no header, `compaction = some 5`, everything else none/false);
`irrDepthOk rq` holds; `irrUtf8Ok rq` holds by `decide` (`irrStrings rq = []`, `downgradeVersionTest =
false`), so the error arm's `¬ irrUtf8Ok rq` gives `False` and the `panic` is unreachable. In the model
the axiom reads nothing, so there is no race to make the writer stuck.

The old arm survives this program (the error is a leaf, `applyErrIs` holds of it), so the attack falls on
the strengthening only. The same gap is wider than `Physical`: `presentIs` (`InvRequest.lean:208`) owns
nothing of `AuthEnable`/`AuthDisable`/`AuthStatus`/`AuthUserList`/`AuthRoleList`'s structs, and no
predicate owns the messages' `unknownFields`, so any spec that writes them (e.g. `proto.UnmarshalPbReuse`
on a type with a `PbOwnedOk` instance, such as `AuthEnableRequest`, `PerTypeAuth.lean:328`) gives the
same attack. Other KV-request predicates were not audited field by field for missing exported fields.

Real etcd is not affected: `processInternalRaftRequestOnce` builds the request and marshals it with no
concurrent writer.

**Proposed restatement** (not applied): either (a) make the premise's footprint everything `Marshal`
reads, read-only: `Physical ↦□` in `compactionIs`, the presence-only structs and every message's
`unknownFields` `↦□` (and audit each request predicate against its struct's exported fields); or (b)
keep the strengthened arm only together with a size-mismatch disjunct (an `*errors.errorString` leaf
whose message starts `"marshaling "`), which is what the old arm allowed. (a) is the honest fix; (b)
gives up "fails only on invalid UTF-8".

## Not tried

A Lean proof of the counterexample (no `lake`); the reflective path in real etcd (unreachable: generated
messages have fast-path methods, `encode.go:178`); prefix-variant control (decided by the binary's hash).

## Follow-up: the arm on lean

Question (coordinator-E): is the arm as on `lean` (`f59425298e`: success `d ↦* bs ∗ ownSliceCap … ∗
⌜irrDecode bs = some rq ∧ (rq.header ≠ none → bs ≠ []) ∧ irrPutsLe bs.length rq⌝`, error
`⌜err ≠ nil⌝ ∗ applyErrIs err`) already false, given the partial footprint? Evidence:
`marshalirr-errarm-gotest/followup_test.go.txt`, output `marshalirr-errarm-gotest/followup-output.txt`.

**Verdict: YES, but only through a two-word data race** (a torn string header), which Go's memory model
leaves undefined ("may lead to memory corruption"). With single-word races the arm on lean holds.

- **Footprint audit** (`TestFootprintAudit`): all 38 reachable messages, exported Go fields against the
  predicates (`apply/InvRequest.lean:198-422`, `txn/Requests.lean:199-271,362-421`, `auth/Requests.lean:98-150`,
  `auth/Buckets.lean:145-198`, `client/v3/InvCmp.lean:171-190`). Two exported fields have no owner:
  `CompactionRequest.Physical` (bool) and `DowngradeVersionTestRequest.Ver` (string; `presentIs` owns
  nothing of the struct). The five other presence-only structs have no exported fields. No predicate
  owns any message's `unknownFields` or `state`, but plain Go code cannot write them.
- **(1) Success arm under single-word races:** none falsified it. `irrDecode` (`IrrModel.lean:357`) is
  `irrDecodeC` then `irrRepr`, read through `irrOfC` (`:297-336`), which drops `Physical` (`compaction :=
  …map revision`) and `Ver` (`downgradeVersionTest := isSome`). Every nested message is framed by its
  cached size and checked against the measured size (`codec_field.go:162-171`). So a successful encode
  is well-formed, and differs from rq only in the dropped fields. Measured (`TestRaceSuccessArm`, 1M
  marshals each, with a header and a put): Physical race 502952 successes, all decoding to rq, 497048
  failures; `Ver` race (`"3.6.0"`/`"x"`) 507023 successes, all decoding to rq, 492977 failures; 0
  successes with wrong bytes. `irrPutsLe` and the header clause are untouched (`Key`, `Value`, `Header`
  are `↦□`).
- **(2) The race error satisfies `applyErrIs`.** It is `fmt.Errorf("marshaling %s: %v")`
  (`encode.go:202`), which is `errors.New(s)` at go1.27.3 (`fmt/errors.go:44-46`): an `*errors.errorString`
  leaf with a fixed `Error()`. That is `applyErrIs`'s leaf case (`applyErrIs_leaf`).
- **(3) Torn string, a crash inside Marshal** (`TestTornVer`, 5/5 child runs): `Ver` alternates
  between `""` and a 64 MiB string while the main goroutine marshals. Every run died with
  `unexpected fault address 0x3ffff80` / `fatal error: fault` (exit 2), because Marshal read an
  inconsistent pointer/length pair. Minimal attack program (rq: `downgradeVersionTest = true`, all else
  none; the writer owns `Ver`, which the model's Marshal does not read):

      dv := &pb.DowngradeVersionTestRequest{}
      r := &pb.InternalRaftRequest{DowngradeVersionTest: dv}
      go func() { t := false; for { t = !t; if t { dv.Ver = long } else { dv.Ver = "" } } }()
      for { proto.Marshal(r) }   // the axiom: returns, no panic; Go: fatal fault

  Whether this counts depends on how torn multi-word races are judged: in Go it is undefined behaviour
  of the program itself, while in the model it is no race, because the axiom has no footprint over `Ver`.
  The fix also closes the refutation above: own `Physical` and `DowngradeVersionTestRequest.Ver` `↦□`
  (`compactionIs`, and `presentIs` → a predicate for `DowngradeVersionTest`).
