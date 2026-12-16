# #94 pinE, helper marshal: `proto.MarshalIRR` proved from a narrowed boundary (2026-12-16, zeldovich-proving-2)

Branch `p2-pinE-marshal/2026-12-16`, on p2-pinE `d8d9cf303de` (which reverts prod's pin 4831fa742a6).

## The false intermediate state (never landed)

prod's pin (4831fa742a6, p2-pinE only) made the error arm say `err = impl.errInvalidUTF8{}`. That is what
protobuf-go v1.36.12 returns, but the Lean `proto.Marshal` is the protobuf model's translated body
(`models/protobuf-go`, project etcd's `module_models`, #37 S3b; trusted step D1 equates it with protobuf-go up
to the error's class only, `models/protobuf-go/proto/model.go`, "Not claimed: the error values"). Under the
axiom's own `proto.Assumptions` and `etcdserverpb.Assumptions` the error is a `*models_lab.pbcodec.Error`,
so the pinned axiom was refutable (`/shared/tmp/ps2/pinE/marshal/FALSE.md`). The pinE lead reverted it (d8d9cf303de).

## The change

- `Proof/google_golang_org/protobuf/proto/MarshalIRRCore.lean` (new, defs tier): `proto.MarshalIRR.coreSpec`, the
  spec whose error arm is only `⌜¬ irrUtf8Ok rq⌝ ∗ ∃ l, ⌜err = mkOk (ptr pbcodec.Error.ty) #l⌝ ∗
  l ↦□ pbcodec.Error.mk "string field contains invalid UTF-8" ∗` (neither `context.Canceled`'s nor
  `context.DeadlineExceeded`'s value is `err`), and the axiom `proto.MarshalIRR.coreOk` (same classes as the old
  axiom). It replaces the axiom `proto.MarshalIRR.wp_proof`: **the axiom count is unchanged**. Also the lemmas
  `proto.pbcodecError_methods`/`_leaf` (from goose's `ptr_method_set`) and `proto.notCtxTree_ptrLeaf`.
- `Proof/google_golang_org/protobuf/proto/MarshalIRR.lean`: `proto.MarshalIRR.wp_proof` is a theorem, taking
  `models_lab.pbcodec.Error.Error.spec` (proved, `Net/Proof/models_lab/pbcodec/Error__Error.lean`) and
  `[errors.Assumptions]`. `proto.MarshalIRR.spec` is unchanged (docstring only).
- `etc/link-lean-first-server.txt` + regenerated server `Link.lean`: `proto_MarshalIRR: pbcodec_Error__Error`.
- No translation change, no trusted code, no Code/**/*.toml edit.

## Go/Lean evidence: every error of the model's `Marshal` of an `*InternalRaftRequest`

- `models/protobuf-go/proto/encode.go:105-118`: `Marshal` → `modelOf(m)` → `MarshalOptions{}.modelMarshal(nil, x)`,
  error returned as is.
- `model.go` `modelMarshal`: `PbModelAppend(b, true)`'s error as is; `errRequiredNotSet` only if `!PbModelIsInit()`,
  and every `PbModelIsInit` of etcd's API packages is `return true` (proto3; pbmodel_gen.go
  `InternalRaftRequest.PbModelIsInit`).
- The `PbModelAppend` coders (translated: `Code/go_etcd_io/etcd/api/v3/etcdserverpb/chunk0.lean:48434`,
  `ptr_PbModelAppend_unfold` at `chunk1.lean:216`; sub-messages in `authpb.lean`, `membershippb.lean`,
  `mvccpb.lean`): the only error returns are a sub-message's error passed up, `&pbcodec.Error{Msg: "string field
  contains invalid UTF-8"}` (etcdserverpb 42 sites, authpb 1 (`authpb.lean:2314`), membershippb 5
  (`membershippb.lean:233,267`, ...), mvccpb 0) and `&pbcodec.Error{Msg: "size mismatch"}` (107/2/3/2 sites),
  counted in both the Lean translation and the generated Go. So every error is a fresh `*pbcodec.Error`.
- Size mismatch: excluded, as before (spec header F2: the sizes are computed then appended from the caches, so a
  mismatch needs a content write, excluded by the read-only ownership). Invalid UTF-8: exactly when
  `¬ irrUtf8Ok rq`, as before.
- Context variables: go1.27.3 `src/context/context.go:168` (`Canceled = errors.New(...)`), `:172`
  (`DeadlineExceeded = deadlineExceededError{}`), set by `context`'s init and kept (`↦□`); the old statement
  claimed the same inside `notCtxTree`.

## Rows (pinone)

`TRACE=1 pinone.sh Proof.google_golang_org.protobuf.proto.MarshalIRRCore Perennial.EtcdGrove.proto.MarshalIRR.coreOk`:
no `dyn`/unpinned `dyn-typed` finding. The rows `dyn proto.MarshalIRR.wp_proof .Error .Is .Unwrap` go with the axiom
(the name is now a theorem). The baselines (`etc/pin-baseline.txt`, `etc/tcb-baseline.txt`, the collections:
`proto.MarshalIRR.wp_proof` → `proto.MarshalIRR.coreOk`) are left to the lead.
