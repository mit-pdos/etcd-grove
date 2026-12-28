/-
Package initialization for etcd's gRPC KV service (`server/v3/etcdserver/api/v3rpc`: the
handlers of `key.go`, the request checks, the response header, `togRPCError`). Lean-first (no
Rocq counterpart); plan: `notes/decisions.md`, "The request path".

Every package it imports already has its instance: the server's (`etcdserver/BaseApply.lean`:
`etcdserver`, with the request path's facts `srvInit`), the apply package's and the txn
package's, the cache's (`etcdserverpb`, `rpctypes`, grpc's `codes` and `status`), the interval
tree's (`pkg/v3/adt/Base.lean`) and Perennial's (`context`, `errors`).

As elsewhere, the package fact is an assumption about package initialization, not proved from
`initialize'` (which runs the axiomatized initializers of the package's variables, the error
map among them). `v3rpcInit` states what the translated code reads of package variables: its
own error map `toGRPCErrorMap` (a `map[error]error` literal over sixty error variables of seven
packages, names only: a fixed map whose values are non-nil errors), and the `rpctypes` errors
the checks return, each a fixed non-nil error (stated here rather than in `rpctypes`' facts,
which the cache's proofs destructure by position).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.VecOk
public import Code.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.pkg.v3.adt.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.BaseGrpc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.BaseStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.BaseWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ErrMapKey
public import Proof.math.rand.Base
public import Perennial.Proof.crypto.sha256.Base
public import Proof.unicode.utf8.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- `unicode/utf8`: `Proof/unicode/utf8/Base.lean`.

-- (`math/rand`'s instance: `Proof/math/rand/Base.lean`, since 2026-10-27)

namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc

/-- The package variable `g` holds a fixed non-nil error (persistent), one grpc's `status.FromError`
accepts (`statusErrOk`; k8s etcd3 7c, HS-6: the `rpctypes.ErrGRPC*` errors, `*status.Error`s). -/
def errVarSet (g : GoString) : IProp GF :=
  iprop(∃ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e ∗
    go_etcd_io.etcd.cache.v3.statusErrOk (GoInterface.ok e))

instance errVarSet_persistent (g : GoString) : Persistent (errVarSet (GF := GF) g) := by
  unfold errVarSet; infer_instance

/-- **The gRPC error map's keys** (k8s etcd3 7c-2 part 2, S2): the 53 error variables the literal
`toGRPCErrorMap` (`util.go:35-93`) maps, in its order: membership's, `etcdserver/errors`', mvcc's,
`version`'s, lease's, auth's and `context`'s. -/
def grpcErrKeyGlobals [GooseExts] [GoGlobalContext] : List GoString :=
  [go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrIDRemoved,
   go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrIDNotFound,
   go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrIDExists,
   go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrPeerURLexists,
   go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrMemberNotLearner,
   go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrTooManyLearners,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNotEnoughStartedMembers,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLearnerNotReady,
   go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted,
   go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrRequestTooLarge,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoLeader,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNotLeader,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCanceled,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToLeaderFail,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToConnectionLost,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutWaitAppliedIndex,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrUnhealthy,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrBadLeaderTransferee,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrClusterVersionUnavailable,
   go_etcd_io.etcd.server.v3.etcdserver.errors.ErrWrongDowngradeVersionFormat,
   go_etcd_io.etcd.server.v3.etcdserver.version.ErrInvalidDowngradeTargetVersion,
   go_etcd_io.etcd.server.v3.etcdserver.version.ErrDowngradeInProcess,
   go_etcd_io.etcd.server.v3.etcdserver.version.ErrNoInflightDowngrade,
   go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound,
   go_etcd_io.etcd.server.v3.lease.ErrLeaseExists,
   go_etcd_io.etcd.server.v3.lease.ErrLeaseTTLTooLarge,
   go_etcd_io.etcd.server.v3.auth.ErrRootUserNotExist,
   go_etcd_io.etcd.server.v3.auth.ErrRootRoleNotExist,
   go_etcd_io.etcd.server.v3.auth.ErrUserAlreadyExist,
   go_etcd_io.etcd.server.v3.auth.ErrUserEmpty,
   go_etcd_io.etcd.server.v3.auth.ErrUserNotFound,
   go_etcd_io.etcd.server.v3.auth.ErrRoleAlreadyExist,
   go_etcd_io.etcd.server.v3.auth.ErrRoleNotFound,
   go_etcd_io.etcd.server.v3.auth.ErrRoleEmpty,
   go_etcd_io.etcd.server.v3.auth.ErrAuthFailed,
   go_etcd_io.etcd.server.v3.auth.ErrPermissionNotGiven,
   go_etcd_io.etcd.server.v3.auth.ErrPermissionDenied,
   go_etcd_io.etcd.server.v3.auth.ErrRoleNotGranted,
   go_etcd_io.etcd.server.v3.auth.ErrPermissionNotGranted,
   go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled,
   go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthToken,
   go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthMgmt,
   go_etcd_io.etcd.server.v3.auth.ErrAuthOldRevision,
   _root_.Perennial.context.Canceled,
   _root_.Perennial.context.DeadlineExceeded]

/-- **What the gRPC error map maps** (k8s etcd3 7c): every value is a non-nil error; mvcc's
`ErrFutureRev` (the key `kf`) and `ErrCompacted` (`kc`) map to errors with the two read errors'
descriptions (`rpctypes.ErrGRPCFutureRev`, `ErrGRPCCompacted`), and no other key maps to an error
with one of them (`util.go`: each other value is another `rpctypes` error, with its own
description); no key has one of the two descriptions itself (the keys are the server's own
errors, `mvcc: …`, `etcdserver: …`, `lease: …`, `auth: …`: `togRPCError` may return a key unchanged
when its context-error checks say yes, `grpcErrOut`); and `kf`, `kc` have their own descriptions
(`kvstore.go:38-39`, `errors.New`; k8s etcd3 7c-2 part 2, G2-a: what tells them from the store's
other errors); and (kvscw, #84, 2026-12-05) no key or value has the duplicate-key or too-many-ops
description (`dupKeyDesc`, `tooManyOpsDesc`: `kvServer.Txn`'s checks return those), and one with the
key-not-found description (`keyNotFoundDesc`) is at the key `etcdserver/errors.ErrKeyNotFound`
(`util.go:61`; that key's own message is that description too). -/
def grpcErrMapKeys (M : GMap GoInterface GoInterface) (kf kc : GoInterface) : Prop :=
  (∀ k v, M !! k = some v → v ≠ GoInterface.nil) ∧ (M !! kf).isSome ∧ (M !! kc).isSome

/-- **The three auth errors whose gRPC errors are refusals** (#84 (ii) step 2a, 2026-12-05):
`togRPCError`'s map sends `auth.ErrUserEmpty`, `ErrInvalidAuthToken` and `ErrAuthOldRevision` to
`rpctypes.ErrGRPCUserEmpty`, `ErrGRPCInvalidAuthToken` and `ErrGRPCAuthOldRevision` (`util.go:78,89,91`),
whose descriptions are three of `refusalDescs`; no other entry's value has a refusal's description. -/
def authRefusalKeys : List GoString :=
  [go_etcd_io.etcd.server.v3.auth.ErrUserEmpty, go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthToken,
    go_etcd_io.etcd.server.v3.auth.ErrAuthOldRevision]

def grpcErrMapOk (M : GMap GoInterface GoInterface) (kf kc : GoInterface) : IProp GF :=
  iprop(⌜grpcErrMapKeys M kf kc⌝ ∗
    □ (∀ (k v : GoInterface), ⌜M !! k = some v⌝ →
      (∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        ⌜(mv = go_etcd_io.etcd.cache.v3.futureRevDesc → k = kf) ∧ (mv = go_etcd_io.etcd.cache.v3.compactedDesc → k = kc)⌝ ∗
        ⌜mv ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mv ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k)) ∗
      (∃ mk : GoString, go_etcd_io.etcd.cache.v3.descIs k mk ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.compactedDesc⌝ ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mk = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k))) ∗
    -- (#84 (ii) step 2a, 2026-12-05) a value with a refusal's description is at an auth key
    □ (∀ (k v : GoInterface), ⌜M !! k = some v⌝ →
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        (⌜mv ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝ ∨
          ∃ X : GoString, ⌜X ∈ authRefusalKeys⌝ ∗ globalAddr X ↦□ k)))

instance grpcErrMapOk_persistent (M : GMap GoInterface GoInterface) (kf kc : GoInterface) :
    Persistent (grpcErrMapOk (GF := GF) M kf kc) := by
  unfold grpcErrMapOk; infer_instance

/-- **The gRPC error map's auth entry** (persistent; #84 part 2 (W1), coordinator-E #84 7448598929): a value
of the map has `rpctypes.ErrGRPCAuthNotEnabled`'s description (`authNotEnabledDesc`) only at the key `ka`,
auth's `ErrAuthNotEnabled` (`util.go:88`, the one entry with that value), and no key has it (every key is a
server-side error: `auth: …`, `etcdserver: …`, `mvcc: …`, `membership: …`, `lease …`, `context …`).
`grpcErrMapOk`'s per-entry clauses (the read errors' and, #84 part 2 F1, the KV refusals') with the auth one added, under the same description (a `descIs` fact of an
error is not unique, so the three clauses must be of one `mv`/`mk`); a predicate of its own beside
`grpcErrMapOk`, whose users it leaves as they were. -/
def grpcErrMapAuthOk (M : GMap GoInterface GoInterface) (kf kc ka : GoInterface) : IProp GF :=
  iprop(□ (∀ (k v : GoInterface), ⌜M !! k = some v⌝ →
      (∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        ⌜(mv = go_etcd_io.etcd.cache.v3.futureRevDesc → k = kf) ∧ (mv = go_etcd_io.etcd.cache.v3.compactedDesc → k = kc) ∧
          (mv = go_etcd_io.etcd.cache.v3.authNotEnabledDesc → k = ka)⌝ ∗
        ⌜mv ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mv ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k) ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.permissionDeniedDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.auth.ErrPermissionDenied ↦□ k) ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.userEmptyDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.auth.ErrUserEmpty ↦□ k) ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.noSpaceDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace ↦□ k)) ∗
      (∃ mk : GoString, go_etcd_io.etcd.cache.v3.descIs k mk ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.compactedDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mk = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k))))

instance grpcErrMapAuthOk_persistent (M : GMap GoInterface GoInterface) (kf kc ka : GoInterface) :
    Persistent (grpcErrMapAuthOk (GF := GF) M kf kc ka) := by
  unfold grpcErrMapAuthOk; infer_instance

/-- **The gRPC error map** (`toGRPCErrorMap`, `util.go`): a fixed map from the server's errors to
gRPC errors (each an `rpctypes.ErrGRPC*`/`ErrTooManyRequests`/`ErrMemberNotEnoughStarted`, all
`status` errors), as `grpcErrMapOk` says: non-nil values, and mvcc's two read errors (the cells of
`mvcc.ErrFutureRev` and `mvcc.ErrCompacted`) the only keys mapped to the read errors'
descriptions (k8s etcd3 7c), and every value one grpc's `status.FromError` accepts with a nonzero code (`statusErrOk`, `statusCodeIs`;
k8s etcd3 7c, HS-6: `ErrTooManyRequests` and `ErrMemberNotEnoughStarted` are `EtcdError`s, leaves
with only `Code` and `Error`; `notes/axiom-review/hs6.md`). Which other keys it has is left open:
`togRPCError` returns the mapped error for a key, or `status.Error(codes.Unknown, err.Error())`; the
value of each variable of `grpcErrKeyGlobals` is a key (S2, k8s etcd3 7c-2 part 2). The map is owned at
`v3rpc.errKeys` (grpcerrmap, 2026-11-26): its keys are `errKeyOk` errors, `context.DeadlineExceeded`'s
`deadlineExceededError{}` among them; until then at Perennial's interface keys (`nil` and pointers),
which made the fact unsatisfiable (`notes/axiom-review/togrpcerrormap-keys.md`). -/
def grpcErrMap : IProp GF :=
  iprop(∃ (mp : Loc) (M : GMap GoInterface GoInterface) (kf kc ka : GoInterface),
    globalAddr toGRPCErrorMap ↦□ mp ∗ (letI := EtcdGrove.v3rpc.errKeys; (mp ↦$□ M : IProp GF)) ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ kf ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ kc ∗
    □ (∀ (k v : GoInterface), ⌜M !! k = some v⌝ → go_etcd_io.etcd.cache.v3.statusErrOk v) ∗
    □ (∀ (g : GoString) (k : GoInterface), ⌜g ∈ grpcErrKeyGlobals⌝ → globalAddr g ↦□ k -∗ ⌜(M !! k).isSome⌝) ∗ grpcErrMapOk M kf kc ∗
    globalAddr go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled ↦□ ka ∗ grpcErrMapAuthOk M kf kc ka ∗
    (□ ∀ (k v : GoInterface), ⌜M !! k = some v⌝ -∗
      ∃ c : w32, ⌜c ≠ W32 0⌝ ∗ go_etcd_io.etcd.cache.v3.statusCodeIs v c))

/-- The values of the gRPC error map are non-nil (`grpcErrMapOk`'s first part). -/
theorem grpcErrMapOk_ne {M : GMap GoInterface GoInterface} {kf kc : GoInterface} :
    grpcErrMapOk (GF := GF) M kf kc ⊢ ⌜∀ k v, M !! k = some v → v ≠ GoInterface.nil⌝ := by
  unfold grpcErrMapOk
  iintro ⟨%h, -⟩
  ipureintro; exact h.1

/-- A key of the gRPC error map has a description that is neither read error's. -/
theorem grpcErrMapOk_key {M : GMap GoInterface GoInterface} {kf kc k v : GoInterface} :
    grpcErrMapOk (GF := GF) M kf kc ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mk : GoString, go_etcd_io.etcd.cache.v3.descIs k mk ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.compactedDesc⌝ := by
  unfold grpcErrMapOk
  iintro ⟨-, #H, -⟩ %hk
  ihave ⟨-, %mk, #D, %h, -⟩ := H $$ %k %v %hk
  iexists mk; iframe D; ipureintro; exact h

/-- A value of the gRPC error map has a description that is a read error's only at the matching key. -/
theorem grpcErrMapOk_val {M : GMap GoInterface GoInterface} {kf kc k v : GoInterface} :
    grpcErrMapOk (GF := GF) M kf kc ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        ⌜(mv = go_etcd_io.etcd.cache.v3.futureRevDesc → k = kf) ∧
          (mv = go_etcd_io.etcd.cache.v3.compactedDesc → k = kc)⌝ := by
  unfold grpcErrMapOk
  iintro ⟨-, #H, -⟩ %hk
  ihave ⟨⟨%mv, #D, %h, -⟩, -⟩ := H $$ %k %v %hk
  iexists mv; iframe D; ipureintro; exact h

/-- **The KV refusals in the gRPC error map** (kvscw, #84): a value's description is neither
`dupKeyDesc` nor `tooManyOpsDesc`, and `keyNotFoundDesc` only at the key `errors.ErrKeyNotFound`. -/
theorem grpcErrMapOk_valKV {M : GMap GoInterface GoInterface} {kf kc k v : GoInterface} :
    grpcErrMapOk (GF := GF) M kf kc ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        ⌜(mv = go_etcd_io.etcd.cache.v3.futureRevDesc → k = kf) ∧
          (mv = go_etcd_io.etcd.cache.v3.compactedDesc → k = kc)⌝ ∗
        ⌜mv ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mv ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k) := by
  unfold grpcErrMapOk
  iintro ⟨-, #H, -⟩ %hk
  ihave ⟨H1, -⟩ := H $$ %k %v %hk
  iexact H1

/-- A value of the gRPC error map has a description that is no refusal's, unless its key is one of
the three auth errors (#84 (ii) step 2a). -/
theorem grpcErrMapOk_refusal {M : GMap GoInterface GoInterface} {kf kc k v : GoInterface} :
    grpcErrMapOk (GF := GF) M kf kc ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        (⌜mv ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝ ∨
          ∃ X : GoString, ⌜X ∈ authRefusalKeys⌝ ∗ globalAddr X ↦□ k) := by
  unfold grpcErrMapOk
  iintro ⟨-, -, #H⟩ %hk
  iapply H $$ %k %v %hk

/-- A key of the gRPC error map has a description none of the read errors' nor `authNotEnabledDesc`. -/
theorem grpcErrMapAuthOk_key {M : GMap GoInterface GoInterface} {kf kc ka k v : GoInterface} :
    grpcErrMapAuthOk (GF := GF) M kf kc ka ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mk : GoString, go_etcd_io.etcd.cache.v3.descIs k mk ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.compactedDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ := by
  unfold grpcErrMapAuthOk
  iintro #H %hk
  ihave ⟨-, %mk, #D, %h, -⟩ := H $$ %k %v %hk
  iexists mk; iframe D; ipureintro; exact h

/-- A value of the gRPC error map has a read error's description only at its key, and
`authNotEnabledDesc` only at `ErrAuthNotEnabled`'s key `ka`. -/
theorem grpcErrMapAuthOk_val {M : GMap GoInterface GoInterface} {kf kc ka k v : GoInterface} :
    grpcErrMapAuthOk (GF := GF) M kf kc ka ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        ⌜(mv = go_etcd_io.etcd.cache.v3.futureRevDesc → k = kf) ∧ (mv = go_etcd_io.etcd.cache.v3.compactedDesc → k = kc) ∧
          (mv = go_etcd_io.etcd.cache.v3.authNotEnabledDesc → k = ka)⌝ := by
  unfold grpcErrMapAuthOk
  iintro #H %hk
  ihave ⟨⟨%mv, #D, %h, -⟩, -⟩ := H $$ %k %v %hk
  iexists mv; iframe D; ipureintro; exact h

/-- **The KV refusals among the gRPC error map's keys** (kvscw, #84): a key's description is
neither `dupKeyDesc` nor `tooManyOpsDesc`, and `keyNotFoundDesc` only for `errors.ErrKeyNotFound`. -/
theorem grpcErrMapOk_keyKV {M : GMap GoInterface GoInterface} {kf kc k v : GoInterface} :
    grpcErrMapOk (GF := GF) M kf kc ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mk : GoString, go_etcd_io.etcd.cache.v3.descIs k mk ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.compactedDesc⌝ ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mk = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k) := by
  unfold grpcErrMapOk
  iintro ⟨-, #H, -⟩ %hk
  ihave ⟨-, H2⟩ := H $$ %k %v %hk
  iexact H2

/-- **A value of the gRPC error map, all its description facts at once** (#84 part 2 F1): a read
error's description only at its key, `authNotEnabledDesc` only at `ka`, no duplicate-key or
too-many-ops one, and key-not-found's only at `errors.ErrKeyNotFound`. -/
theorem grpcErrMapAuthOk_valKV {M : GMap GoInterface GoInterface} {kf kc ka k v : GoInterface} :
    grpcErrMapAuthOk (GF := GF) M kf kc ka ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        ⌜(mv = go_etcd_io.etcd.cache.v3.futureRevDesc → k = kf) ∧ (mv = go_etcd_io.etcd.cache.v3.compactedDesc → k = kc) ∧
          (mv = go_etcd_io.etcd.cache.v3.authNotEnabledDesc → k = ka)⌝ ∗
        ⌜mv ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mv ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k) := by
  unfold grpcErrMapAuthOk
  iintro #H %hk
  ihave ⟨H1, -⟩ := H $$ %k %v %hk
  icases H1 with ⟨%mv, #D, %a, %b, #c, -⟩
  iexists mv
  iframe D c
  ipureintro
  exact ⟨a, b⟩

/-- **A value of the gRPC error map that is a denial's or an empty user's text** is `ErrPermissionDenied`'s or
`ErrUserEmpty`'s (`util.go:78,85`; error reasons, 2026-12-22), beside `authNotEnabledDesc` only at `ka`: of one
description. -/
theorem grpcErrMapAuthOk_valAuthn {M : GMap GoInterface GoInterface} {kf kc ka k v : GoInterface} :
    grpcErrMapAuthOk (GF := GF) M kf kc ka ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        ⌜mv = go_etcd_io.etcd.cache.v3.authNotEnabledDesc → k = ka⌝ ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.permissionDeniedDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.auth.ErrPermissionDenied ↦□ k) ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.userEmptyDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.auth.ErrUserEmpty ↦□ k) := by
  unfold grpcErrMapAuthOk
  iintro #H %hk
  ihave ⟨⟨%mv, #D, %a, -, -, #P, #U, -⟩, -⟩ := H $$ %k %v %hk
  iexists mv
  iframe D P U
  ipureintro
  exact a.2.2

/-- **A value of the gRPC error map that is the no-space text** is `errors.ErrNoSpace`'s (`util.go`; #89). -/
theorem grpcErrMapAuthOk_valNoSpace {M : GMap GoInterface GoInterface} {kf kc ka k v : GoInterface} :
    grpcErrMapAuthOk (GF := GF) M kf kc ka ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mv : GoString, go_etcd_io.etcd.cache.v3.descIs v mv ∗
        (⌜mv = go_etcd_io.etcd.cache.v3.noSpaceDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace ↦□ k) := by
  unfold grpcErrMapAuthOk
  iintro #H %hk
  ihave ⟨⟨%mv, #D, -, -, -, -, -, #N⟩, -⟩ := H $$ %k %v %hk
  iexists mv
  iframe D N

/-- **A key of the gRPC error map, all its description facts at once** (#84 part 2 F1): neither read
error's nor `authNotEnabledDesc`, no duplicate-key or too-many-ops one, and key-not-found's only for
`errors.ErrKeyNotFound`. -/
theorem grpcErrMapAuthOk_keyKV {M : GMap GoInterface GoInterface} {kf kc ka k v : GoInterface} :
    grpcErrMapAuthOk (GF := GF) M kf kc ka ⊢ ⌜M !! k = some v⌝ -∗
      ∃ mk : GoString, go_etcd_io.etcd.cache.v3.descIs k mk ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.compactedDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ ∗
        ⌜mk ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ mk ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜mk = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ → globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ k) := by
  unfold grpcErrMapAuthOk
  iintro #H %hk
  ihave ⟨-, H2⟩ := H $$ %k %v %hk
  iexact H2

/-- **The `rpctypes` errors the checks return** (`checkRangeRequest`, ..., `checkIntervals`,
`checkRequestOp`), each a fixed non-nil error. -/
abbrev checkErrVars : IProp GF :=
  iprop(errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCEmptyKey ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCInvalidSortOption ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCValueProvided ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCLeaseProvided ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCTooManyOps ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCDuplicateKey ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCKeyNotFound)

/-- **The protobuf enumerations' name maps** `checkRangeRequest` looks the sort order and target
up in (`etcdserverpb.RangeRequest_SortOrder_name`, `RangeRequest_SortTarget_name`: generated
`map[int32]string` literals, names only here): fixed maps whose keys are the enumerations'
values, `NONE`, `ASCEND`, `DESCEND` (`0` to `2`) and `KEY`, `VERSION`, `CREATE`, `MOD`, `VALUE`
(`0` to `4`). Stated here rather than in `etcdserverpb`'s facts (the cache's). -/
def sortNameMaps : IProp GF :=
  iprop((∃ (mp : Loc) (M : GMap w32 GoString),
      globalAddr go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest_SortOrder_name ↦□ mp ∗
      mp ↦$□ M ∗ ⌜∀ k : w32, (M !! k).isSome = true ↔ 0 ≤ sint.Z k ∧ sint.Z k ≤ 2⌝) ∗
    (∃ (mp : Loc) (M : GMap w32 GoString),
      globalAddr go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest_SortTarget_name ↦□ mp ∗
      mp ↦$□ M ∗ ⌜∀ k : w32, (M !! k).isSome = true ↔ 0 ≤ sint.Z k ∧ sint.Z k ≤ 4⌝))

/-- **`context.Canceled` is a pointer error** (`errors.New("context canceled")`, Perennial's
`context.wp_initialize'`, whose package fact keeps only that it is a typed error): what
`errors.Is(err, context.Canceled)` (`togRPCError`) needs of its target (`errors.wp_Is`).
Stated here, an assumption about `context`'s initialization as the rest. -/
def ctxCanceledPtr : IProp GF :=
  iprop(∃ e : GoInterfaceOk, globalAddr _root_.Perennial.context.Canceled ↦□ GoInterface.ok e ∗
    ⌜_root_.Perennial.errors.IsPointerError e⌝)

/-- **What the quota wrapper and the unary interceptors read** (unit P3b): the `rpctypes` errors
they return (`ErrGRPCNoSpace`, `ErrGRPCNotCapable`, `ErrGRPCNotSupportedForLearner`,
`ErrGRPCInvalidClientAPIVersion`, `ErrGRPCNoLeader`: fixed non-nil errors), the metadata keys
and value they compare with (`rpctypes.MetadataClientAPIVersionKey`, `MetadataRequireLeaderKey`,
`MetadataHasLeader`: fixed strings), and the counter vector `clientRequests` (`metrics.go`), as
the rest stated here. -/
def interceptorVars : IProp GF :=
  iprop(errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNoSpace ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNotCapable ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNotSupportedForLearner ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCInvalidClientAPIVersion ∗
    errVarSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNoLeader ∗
    (∃ k : GoString,
      globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.MetadataClientAPIVersionKey ↦□ k) ∗
    (∃ k : GoString,
      globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.MetadataRequireLeaderKey ↦□ k) ∗
    (∃ k : GoString, globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.MetadataHasLeader ↦□ k) ∗
    (∃ cv : Loc, globalAddr clientRequests ↦□ cv ∗
      ⌜EtcdGrove.prometheus.counterVecOk (GF := GF) cv [go!"type", go!"client_api_version"]⌝))

instance interceptorVars_persistent : Persistent (interceptorVars (GF := GF)) := by
  unfold interceptorVars; infer_instance

instance grpcErrMap_persistent : Persistent (grpcErrMap (GF := GF)) := by
  unfold grpcErrMap; infer_instance
instance sortNameMaps_persistent : Persistent (sortNameMaps (GF := GF)) := by
  unfold sortNameMaps; infer_instance
instance ctxCanceledPtr_persistent : Persistent (ctxCanceledPtr (GF := GF)) := by
  unfold ctxCanceledPtr; infer_instance

/-- **The context errors' descriptions are neither read error's** (k8s etcd3 7c-2 part 2, S1, HS-2;
restated by incomingof Part B, approved by the user 2026-11-17 via etcd-grove-03): the descriptions of
`context.Canceled`'s and `DeadlineExceeded`'s values are neither mvcc's future-revision nor its
compacted gRPC description. Per run: both variables are keys of `toGRPCErrorMap`, whose keys have
neither description (`toGRPCErrorMap_init`'s post, `grpcErrMapOk`). What `togRPCError`'s pass-through
branch needs, its error going out as it is. (Until then the two `errDesc` equations, from the premise
field `ContextReadErrs.descs`, whose `Canceled` half was unsound: `notes/axiom-review/ctx-descs.md`.) -/
def ctxErrDescs : IProp GF :=
  iprop((∃ e : GoInterface, globalAddr _root_.Perennial.context.Canceled ↦□ e ∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗ ⌜m ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ m ≠ go_etcd_io.etcd.cache.v3.compactedDesc ∧
        m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧ m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝) ∗
    (∃ d : GoInterface, globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ d ∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs d m ∗ ⌜m ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ m ≠ go_etcd_io.etcd.cache.v3.compactedDesc ∧
        m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧ m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝))

instance ctxErrDescs_persistent : Persistent (ctxErrDescs (GF := GF)) := by
  unfold ctxErrDescs; infer_instance

/-- **The package facts `watch.go` reads, but `io.EOF`** (persistent; D19j, 2026-10-18: until
then the premise `watchVars` of the watch path's results, now `v3rpc`'s): the `auth` and `mvcc`
errors it compares with or reports (pointer leaves, `errVarLeaf`, from their packages' facts),
the `rpctypes` errors whose `Error()` it calls (`msgErrVar`, from `rpctypes`' fact; `statusMsgErrVar`
for `ErrGRPCWatchCanceled`, which `Watch` returns, premise-fixes-7), its metrics
(`streamFailures`, the four histograms: their initializers' trust-boundary axioms `<X>_init`),
`traceutil.Tracer`, `context.Canceled`'s pointer error, and the progress interval's lock
(`progressReportIntervalMu`, allocated by the initializer, guarding `progressReportInterval`,
`10 * time.Minute`: `intervalP`), with its reader slots pooled (`intervalPool`, 2026-10-20). `io.EOF` is not among them: Perennial's `io` fact does not
keep it (`v3rpc.eofVar`, `InvWatch.lean`). -/
def _root_.Perennial.EtcdGrove.v3rpc.watchPkgVars : IProp GF :=
  iprop(EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthToken ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.auth.ErrAuthOldRevision ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.auth.ErrUserEmpty ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.auth.ErrPermissionDenied ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.storage.mvcc.ErrEmptyWatcherRange ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.storage.mvcc.ErrWatcherDuplicateID ∗
    EtcdGrove.v3rpc.msgErrVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrCompacted ∗
    EtcdGrove.v3rpc.msgErrVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCInvalidAuthToken ∗
    EtcdGrove.v3rpc.msgErrVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCAuthOldRevision ∗
    EtcdGrove.v3rpc.msgErrVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCUserEmpty ∗
    EtcdGrove.v3rpc.msgErrVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCPermissionDenied ∗
    EtcdGrove.v3rpc.statusMsgErrVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCWatchCanceled ∗
    (∃ cv : Loc, globalAddr streamFailures ↦□ cv ∗
      ⌜EtcdGrove.prometheus.counterVecOk (GF := GF) cv [go!"Type", go!"API"]⌝) ∗
    EtcdGrove.v3rpc.histVar watchSendLoopWatchStreamDuration ∗
    EtcdGrove.v3rpc.histVar watchSendLoopWatchStreamDurationPerEvent ∗
    EtcdGrove.v3rpc.histVar watchSendLoopControlStreamDuration ∗
    EtcdGrove.v3rpc.histVar watchSendLoopProgressDuration ∗
    (∃ tr : _root_.Perennial.go_opentelemetry_io.otel.trace.noop.Tracer, globalAddr go_etcd_io.etcd.pkg.v3.traceutil.Tracer ↦□
      GoInterface.ok (interface.mk _root_.Perennial.go_opentelemetry_io.otel.trace.noop.Tracer.ty #tr)) ∗
    ctxCanceledPtr ∗
    EtcdGrove.v3rpc.intervalPool)

instance _root_.Perennial.EtcdGrove.v3rpc.watchPkgVars_persistent :
    Persistent (EtcdGrove.v3rpc.watchPkgVars (GF := GF)) := by
  unfold EtcdGrove.v3rpc.watchPkgVars; infer_instance

/-- **The package variable `g` holds an error whose description is `m`** (persistent; #84 (ii) S8,
2026-12-05): what a handler that returns the variable's error as it is (not through `togRPCError`)
needs to tell its description from the refusals'. -/
def errVarDesc (g m : GoString) : IProp GF :=
  iprop(∃ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e ∗
    go_etcd_io.etcd.cache.v3.descIs (GoInterface.ok e) m)

instance errVarDesc_persistent (g m : GoString) : Persistent (errVarDesc (GF := GF) g m) := by
  unfold errVarDesc; infer_instance

/-- **The descriptions of the `rpctypes` errors the checks and interceptors return** (#84 (ii) S8,
2026-12-05; `rpctypes`' facts, `error.go`): the seven of `checkErrVars` and the four of
`interceptorVars` but the learner's (`ErrGRPCNoSpace`, `ErrGRPCNotCapable`,
`ErrGRPCInvalidClientAPIVersion`, `ErrGRPCNoLeader`), each with its literal description, none a
refusal's. -/
abbrev errVarDescs : IProp GF :=
  iprop(errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCEmptyKey
      go!"etcdserver: key is not provided" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCInvalidSortOption
      go!"etcdserver: invalid sort option" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCValueProvided
      go!"etcdserver: value is provided" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCLeaseProvided
      go!"etcdserver: lease is provided" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCTooManyOps
      go!"etcdserver: too many operations in txn request" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCDuplicateKey
      go!"etcdserver: duplicate key given in txn request" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCKeyNotFound
      go!"etcdserver: key not found" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNoSpace
      go!"etcdserver: mvcc: database space exceeded" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNotCapable
      go!"etcdserver: not capable" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCInvalidClientAPIVersion
      go!"etcdserver: invalid client api version" ∗
    errVarDesc go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNoLeader
      go!"etcdserver: no leader")

/-- The package's facts: the error map, the checks' errors, the sort-name maps,
`context.Canceled`, (unit P3b) what the quota wrapper and the interceptors read, and (item 8,
2026-10-17: until then premises of `getServerMetrics` and `Server`) `metricsServerLock` and what it
guards (`metricsVars`) and `etcdserverpb`'s six `ServiceDesc`s (`svcDescsOk`), and (D19j,
2026-10-18) what `watch.go` reads but `io.EOF` (`watchPkgVars`), the context errors' descriptions
(`ctxErrDescs`) and (#84 (ii) S8) the checks' and interceptors' errors' descriptions (`errVarDescs`). -/
abbrev v3rpcInit : IProp GF :=
  iprop(grpcErrMap ∗ checkErrVars ∗ sortNameMaps ∗ ctxCanceledPtr ∗ interceptorVars ∗
    EtcdGrove.v3rpc.metricsVars ∗ EtcdGrove.v3rpc.svcDescsOk ∗ EtcdGrove.v3rpc.watchPkgVars ∗
    ctxErrDescs ∗ errVarDescs)

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc :=
  define_is_pkg_init v3rpcInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc :=
  build_get_is_pkg_init_wf

/-- **A description that is no handler's** (k8s etcd3 7c-2 part 2, S7): neither
`togRPCError`'s future-revision nor its compacted one, nor (kvscw, #84, 2026-12-05) one of the KV
refusals' (`kvRefusalDescs`), nor (#101 item 6, 2026-12-22) the denial's or a refusal's, nor (#89, 2026-12-24)
the no-space one: the handlers' descriptions
(`handlerDescs`). -/
abbrev notReadDesc (err : GoInterface) : IProp GF :=
  go_etcd_io.etcd.cache.v3.notDescIn ([go_etcd_io.etcd.cache.v3.futureRevDesc, go_etcd_io.etcd.cache.v3.compactedDesc,
    go_etcd_io.etcd.cache.v3.keyNotFoundDesc, go_etcd_io.etcd.cache.v3.dupKeyDesc,
    go_etcd_io.etcd.cache.v3.tooManyOpsDesc, go_etcd_io.etcd.cache.v3.authNotEnabledDesc,
    go_etcd_io.etcd.cache.v3.noSpaceDesc, go_etcd_io.etcd.cache.v3.permissionDeniedDesc] ++ go_etcd_io.etcd.cache.v3.refusalDescs) err

/-- **The interceptor's errors are neither read error** (k8s etcd3 7c-2 part 2, S7):
`ErrGRPCNotCapable`, `ErrGRPCInvalidClientAPIVersion` and `ErrGRPCNoLeader` (not
`ErrGRPCNotSupportedForLearner`, a refusal: the interceptor of a voter does not return it), by their descriptions (`rpctypes`' package facts). -/
theorem interceptorErrsNotRead :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNotCapable ↦□
          GoInterface.ok e ∗ notReadDesc (GoInterface.ok e)) ∗
        (∃ e : GoInterfaceOk,
          globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCInvalidClientAPIVersion ↦□
            GoInterface.ok e ∗ notReadDesc (GoInterface.ok e)) ∗
        (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNoLeader ↦□
          GoInterface.ok e ∗ notReadDesc (GoInterface.ok e)) := by
  iintro #Hp
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%e40, #H40, #D40⟩, -, -, ⟨%e43, #H43, #D43⟩, ⟨%e44, #H44, #D44⟩, -⟩
  isplitl []
  · iexists e44; iframe H44
    unfold notReadDesc go_etcd_io.etcd.cache.v3.notDescIn
    isplitr
    · ipureintro; exact nofun
    iexists _; iframe D44; ipureintro; decide
  isplitl []
  · iexists e40; iframe H40
    unfold notReadDesc go_etcd_io.etcd.cache.v3.notDescIn
    isplitr
    · ipureintro; exact nofun
    iexists _; iframe D40; ipureintro; decide
  · iexists e43; iframe H43
    unfold notReadDesc go_etcd_io.etcd.cache.v3.notDescIn
    isplitr
    · ipureintro; exact nofun
    iexists _; iframe D43; ipureintro; decide

end go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc

end init


end Perennial
