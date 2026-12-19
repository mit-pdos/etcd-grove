/-
Package initialization for etcd's server `apply` package (`server/v3/etcdserver/apply`: the
applier chain between the apply thread and the `txn` package), and the instances of the
packages it reaches that no other `Base` states. Every other package it imports already has its
instance: the txn package's (`txn/Base.lean`), mvcc's (`storage/mvcc/Base.lean`: mvcc,
`traceutil`, `lease`, prometheus), the cache's (`cache/v3/Base.lean`: `zap`, `proto`,
`etcdserverpb`, `membershippb`, `authpb`), the server's (`etcdserver/Base.lean`: `cindex`,
`backend`), `etcdserver/errors/Base.lean`, and Perennial's (`context`, `errors`, `sync`, `time`).

Since stage R6 of the raft v3.7 retarget (2026-10-16) it imports raft's `Base`
(`Proof/go_etcd_io/raft/v3/Base.lean`: the instances of `raft`, `raftpb`, `strconv`, `reflect`,
protobuf-go's packages, ...), the server's raft being the verified one (D9).

The instances below are `True` (the packages are translated names-only or types-only); until
2026-10-12 they were in the server's `BaseApply.lean`, which now imports this file: the apply
package must not import the server's translation (the server's proofs will import the apply
package's, unit 3 of the apply plan).

As there, the package facts are assumptions about package initialization, not proved from
`initialize'` (the package's initializer runs the axiomatized initializer of `alarms` and its
`init`, `prometheus.MustRegister(alarms)`). `applyInit` states what the translated code reads of
the package variables: its own gauge `alarms` (a `*prometheus.GaugeVec`, read by the backend's
`Alarm`), and one error variable of an imported package it returns, `etcdserver/errors`'
`ErrCorrupt` (the corrupt applier), a fixed non-nil error, stated here rather than in its
package's facts (`ErrNoSpace` only, the server's), as the txn package does for its foreign
errors; `ErrNoSpace` (quota, capped) is `errors`' fact and mvcc's `ErrCompacted` (`dispatch`)
mvcc's.
-/
module

-- (claim #34 stage 2) `config` imports `fmt` (`VerifyBootstrap`)
public import Proof.github_com.prometheus.client_golang.prometheus.VecOk
public import Perennial.Proof.fmt.Base
public import Code.go_etcd_io.etcd.server.v3.etcdserver.apply
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.apply
public import GeneratedProof.encoding.json
public import GeneratedProof.google_golang_org.grpc.stats
public import GeneratedProof.go_opentelemetry_io.otel.propagation
public import GeneratedProof.go_opentelemetry_io.otel.metric
public import GeneratedProof.net.http
public import Proof.net.http.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.errors.Base
public import Proof.errors.CtxErr
-- (nonleaf-status-errs, 2026-11-26) `errKeyOk`'s `errInvalidUTF8{}` (a translated field-less struct)
public import GeneratedProof.google_golang_org.protobuf.internal.impl
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.server.v3.auth.Base
public import Proof.go_etcd_io.raft.v3.Base
public import Perennial.Proof.sync
public import Proof.github_com.prometheus.client_golang.prometheus.Metric
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.CapPool
public import Perennial.Proof.context.Base
public import GeneratedProof.go_etcd_io.etcd.pkg.v3.wait
public import Perennial.Proof.time
public import Perennial.Proof.context
public import Perennial.Proof.errors
public import Perennial.Proof.log
public import Proof.github_com.prometheus.client_golang.prometheus.Labels
public import Proof.go_etcd_io.etcd.pkg.v3.pbutil.PkgInit
-- (wal-link L2, 2026-11-17) `server/v3/storage` imports the WAL since its storage has bodies
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.net.url.PkgInit
-- (bkarea, 2026-11-22) `config` imports `storage/datadir` (`ServerConfig.BackendPath`)
public import Proof.go_etcd_io.etcd.server.v3.storage.datadir.PkgInit
-- (m1-adv, 2026-12-11) `config` imports `netutil` (`advertiseMatchesCluster`)
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit
-- (KC-14, 2026-12-02) `server/v3/storage` imports `features` (`newBackend`'s `NonBlockingDefrag`)
public import Proof.go_etcd_io.etcd.server.v3.features.PkgInit
public import Proof.crypto.tls.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace EtcdGrove

section errIs
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- **An `errors.New` error, as `errors.Is` sees it**: a pointer error (an `*errorString`,
`errors.IsPointerError`: Go's `==` on it is Lean's equality), a leaf of an error tree without an
`Is` method (`*errorString` has only `Error`; the model's method sets are uninterpreted, so this
is stated, not derived; as the recipes' `errNewLeaf`), nor a `GRPCStatus` method (k8s etcd3 7c,
HS-6: grpc's `status.FromError` accepts it, `statusErrOk`), nor a `Format` method (premise-fixes-4,
2026-11-10: `fmt` prints it with its `Error`, `statusErrOk`), and its `Error` is `Error() string`
(fmt soundness 2, 2026-11-18: `statusErrOk`). -/
def errLeaf (e : GoInterfaceOk) : Prop :=
  _root_.Perennial.errors.IsPointerError e ∧ _root_.Perennial.errors.isLeafError e ∧
    methodSet e.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]) ∧
    methodSet e.ty !! go!"GRPCStatus" = none ∧
    (methodSet e.ty !! go!"Format" = none ∧
      methodSet e.ty !! go!"Error" = some (go.signature.Signature [] false [go.string]))

/-- `errLeaf` without the `Format` conjunct (premise-fixes-4): what
`EtcdGrove.ContextReadErrs.errs` proves of `context.Canceled` (`errVarLeafW`; a premise until ctx-leaf-fix, 2026-11-25); the `Format`
fact follows from Perennial's `context.isInit` (`ContextReadErrs.errs_strong`). -/
def errLeafW (e : GoInterfaceOk) : Prop :=
  _root_.Perennial.errors.IsPointerError e ∧ _root_.Perennial.errors.isLeafError e ∧
    methodSet e.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]) ∧
    methodSet e.ty !! go!"GRPCStatus" = none

/-- **An error `togRPCError` can look up in its `map[error]error`** (ctx-leaf-fix, 2026-11-25; until
then `SafeMapKey` at Perennial's interface keys, which since P8c are `nil` or pointers only, so
false of the two non-pointer errors below: `notes/axiom-review/ctx-readerrs-vacuity.md`): `nil`, a
pointer error, `context.DeadlineExceeded`'s `deadlineExceededError{}` or a bcrypt
`InvalidCostError` (an `int`), or (nonleaf-status-errs, 2026-11-26) protobuf's `errInvalidUTF8{}`, the
field-less struct `proto.Marshal`'s fast path returns for invalid UTF-8 (protobuf-go v1.36.12
`internal/impl/codec_field.go:17`, `codec_gen.go:5041-5049`; `proto.MarshalIRR.spec`), translated as
its struct so that its `==` has semantics. Go's `==` on two of these is Lean's equality
(`v3rpc.errKeys`, `Proof/.../api/v3rpc/ErrMapKey.lean`: the map's keys, `wp_errMap_lookup2`): a
field-less struct type is comparable and has one value. -/
def errKeyOk (k : GoInterface) : Prop :=
  k = GoInterface.nil ∨ (∃ (t : go.GoType) (l : Loc), k = interface.mkOk (go.PointerType t) #l) ∨
    k = interface.mkOk _root_.Perennial.context.deadlineExceededError.ty
      #(zero_val _root_.Perennial.context.deadlineExceededError) ∨
    (∃ c : w64, k = interface.mkOk _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty #c) ∨
    k = interface.mkOk google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty
      #(zero_val google_golang_org.protobuf.internal.impl.errInvalidUTF8)

/-- A pointer error is an `errKeyOk` key. -/
theorem errKeyOk_ptr (e : GoInterfaceOk) (h : _root_.Perennial.errors.IsPointerError e) :
    errKeyOk (GoInterface.ok e) := by
  obtain ⟨T, l, hT, hv⟩ := h
  obtain ⟨ty, v⟩ := e
  simp only at hT hv
  subst hT hv
  exact Or.inr (Or.inl ⟨T, l, rfl⟩)

/-- A bcrypt `InvalidCostError` holding an `int` (`bcrypt.GenerateFromPassword`'s non-pointer
error) is not a pointer, is an `errKeyOk` key, and is not a `deadlineExceededError`. -/
theorem errKeyOk_invalidCost (e : GoInterfaceOk)
    (hic : e.ty = _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty)
    (hc : ∃ c : w64, e.v = #c) :
    (∀ T, e.ty ≠ go.GoType.PointerType T) ∧ errKeyOk (GoInterface.ok e) ∧
      e.ty ≠ _root_.Perennial.context.deadlineExceededError.ty := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨ty, v⟩ := e
  simp only at hic hc
  subst hic hc
  refine ⟨fun T h => ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))), fun h => ?_⟩
  · unfold _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty at h; cases h
  · unfold _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty
      _root_.Perennial.context.deadlineExceededError.ty at h
    cases h

end errIs

section errIsIProp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An error's message**: the error `ei`'s `Error()` returns (a string). What `togRPCError`
needs of a non-nil error it does not map (`status.Error(codes.Unknown, err.Error())`). An
`errors.New` error's (`errors.wp_New`: it returns the message). (fromerror-stable, 2026-11-06) The
same string on every call (`errorMsgIs`): what makes such an error one grpc's `status` accepts
(`statusErrOk_of_leafMsg`); every error it is said of has a fixed message (an `errors.New` cell, a
context error). -/
def errMsgOk (ei : GoInterfaceOk) : IProp GF :=
  iprop(∃ m : GoString, □ ∀ Φ : val → IProp GF, ▷ Φ #m -∗
    WP (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #())) {{ Φ }})

instance errMsgOk_persistent (ei : GoInterfaceOk) : Persistent (errMsgOk (GF := GF) ei) := by
  unfold errMsgOk; infer_instance

/-- An `errMsgOk` error's `Error()` returns some string, as a triple. -/
theorem errMsgOk_triple (ei : GoInterfaceOk) :
    errMsgOk (GF := GF) ei ⊢ {{ True }} (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #()))
      {{ (msg : GoString), RET #msg; True }} := by
  iunfold errMsgOk
  iintro ⟨%m, #H⟩ %Φ !> - HΦ
  iapply H
  inext
  iapply HΦ
  itrivial

theorem errMsgOk_of (ei : GoInterfaceOk) (m : GoString) :
    go_etcd_io.etcd.cache.v3.errorMsgIs (GF := GF) ei m ⊢ errMsgOk ei := by
  iintro #H
  iunfold errMsgOk
  iexists m
  iunfold go_etcd_io.etcd.cache.v3.errorMsgIs at H
  iexact H

/-- An `errMsgOk` error's `Error()` returns (`errorStringSpec`). -/
theorem errMsgOk_errorStringSpec (ei : GoInterfaceOk) :
    errMsgOk (GF := GF) ei ⊢ go_etcd_io.etcd.cache.v3.errorStringSpec ei := by
  iunfold errMsgOk
  iintro ⟨%m, #H⟩
  unfold go_etcd_io.etcd.cache.v3.errorStringSpec
  iintro !> %Φ HΦ
  iapply H
  inext
  iapply HΦ

/-- An `errMsgOk` error's `Error()` returns one string (`errorMsgIs`). -/
theorem errMsgOk_msgIs (ei : GoInterfaceOk) :
    errMsgOk (GF := GF) ei ⊢ ∃ m : GoString, go_etcd_io.etcd.cache.v3.errorMsgIs ei m := by
  iunfold errMsgOk
  iintro ⟨%m, #H⟩
  iexists m
  iunfold go_etcd_io.etcd.cache.v3.errorMsgIs
  iexact H

/-- **What the gRPC layer needs of an error besides its tree** (persistent): `nil`, or a key
`togRPCError` can look up in its error map (`errKeyOk`; a pointer error is one, `errKeyOk_ptr`;
until ctx-leaf-fix, 2026-11-25, a `SafeMapKey` at Perennial's interface keys) whose `Error()`
returns (`errMsgOk`). -/
def errKeyMsg (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨
    (⌜errKeyOk err⌝ ∗ ∃ ei : GoInterfaceOk, ⌜err = GoInterface.ok ei⌝ ∗
      errMsgOk ei))

instance errKeyMsg_persistent (err : GoInterface) : Persistent (errKeyMsg (GF := GF) err) := by
  unfold errKeyMsg; infer_instance

/-- Exact relations of an error tree's methods (`errors.errorWalkTree`): each error's `Is` and
`Unwrap` have one answer, so that `errors.Is`'s answer is a function of the tree
(`errors.isWalk_det`). -/
def exactRels (I : GoInterfaceOk → Bool → Prop) (U : GoInterfaceOk → List GoInterface → Prop) :
    Prop :=
  (∀ ii b b', I ii b → I ii b' → b = b') ∧ (∀ ii cs cs', U ii cs → U ii cs' → cs = cs')

/-- A leaf's relations (`errors.errorWalkTree_leaf`'s) are exact. -/
theorem exactRels_leaf :
    exactRels (fun _ b => b = false) (fun _ (cs : List GoInterface) => cs = []) :=
  ⟨fun _ _ _ h h' => h.trans h'.symm, fun _ _ _ h h' => h.trans h'.symm⟩

/-- **`errors.Is(err, target)` answers `true`** (Go's walk of `err`'s exact tree, the relation
`errors.Is.spec` posts; with `exactRels`, `isWalk_det` makes the answer Go's). (The lease-expiry
plan's E2, revision 5, 2026-11-05: the vocabulary of `EtcdServer.leaseTimeToLive.spec`'s not-found
arm.) -/
def errIsTrue (err target : GoInterface) : IProp GF :=
  iprop(∃ (S : GoInterface → Prop) (I : GoInterfaceOk → Bool → Prop)
      (U : GoInterfaceOk → List GoInterface → Prop),
    _root_.Perennial.errors.errorWalkTree S I U target ∗
    ⌜S err ∧ exactRels I U ∧ _root_.Perennial.errors.IsWalk true I U target err true⌝)

/-- A target `errors.Is` can compare with by `==` in the model (Perennial's `errors.wp_Is`): `nil`
or a pointer error. -/
def ptrTarget [GooseExts] [GoGlobalContext] (target : GoInterface) : Prop :=
  ∀ tii, target = GoInterface.ok tii → _root_.Perennial.errors.IsPointerError tii

/-- **A node of `notCtxTree`'s trees** (persistent): no `As`, `GRPCStatus` or `Format` method
(`errors.plainErrNode`), and an `Error()` that stably returns one string (`errMsgOk`). -/
def ctxFreeNode (ii : GoInterfaceOk) : IProp GF :=
  iprop(⌜errors.plainErrNode ii⌝ ∗ errMsgOk ii)

instance ctxFreeNode_persistent (ii : GoInterfaceOk) : Persistent (ctxFreeNode (GF := GF) ii) := by
  unfold ctxFreeNode; infer_instance

/-- **An error that is not a context error, as `errors.Is` sees it** (persistent; nonleaf-status-errs,
2026-11-26): `errors.Is(err, context.Canceled)` and `errors.Is(err, context.DeadlineExceeded)` answer
`false` (`errors.noMatchTree` at each variable's value, with the typing each `Is` spec asks:
`TreeTyped` at `Canceled`'s pointer, `deTyped` at `DeadlineExceeded`'s `deadlineExceededError{}`), and its
tree's errors have no `As`, `GRPCStatus` or `Format` method (`errors.plainErrNode`) and an `Error()` that stably
returns one string (`errMsgOk`: so no error of the tree is a `nil` pointer whose `Error()` dereferences it), so that
`errors.As`, grpc's `status` functions and `fmt` use only its type, `Unwrap` and `Error()`, and a library that
calls a method of a node `errors.As` matched gets a non-`nil` node (nonleaf review, 2026-11-26: `etcdhttp`'s
`writeError` and rafthttp call `WriteTo` on the node they match).
`applyErrIs`'s alternative to `srvErrOk`: `togRPCError` passes a context error on as it is, and
converts every other error into a status error or its map's value, so such an error never reaches
grpc's server as it is and need not be one grpc's `status` accepts. What `proto.Marshal`'s invalid
UTF-8 errors are (`proto.MarshalIRR.spec`: `impl.errInvalidUTF8{}` and `*prefixError`, both
non-leaves, both unwrapping to protobuf's `errors.Error`). -/
def notCtxTree (err : GoInterface) : IProp GF :=
  iprop((□ ∀ c : GoInterface, globalAddr _root_.Perennial.context.Canceled ↦□ c -∗
      errors.noMatchTree (GF := GF) (fun S => _root_.Perennial.errors.TreeTyped S c) ctxFreeNode err c) ∗
    (□ ∀ d : GoInterface, globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ d -∗
      errors.noMatchTree (GF := GF) deTyped ctxFreeNode err d))

instance notCtxTree_persistent (err : GoInterface) : Persistent (notCtxTree (GF := GF) err) := by
  unfold notCtxTree; infer_instance

/-- **A context error is no `notCtxTree`**: it is the value of `Canceled` or `DeadlineExceeded`, which
the tree at that value holds. -/
theorem notCtxTree_isCtxErr (err : GoInterface) :
    notCtxTree (GF := GF) err ⊢ context.isCtxErr err -∗ False := by
  iintro #Hn0 #He
  iunfold notCtxTree at Hn0
  icases Hn0 with ⟨#Hc, #Hd⟩
  unfold context.isCtxErr
  icases He with (⟨#Hv, %x, %hx, -⟩ | ⟨#Hv, %hx⟩)
  · ihave #Hn := Hc $$ %err Hv
    iunfold errors.noMatchTree at Hn
    icases Hn with ⟨%S, %M, -, %HS, -⟩
    subst hx
    exfalso
    exact (HS.2.2 _ HS.1).1 rfl
  · ihave #Hn := Hd $$ %err Hv
    iunfold errors.noMatchTree at Hn
    icases Hn with ⟨%S, %M, -, %HS, -⟩
    subst hx
    exfalso
    exact (HS.2.2 _ HS.1).1 rfl

/-- **An error the applier returns, as `errors.Is` and the gRPC layer see it** (persistent): for
any target, the error is in an error tree (`errors.errorIsTree`: the specs of its `Is` and
`Unwrap` methods, if it has them, which return without panicking), whose errors of the target's
type hold pointers if the target is a pointer error (`errors.TreeTyped`, Go's typing, for the
targets `errors.wp_Is` takes, `ptrTarget`: 2026-10-13, the request path's unit 4a, so that
`context.DeadlineExceeded`, a struct error, is one; until then for every target, which no
non-pointer error meets at itself); and it is `nil` or a
safe map key whose `Error()` returns (`errKeyMsg`, what `togRPCError` needs: 2026-10-12, the
request path's unit 3a, so that every error the server's request path returns can go to the
gRPC layer). What `errors.Is(ar.Err, ErrNoSpace)` (the server's `applyEntryNormal`) and
`errors.Is(ar.Err, mvcc.ErrCompacted)` (`dispatch`'s metrics) need of it (`errors.wp_Is`,
through `applyErrIs_tree`). As `clientErrIs` for the client's errors. Defined here, in the apply
package's `Base` (moved from the server's `InvApplier.lean`, 2026-10-12, the merge of the apply
package's unit 2), so that the apply package states it and the server reads it
(`apply.resultErrOk`). `nil` has it (`applyErrIs_nil`), and so has an `errors.New` error
(`applyErrIs_leaf`).

The tree is exact (2026-11-01, the lease rows at the gRPC level): its `Is` and `Unwrap` methods
have one answer each (`errors.errorWalkTree` at functional relations, `exactRels`), so that two
`errors.Is` calls of one error and target answer the same (`errors.isWalk_det`), as Go's do:
`v3rpc/lease.go` tests `errors.Is(err, ErrLeaseNotFound)` twice. `applyErrIs_tree` is the
over-approximating tree the other callers take.

(k8s etcd3 7c, HS-6, 2026-11-06; errorf-wrap, 2026-11-06) And grpc's server and the prometheus
interceptor take it (`srvErrOk`: grpc's `status.FromError` accepts it, `statusErrOk`: `nil`, or
a leaf whose `Error()` returns and whose `GRPCStatus`/`Is`, if any, return), so that `togRPCError`,
which returns a context error as it is, returns a handler error grpc's server and the prometheus
interceptor can take. Every error the server's request path returns is a leaf, or (a cancelled
read's) a context error wrapped by `fmt.Errorf`'s `%w` (`ctxWrapErr`, `applyErrIs_ctxWrap`).

(errors-is-deadline, 2026-11-23) The tree's errors of type `deadlineExceededError` hold
`deadlineExceededError{}` (`deTyped`, Go's typing). `togRPCError`'s
`errors.Is(err, context.DeadlineExceeded)` needs this (`errors.IsDeadlineExceeded`, through
`applyErrIs_treeDE`).

(nonleaf-status-errs, 2026-11-26) `srvErrOk err`, or an error that is no context error
(`notCtxTree`), which `togRPCError` never passes on as it is: `proto.Marshal`'s invalid UTF-8 errors
(`proto.MarshalIRR.spec`), which are no leaves and so not `srvErrOk`
(`notes/axiom-review/nonleaf-status-errs.md`). Until then `srvErrOk err` alone, which made that
axiom's post false. -/
def applyErrIs (err : GoInterface) : IProp GF :=
  iprop((□ ∀ target : GoInterface, ∃ (S : GoInterface → Prop) (I : GoInterfaceOk → Bool → Prop)
      (U : GoInterfaceOk → List GoInterface → Prop),
    _root_.Perennial.errors.errorWalkTree (GF := GF) S I U target ∗
    ⌜S err ∧ (ptrTarget target → _root_.Perennial.errors.TreeTyped S target) ∧ exactRels I U ∧
      deTyped S⌝) ∗
    errKeyMsg err ∗ (go_etcd_io.etcd.cache.v3.srvErrOk err ∨ notCtxTree err))

instance applyErrIs_persistent (err : GoInterface) :
    Persistent (applyErrIs (GF := GF) err) := by
  unfold applyErrIs; infer_instance

/-- The exact error tree of an `applyErrIs` error (what `errors.Is.spec` takes, with
`errors.isWalk_det`). -/
theorem applyErrIs_walk (err : GoInterface) :
    applyErrIs (GF := GF) err ⊢ □ ∀ target : GoInterface,
      ∃ (S : GoInterface → Prop) (I : GoInterfaceOk → Bool → Prop)
        (U : GoInterfaceOk → List GoInterface → Prop),
        _root_.Perennial.errors.errorWalkTree (GF := GF) S I U target ∗
        ⌜S err ∧ (ptrTarget target → _root_.Perennial.errors.TreeTyped S target) ∧
          exactRels I U⌝ := by
  iunfold applyErrIs
  iintro ⟨#H, -, -⟩
  iintro !> %target
  ihave ⟨%S, %I, %U, #Ht, %HS⟩ := H $$ %target
  iexists S, I, U
  iframe Ht
  ipureintro; exact ⟨HS.1, HS.2.1, HS.2.2.1⟩

/-- An `applyErrIs` error is one grpc's server and the prometheus interceptor take (`srvErrOk`), or
no context error (`notCtxTree`). -/
theorem applyErrIs_srv (err : GoInterface) :
    applyErrIs (GF := GF) err ⊢ go_etcd_io.etcd.cache.v3.srvErrOk err ∨ notCtxTree err := by
  iunfold applyErrIs
  iintro ⟨-, -, #H⟩
  iexact H

/-- An `applyErrIs` context error is one grpc's server and the prometheus interceptor take
(`srvErrOk`): it is no `notCtxTree`. -/
theorem applyErrIs_srvErrOk_ctx (err : GoInterface) :
    applyErrIs (GF := GF) err ⊢ context.isCtxErr err -∗ go_etcd_io.etcd.cache.v3.srvErrOk err := by
  iintro #H #Hc
  ihave #Hs := applyErrIs_srv err $$ H
  icases Hs with (#Hs | #Hn)
  · iexact Hs
  · iexfalso
    iapply notCtxTree_isCtxErr err $$ Hn Hc

/-- **A leaf error without `Is` or `GRPCStatus`, whose `Error()` returns, is one grpc's `status`
accepts** (k8s etcd3 7c, HS-6). -/
theorem statusErrOk_of_leafMsg (e : GoInterfaceOk) (hl : _root_.Perennial.errors.isLeafError e)
    (hIs : methodSet e.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]))
    (hG : methodSet e.ty !! go!"GRPCStatus" = none)
    (hF : methodSet e.ty !! go!"Format" = none ∧
      methodSet e.ty !! go!"Error" = some (go.signature.Signature [] false [go.string]))
    (hst : go_etcd_io.etcd.cache.v3.stTypedErr e)
    (hr : go_etcd_io.etcd.cache.v3.errReflOk (GF := GF) e) :
    errMsgOk (GF := GF) e ⊢ go_etcd_io.etcd.cache.v3.statusErrOk (GoInterface.ok e) := by
  iintro #Hm
  unfold go_etcd_io.etcd.cache.v3.statusErrOk
  iintro !> %e' %he
  cases he
  isplitr
  · iapply errMsgOk_msgIs $$ Hm
  isplitr
  · ipureintro; exact hl
  isplitr
  rotate_left
  · ipureintro; exact ⟨hF, hst, hr⟩
  unfold go_etcd_io.etcd.cache.v3.grpcErrMethodsOk
  isplitl
  · iintro %h
    rw [hG] at h; cases h
  · iintro %h
    exact absurd h hIs

/-- The error tree of an `applyErrIs` error, over-approximated (what this repository's
`errors.Is.spec` takes). -/
theorem applyErrIs_tree [_root_.Perennial.errors.Assumptions] (err : GoInterface) :
    applyErrIs (GF := GF) err ⊢ □ ∀ target : GoInterface,
      ∃ (S : GoInterface → Prop) (M : GoInterfaceOk → Prop),
        _root_.Perennial.errors.errorIsTree (GF := GF) S M target ∗
        ⌜S err ∧ (ptrTarget target → _root_.Perennial.errors.TreeTyped S target)⌝ := by
  iintro #H
  ihave #Hw := applyErrIs_walk err $$ H
  iintro !> %target
  ihave ⟨%S, %I, %U, #Ht, %HS⟩ := Hw $$ %target
  iexists S, (fun ii => I ii true)
  isplitl
  · iapply _root_.Perennial.errors.errorIsTree_of_walk S I U target $$ Ht
  ipureintro; exact ⟨HS.1, HS.2.1⟩

/-- The error tree of an `applyErrIs` error, over-approximated, with its typing (`deTyped`): what
`errors.IsDeadlineExceeded.spec` takes. -/
theorem applyErrIs_treeDE [_root_.Perennial.errors.Assumptions] (err : GoInterface) :
    applyErrIs (GF := GF) err ⊢ □ ∀ target : GoInterface,
      ∃ (S : GoInterface → Prop) (M : GoInterfaceOk → Prop),
        _root_.Perennial.errors.errorIsTree (GF := GF) S M target ∗ ⌜S err ∧ deTyped S⌝ := by
  iunfold applyErrIs
  iintro ⟨#H, -, -⟩
  iintro !> %target
  ihave ⟨%S, %I, %U, #Ht, %HS⟩ := H $$ %target
  iexists S, (fun ii => I ii true)
  isplitl
  · iapply _root_.Perennial.errors.errorIsTree_of_walk S I U target $$ Ht
  ipureintro; exact ⟨HS.1, HS.2.2.2⟩

/-- `nil` is in the empty tree. -/
theorem applyErrIs_nil : ⊢ applyErrIs (GF := GF) GoInterface.nil := by
  iunfold applyErrIs
  isplitl
  rotate_left
  · isplitl
    · iunfold errKeyMsg; ileft; ipureintro; rfl
    · ileft; iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
  iintro !> %target
  iexists (· = GoInterface.nil), (fun _ b => b = false), (fun _ cs => cs = [])
  isplitl
  · iintro !> %ii %h
    cases h
  ipureintro
  refine ⟨rfl, fun _ => ?_, exactRels_leaf, fun ii h => by cases h⟩
  intro ii tii h
  cases h

/-- An `errors.New` error (whose `Error()` returns) is a one-error tree. -/
theorem applyErrIs_leaf [_root_.Perennial.errors.Assumptions] (e : GoInterfaceOk) (h : errLeaf e) :
    errMsgOk (GF := GF) e ⊢ applyErrIs (GoInterface.ok e) := by
  iintro #Hm
  iunfold applyErrIs
  isplitl
  rotate_left
  · isplitl
    · iunfold errKeyMsg; iright
      isplitr
      · ipureintro; exact errKeyOk_ptr e h.1
      iexists e; iframe Hm; ipureintro; rfl
    · ileft
      iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk
      iapply statusErrOk_of_leafMsg e h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
        (go_etcd_io.etcd.cache.v3.stTypedErr_ptr e h.1) (go_etcd_io.etcd.cache.v3.errReflOk_of_ptr e h.1) $$ Hm
  iintro !> %target
  iexists (· = GoInterface.ok e), (fun _ b => b = false), (fun _ cs => cs = [])
  isplitl
  · iapply _root_.Perennial.errors.errorWalkTree_leaf e target h.2.1 h.2.2.1
  ipureintro
  exact ⟨rfl, fun _ => _root_.Perennial.errors.treeTyped_pointer e target h.1, exactRels_leaf,
    deTyped_single e (deTypedErr_ptr e h.1)⟩

/-- A key of `togRPCError`'s map that is not a pointer (`deadlineExceededError{}` or an
`InvalidCostError`) is `stTypedErr` (#45): it is no `EtcdError`, and of type `deadlineExceededError`
it holds `deadlineExceededError{}` (`deTypedErr`). -/
theorem stTypedErr_of_valKey (e : GoInterfaceOk) (hty : ∀ T, e.ty ≠ go.GoType.PointerType T)
    (hkey : errKeyOk (GoInterface.ok e)) (hde : deTypedErr e) :
    go_etcd_io.etcd.cache.v3.stTypedErr e := by
  refine ⟨fun h => ?_, hde, fun T h => absurd h (hty T)⟩
  exfalso
  rcases hkey with hn | ⟨t, l, hk⟩ | hk | ⟨c, hk⟩ | hk
  · cases hn
  · simp only [interface.mkOk] at hk; injection hk with hk; subst hk; exact hty t rfl
  · simp only [interface.mkOk] at hk; injection hk with hk; subst hk
    simp only at h
    unfold _root_.Perennial.context.deadlineExceededError.ty
      go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty at h
    simp at h
  · simp only [interface.mkOk] at hk; injection hk with hk; subst hk
    simp only at h
    unfold _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty
      go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty at h
    simp at h
  · simp only [interface.mkOk] at hk; injection hk with hk; subst hk
    simp only at h
    unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty
      go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty at h
    simp at h

/-- A key of `togRPCError`'s map is `errReflOk` (reflect-ext): a pointer, `deadlineExceededError`
(an empty struct), `bcrypt.InvalidCostError` (an `int`) or protobuf's `errInvalidUTF8` (an empty
struct). -/
theorem errReflOk_of_valKey [_root_.Perennial.errors.Assumptions] [_root_.Perennial.context.Assumptions]
    [_root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions]
    [google_golang_org.protobuf.internal.impl.Assumptions] (e : GoInterfaceOk)
    (hkey : errKeyOk (GoInterface.ok e)) :
    go_etcd_io.etcd.cache.v3.errReflOk (GF := GF) e := by
  rcases hkey with hn | ⟨t, l, hk⟩ | hk | ⟨c, hk⟩ | hk
  · cases hn
  · simp only [interface.mkOk] at hk; injection hk with hk; subst hk
    exact go_etcd_io.etcd.cache.v3.errReflOk_ptr _ _
  · simp only [interface.mkOk] at hk; injection hk with hk; subst hk
    exact go_etcd_io.etcd.cache.v3.errReflOk_deadline _
  · simp only [interface.mkOk] at hk; injection hk with hk; subst hk
    refine ⟨?_, w64, inferInstance, inferInstance, ⟨inferInstance⟩⟩
    have hu : underlying _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty = go.int := by
      rw [go.is_underlying (t := _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty)] <;> rfl
    haveI : _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty ↓u go.int := ⟨hu⟩
    have hm : go.layoutModelled _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty = false := by
      unfold _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty; decide
    haveI : go.NotLayoutModelled _root_.Perennial.golang_org.x.crypto.bcrypt.InvalidCostError.ty := ⟨hm⟩
    have hk : go.kindOf go.int = some 2 := by
      simp [go.kindOf, List.find?, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.float32, go.float64, go.complex64, go.complex128, go.string, «unsafe».Pointer]
    refine ⟨by simp [hu, go.isInterfaceType, go.int], by simp [hu, go.isUntypedNil, go.int],
      ⟨2, by rw [hu]; exact hk⟩, hm, 1, _, reflect.directIfaceN_of_kind 0 hk (by omega) (by omega)⟩
  · simp only [interface.mkOk] at hk; injection hk with hk; subst hk
    refine ⟨?_, google_golang_org.protobuf.internal.impl.errInvalidUTF8, inferInstance, inferInstance,
      ⟨inferInstance⟩⟩
    have hu : underlying google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty =
        go.GoType.StructType [] := by
      rw [go.is_underlying (t := google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty)]
      unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.underlying
        google_golang_org.protobuf.internal.impl.errInvalidUTF8.fields
      rfl
    have hm : go.layoutModelled google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty = false := by
      unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty; decide
    refine ⟨by rw [hu]; rfl, by rw [hu]; rfl, ⟨25, by rw [hu]; rfl⟩, hm, 1, false, ?_⟩
    simp [reflect.directIfaceN, hu, hm]

/-- **A leaf error that is not a pointer** (as `context.DeadlineExceeded`'s
`deadlineExceededError{}`): no `Is`, `As` or `Unwrap` method, a dynamic type that is not a pointer
type (so no pointer target has its type: `TreeTyped` holds of every target `wp_Is` takes), a
key of `togRPCError`'s map (`errKeyOk`), without a `GRPCStatus` method (k8s etcd3 7c,
HS-6), whose `Error()` returns. If it is of type `deadlineExceededError`, it holds
`deadlineExceededError{}` (`hde`, Go's typing; errors-is-deadline, 2026-11-23). (ctx-leaf-fix, 2026-11-25) A key of the
map: `errKeyOk` (`deadlineExceededError{}` or an `InvalidCostError`; until then a `SafeMapKey` at
Perennial's interface keys, false of a non-pointer). -/
theorem applyErrIs_valLeaf [_root_.Perennial.errors.Assumptions] (e : GoInterfaceOk) (hleaf : _root_.Perennial.errors.isLeafError e)
    (hIs : methodSet e.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]))
    (hty : ∀ T, e.ty ≠ go.GoType.PointerType T)
    (hkey : errKeyOk (GoInterface.ok e))
    (hG : methodSet e.ty !! go!"GRPCStatus" = none)
    (hF : methodSet e.ty !! go!"Format" = none ∧
      methodSet e.ty !! go!"Error" = some (go.signature.Signature [] false [go.string]))
    (hde : deTypedErr e) (hr : go_etcd_io.etcd.cache.v3.errReflOk (GF := GF) e) :
    errMsgOk (GF := GF) e ⊢ applyErrIs (GoInterface.ok e) := by
  iintro #Hm
  iunfold applyErrIs
  isplitl
  rotate_left
  · isplitl
    · iunfold errKeyMsg; iright
      isplitr
      · ipureintro; exact hkey
      iexists e; iframe Hm; ipureintro; rfl
    · ileft
      iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk
      iapply statusErrOk_of_leafMsg e hleaf hIs hG hF (stTypedErr_of_valKey e hty hkey hde)
        hr $$ Hm
  iintro !> %target
  iexists (· = GoInterface.ok e), (fun _ b => b = false), (fun _ cs => cs = [])
  isplitl
  · iapply _root_.Perennial.errors.errorWalkTree_leaf e target hleaf hIs
  ipureintro
  refine ⟨rfl, fun hpt ii tii hii ht hty' => ?_, exactRels_leaf, deTyped_single e hde⟩
  cases hii
  obtain ⟨T, l, hT, -⟩ := hpt tii ht
  exact absurd (hty'.trans hT) (hty T)

/-- **The exact error tree of `err`**, as `applyErrIs` states it (its first conjunct,
`applyErrIs_walkDE`). -/
abbrev errTreeOk (err : GoInterface) : IProp GF :=
  iprop(□ ∀ target : GoInterface, ∃ (S : GoInterface → Prop) (I : GoInterfaceOk → Bool → Prop)
      (U : GoInterfaceOk → List GoInterface → Prop),
    _root_.Perennial.errors.errorWalkTree (GF := GF) S I U target ∗
    ⌜S err ∧ (ptrTarget target → _root_.Perennial.errors.TreeTyped S target) ∧ exactRels I U ∧
      deTyped S⌝)

/-- An `applyErrIs` error's exact tree, with its typing (`errTreeOk`). -/
theorem applyErrIs_walkDE (err : GoInterface) : applyErrIs (GF := GF) err ⊢ errTreeOk err := by
  iunfold applyErrIs
  iintro ⟨#H, -, -⟩
  iexact H

open Iris.ProofMode in
/-- An error's node in a larger tree with larger relations is a node there. -/
theorem errorWalkNode_mono (S S' : GoInterface → Prop) (I I' : GoInterfaceOk → Bool → Prop)
    (U U' : GoInterfaceOk → List GoInterface → Prop) (target : GoInterface) (j : GoInterfaceOk)
    (hS : ∀ e, S e → S' e) (hI : ∀ b, I j b → I' j b) (hU : ∀ cs, U j cs → U' j cs) :
    _root_.Perennial.errors.errorWalkNode (GF := GF) S I U target j ⊢
      _root_.Perennial.errors.errorWalkNode (GF := GF) S' I' U' target j := by
  iintro Hn
  unfold _root_.Perennial.errors.errorWalkNode
  icases Hn with ⟨HIs, HUnwrap⟩
  isplitl [HIs]
  · by_cases h : methodSet j.ty !! go!"Is" = some (go.Signature [go.error] false [go.bool])
    · simp only [h, ↓reduceIte]
      icases HIs with #HIs
      iintro !> %Φ - HΦ
      wp_apply HIs as %b %Hb
      iapply HΦ
      ipureintro; exact hI b Hb
    · simp only [h, ↓reduceIte]
      icases HIs with %Hb
      ipureintro; exact hI false Hb
  · by_cases h1 : methodSet j.ty !! go!"Unwrap" = some (go.Signature [] false [go.error])
    · simp only [h1, ↓reduceIte]
      icases HUnwrap with #HUnwrap
      iintro !> %Φ - HΦ
      wp_apply HUnwrap as %e ⟨%He, %Hu⟩
      iapply HΦ
      ipureintro; exact ⟨hS e He, hU _ Hu⟩
    · by_cases h2 : methodSet j.ty !! go!"Unwrap" =
          some (go.Signature [] false [go.GoType.SliceType go.error])
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        icases HUnwrap with #HUnwrap
        iintro !> %Φ - HΦ
        wp_apply HUnwrap as %sl %dq %es ⟨Hs, %Hes, %Hu⟩
        iapply HΦ
        iframe
        ipureintro; exact ⟨fun e he => hS e (Hes e he), hU _ Hu⟩
      · simp only [h1, h2, ↓reduceIte]
        icases HUnwrap with %Hu
        ipureintro; exact hU _ Hu

open Iris.ProofMode in
/-- **The tree of a `%w` wrap** (`fmt.wrapErrIs`, Go's `*fmt.wrapError`) over an error whose tree
is known: the wrap's node (no `Is`; `Unwrap` gives the wrapped error) added to it. -/
theorem errTreeOk_wrap (ii : GoInterfaceOk) (mid : GoInterface) (pre : GoString) :
    EtcdGrove.fmt.wrapErrIs (GF := GF) ii mid pre ⊢ errTreeOk mid -∗ errTreeOk (GoInterface.ok ii) := by
  iintro #Hw #Ht !> %target
  ihave ⟨%S, %I, %U, #Htr, %HS⟩ := Ht $$ %target
  iunfold EtcdGrove.fmt.wrapErrIs at Hw
  icases Hw with ⟨%Hm, -, #HU⟩
  obtain ⟨hptr, hUn, -, hIs, -⟩ := Hm
  iexists (fun e => e = GoInterface.ok ii ∨ S e),
    (fun j b => (j = ii ∧ b = false) ∨ (j ≠ ii ∧ I j b)),
    (fun j cs => (j = ii ∧ cs = [mid]) ∨ (j ≠ ii ∧ U j cs))
  isplitl
  · iintro !> %j %hj
    by_cases hji : j = ii
    · subst hji
      unfold _root_.Perennial.errors.errorWalkNode
      simp only [hIs, hUn, ↓reduceIte]
      isplitl
      · ipureintro; simp
      · iintro !> %Φ - HΦ
        iapply HU
        inext
        iapply HΦ
        ipureintro
        simp [HS.1]
    · have hjS : S (GoInterface.ok j) := by
        rcases hj with h | h
        · cases h; exact absurd rfl hji
        · exact h
      ihave Hn := Htr $$ %j %hjS
      iapply errorWalkNode_mono S _ I _ U _ target j (fun e h => Or.inr h)
        (fun b h => Or.inr ⟨hji, h⟩) (fun cs h => Or.inr ⟨hji, h⟩) $$ Hn
  · ipureintro
    refine ⟨Or.inl rfl, fun hpt ii' tii hii' ht hty => ?_, ⟨?_, ?_⟩, ?_⟩
    · rcases hii' with h | h
      · cases h
        obtain ⟨T, l, -, hl⟩ := hptr
        exact ⟨l, hl⟩
      · exact HS.2.1 hpt ii' tii h ht hty
    · intro j b b' h h'
      rcases h with ⟨h0, rfl⟩ | ⟨hne, h⟩ <;> rcases h' with ⟨h1, rfl⟩ | ⟨hne', h'⟩
      · rfl
      · exact absurd h0 hne'
      · exact absurd h1 hne
      · exact HS.2.2.1.1 j b b' h h'
    · intro j cs cs' h h'
      rcases h with ⟨h0, rfl⟩ | ⟨hne, h⟩ <;> rcases h' with ⟨h1, rfl⟩ | ⟨hne', h'⟩
      · rfl
      · exact absurd h0 hne'
      · exact absurd h1 hne
      · exact HS.2.2.1.2 j cs cs' h h'
    · intro j hj
      rcases hj with h | h
      · cases h; exact deTypedErr_ptr ii hptr
      · exact HS.2.2.2 j h

open Iris.ProofMode in
/-- **The tree of a chain of `%w` wraps** (`fmt.wrapChain`) down to an error whose tree is known:
each level Go's wrap (`errTreeOk_wrap`) or the model's `*errors.errorString` (a leaf, by `hleaf`,
which ends the chain). -/
theorem errTreeOk_chain [_root_.Perennial.errors.Assumptions]
    (hleaf : ∀ x : Loc, errLeaf ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩)
    (pres : List GoString) (err c : GoInterface) :
    EtcdGrove.fmt.wrapChain (GF := GF) pres err c ⊢ errTreeOk c -∗ errTreeOk err := by
  induction pres generalizing err with
  | nil =>
    rw [EtcdGrove.fmt.wrapChain_nil]
    iintro %h #Ht
    subst h
    iexact Ht
  | cons pre ps ih =>
    rw [EtcdGrove.fmt.wrapChain_cons]
    iintro ⟨%ii, %Hii, #Hb⟩ #Ht
    subst Hii
    icases Hb with (#Hm | ⟨%mid, #Hw, #Hch⟩)
    · iunfold EtcdGrove.fmt.modelErrIs at Hm
      icases Hm with ⟨%x, %Hx, %s0, -, #Hs⟩
      subst Hx
      ihave #HA : applyErrIs (GoInterface.ok
          ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩) $$ []
      · iapply applyErrIs_leaf _ (hleaf x)
        iunfold errMsgOk
        iexists _
        iexact Hs
      iapply applyErrIs_walkDE $$ HA
    · iapply errTreeOk_wrap ii mid pre $$ Hw
      iapply ih mid $$ Hch Ht

open Iris.ProofMode in
/-- **A context error wrapped by `%w` is one the gRPC layer can take** (`applyErrIs`;
errorf-wrap, 2026-11-06, in place of `applyErrIs_errorf`): its tree is the chain's over the
context error's (`errTreeOk_chain`, given that the context errors are `applyErrIs`), it is a
pointer error (a safe map key) whose `Error()` returns, and grpc's server takes it (`srvErrOk`'s
right side). -/
theorem applyErrIs_ctxWrap [_root_.Perennial.errors.Assumptions] (err : GoInterface)
    (hleaf : ∀ x : Loc, errLeaf ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩) :
    go_etcd_io.etcd.cache.v3.ctxWrapErr (GF := GF) err ⊢
      (□ ∀ c : GoInterface, context.isCtxErr c -∗ applyErrIs c) -∗ applyErrIs err := by
  iintro #Hw #Hctx
  ihave #Hw' := Hw
  iunfold go_etcd_io.etcd.cache.v3.ctxWrapErr at Hw'
  icases Hw' with ⟨%pres, %c, %Hp, #Hch, #Hce⟩
  ihave #HAc := Hctx $$ Hce
  ihave #Htc := applyErrIs_walkDE c $$ HAc
  ihave #Hte := errTreeOk_chain hleaf pres err c $$ Hch Htc
  iunfold applyErrIs
  isplitl
  · iexact Hte
  isplitl
  · cases pres with
    | nil => exact absurd rfl Hp
    | cons pre ps =>
      rw [EtcdGrove.fmt.wrapChain_cons]
      icases Hch with ⟨%ii, %Hii, #Hb⟩
      subst Hii
      iunfold errKeyMsg
      iright
      icases Hb with (#Hm | ⟨%mid, #Hw2, -⟩)
      · iunfold EtcdGrove.fmt.modelErrIs at Hm
        icases Hm with ⟨%x, %Hx, %s0, -, #Hs⟩
        subst Hx
        isplitr
        · ipureintro; exact errKeyOk_ptr _ ⟨_, x, rfl, rfl⟩
        iexists _
        isplitr
        · ipureintro; rfl
        iunfold errMsgOk
        iexists _
        iexact Hs
      · iunfold EtcdGrove.fmt.wrapErrIs at Hw2
        icases Hw2 with ⟨%Hm, ⟨%s, #Hs⟩, -⟩
        isplitr
        · ipureintro; exact errKeyOk_ptr ii Hm.1
        iexists ii
        isplitr
        · ipureintro; rfl
        iunfold errMsgOk
        iexists _
        iexact Hs
  · ileft
    unfold go_etcd_io.etcd.cache.v3.srvErrOk
    iright
    iexact Hw

/-- **The error variable `g` holds an `errors.New` error** (persistent; a package fact): a leaf
pointer error whose `Error()` returns (`errors.wp_New`; the message part since 2026-10-12, the
request path's unit 3a). -/
def errVarLeaf (g : GoString) : IProp GF :=
  iprop(∃ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e ∗ ⌜errLeaf e⌝ ∗ errMsgOk e)

instance errVarLeaf_persistent (g : GoString) : Persistent (errVarLeaf (GF := GF) g) := by
  unfold errVarLeaf; infer_instance

/-- `errVarLeaf` over `errLeafW` (premise-fixes-4): what `EtcdGrove.ContextReadErrs.errs`
proves (a premise until ctx-leaf-fix, 2026-11-25). -/
def errVarLeafW (g : GoString) : IProp GF :=
  iprop(∃ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e ∗ ⌜errLeafW e⌝ ∗ errMsgOk e)

instance errVarLeafW_persistent (g : GoString) : Persistent (errVarLeafW (GF := GF) g) := by
  unfold errVarLeafW; infer_instance

/-- The error the variable `g` holds (as the txn package's `errVarIs` states it) is one
`errors.Is` can take, if `g` holds an `errors.New` error. -/
theorem errVar_applyErrIs [_root_.Perennial.errors.Assumptions] (g : GoString) (err : GoInterface) :
    errVarLeaf (GF := GF) g ⊢
      (∃ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝) -∗
      applyErrIs err := by
  iunfold errVarLeaf
  iintro ⟨%e, #He, %hl, #Hm⟩ ⟨%e', #He', %heq⟩
  icombine He He' gives %h
  subst heq
  cases h
  iapply applyErrIs_leaf e hl $$ Hm

/-- The variable `g`'s error, one `errors.Is` can take. -/
theorem errVarLeaf_get [_root_.Perennial.errors.Assumptions] (g : GoString) :
    errVarLeaf (GF := GF) g ⊢
      ∃ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) := by
  iunfold errVarLeaf
  iintro ⟨%e, #He, %hl, #Hm⟩
  iexists e
  iframe He
  iapply applyErrIs_leaf e hl $$ Hm

/-- **The auth package's error variables but `ErrAuthNotEnabled`** (#84 part 2 (A), 2026-12-06): the
errors an auth check, the request side or the admin side returns (`auth.authErrMsgs`' names);
`ErrAuthNotEnabled` only `Authenticate`/`CheckPassword` return (`auth/store.go:339,367`). -/
def authErrVarNames : List GoString :=
  ((go_etcd_io.etcd.server.v3.auth.authErrMsgs).map Prod.fst).filter
    (· ≠ go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled)

theorem mem_authErrVarNames {g : GoString} :
    g ∈ authErrVarNames ↔ g ∈ (go_etcd_io.etcd.server.v3.auth.authErrMsgs).map Prod.fst ∧
      g ≠ go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled := by
  unfold authErrVarNames; simp [List.mem_filter]

theorem authErrVarNames_sub {g : GoString} (h : g ∈ authErrVarNames) :
    g ∈ (go_etcd_io.etcd.server.v3.auth.authErrMsgs).map Prod.fst :=
  (mem_authErrVarNames.1 h).1

/-- **An auth variable other than `ErrAuthNotEnabled` has another message** (#84 part 2 F1): what tells
its cell from `ErrAuthNotEnabled`'s. -/
theorem authErrMsgs_msg_ne_ANE {g m : GoString} (hmem : (g, m) ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (hg : g ≠ go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled) : m ≠ go!"auth: authentication is not enabled" := by
  simp only [go_etcd_io.etcd.server.v3.auth.authErrMsgs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hg | decide

/-- `g ≠ ErrAuthNotEnabled` for one of the auth package's variable names: unfold the names (string
literals) and decide (#84 part 2 (A)). -/
macro "auth_name_ne" : tactic => `(tactic| (simp only [ne_eq, go_etcd_io.etcd.server.v3.auth.ErrRootUserNotExist, go_etcd_io.etcd.server.v3.auth.ErrRootRoleNotExist, go_etcd_io.etcd.server.v3.auth.ErrUserAlreadyExist, go_etcd_io.etcd.server.v3.auth.ErrUserEmpty, go_etcd_io.etcd.server.v3.auth.ErrUserNotFound, go_etcd_io.etcd.server.v3.auth.ErrRoleAlreadyExist, go_etcd_io.etcd.server.v3.auth.ErrRoleNotFound, go_etcd_io.etcd.server.v3.auth.ErrRoleEmpty, go_etcd_io.etcd.server.v3.auth.ErrPermissionNotGiven, go_etcd_io.etcd.server.v3.auth.ErrAuthFailed, go_etcd_io.etcd.server.v3.auth.ErrNoPasswordUser, go_etcd_io.etcd.server.v3.auth.ErrPermissionDenied, go_etcd_io.etcd.server.v3.auth.ErrRoleNotGranted, go_etcd_io.etcd.server.v3.auth.ErrPermissionNotGranted, go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled, go_etcd_io.etcd.server.v3.auth.ErrAuthOldRevision, go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthToken, go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthOpts, go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthMgmt]; decide))

/-- **`nil` or one of the auth package's error variables** (persistent; the auth plan's E3i,
2026-10-27): what the auth store's checks return (`auth.authErrIs`, its request side's five), stated
over the package's message list (`auth.authErrMsgs`), a leaf error (`errLeaf`), so that an error the
auth layer refuses with is told apart from `etcdserver/errors.ErrNoSpace` (`applyErrVars`'
`authErrsApart`) and `errors.Is` of it and `ErrNoSpace` is false. (#84 part 2 (A), 2026-12-06) Never
`ErrAuthNotEnabled` (`authErrVarNames`), which only `Authenticate`/`CheckPassword` return
(`auth/store.go:339,367`; `authnErrIs` has it as a disjunct of its own). -/
def authErrVarIs (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ ∃ (g : GoString) (e : GoInterfaceOk),
    ⌜g ∈ authErrVarNames ∧ errLeaf e⌝ ∗
    globalAddr g ↦□ GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝)

instance authErrVarIs_persistent (err : GoInterface) :
    Persistent (authErrVarIs (GF := GF) err) := by
  unfold authErrVarIs; infer_instance

/-- **`nil` or any of the auth package's error variables, `ErrAuthNotEnabled` included** (persistent;
#84 part 2 (A)): `authErrVarIs` before it excluded `ErrAuthNotEnabled`; what the lemmas that tell the
auth package's errors from others' (by their message cells) are stated over, so that they also cover
`Authenticate`'s `ErrAuthNotEnabled`. -/
def authErrVarAnyIs (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ ∃ (g : GoString) (e : GoInterfaceOk),
    ⌜g ∈ (go_etcd_io.etcd.server.v3.auth.authErrMsgs).map Prod.fst ∧ errLeaf e⌝ ∗
    globalAddr g ↦□ GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝)

instance authErrVarAnyIs_persistent (err : GoInterface) :
    Persistent (authErrVarAnyIs (GF := GF) err) := by
  unfold authErrVarAnyIs; infer_instance

theorem authErrVarAnyIs_of_authErrVarIs (err : GoInterface) :
    authErrVarIs (GF := GF) err ⊢ authErrVarAnyIs err := by
  iunfold authErrVarIs
  iunfold authErrVarAnyIs
  iintro #H
  icases H with (%Hn | ⟨%g, %e, %Hg, #Hge, %He⟩)
  · ileft; ipureintro; exact Hn
  iright; iexists g, e; iframe Hge; ipureintro
  exact ⟨⟨(mem_authErrVarNames.1 Hg.1).1, Hg.2⟩, He⟩

/-- **An auth check's error** (persistent; E3i): one `errors.Is` can take (`applyErrIs`) and `nil` or
one of the auth package's error variables (`authErrVarIs`). -/
def authApplyErrIs (err : GoInterface) : IProp GF :=
  iprop(applyErrIs err ∗ authErrVarIs err)

instance authApplyErrIs_persistent (err : GoInterface) :
    Persistent (authApplyErrIs (GF := GF) err) := by
  unfold authApplyErrIs; infer_instance

theorem authApplyErrIs_apply (err : GoInterface) :
    authApplyErrIs (GF := GF) err ⊢ applyErrIs err := by
  iunfold authApplyErrIs; iintro ⟨#H, -⟩; iexact H

theorem authApplyErrIs_nil : ⊢ authApplyErrIs (GF := GF) GoInterface.nil := by
  iunfold authApplyErrIs
  isplitl
  · iapply applyErrIs_nil
  iunfold authErrVarIs; ileft; ipureintro; rfl

end errIsIProp

end EtcdGrove

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- `github.com/Masterminds/semver/v3`: `server/v3/lease/Base.lean` (2026-10-13)

-- `pkg/v3/wait` (the `Wait` interface; with bodies since the request path, 2026-10-12: its
-- package has no variable the code reads)
namespace go_etcd_io.etcd.pkg.v3.wait

/-- **`closec` holds a closed channel** (D19r (D), 2026-10-18; `True` until then): the package's
`init()` (`wait_time.go`) makes `closec` and closes it; Go never writes `closec` again nor sends
on it, so an invariant keeps its channel `Closed []` (as Perennial's `context.isClosedchanInit`,
under the same namespace: no later credits needed, unlike the broadcast idiom's form). -/
def closecClosed : IProp GF :=
  iprop(∃ (ch : Loc) (γ : ChanNames), globalAddr closec ↦□ ch ∗ isChan ch γ Unit ∗
    inv _root_.Perennial.context.closedchanN (ownChan γ Unit (.Closed [])))

instance closecClosed_persistent : Persistent (closecClosed (GF := GF)) := by
  unfold closecClosed; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.wait :=
  define_is_pkg_init closecClosed
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.wait :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.pkg.v3.wait

-- `server/v3/auth`: `server/v3/auth/Base.lean` (2026-10-14, unit P2: its request side is
-- translated with bodies, and its facts are the error variables it returns)

-- `api/v3alarm` (names only: `AlarmStore`)
namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm

-- `etcdserver/api` (names only: `UpdateCapability`, passed as a value; the `Cluster` interface type,
-- whose methods name `types`, `membership` and `semver`: after their instances). (prove-ps2-cap,
-- 2026-11-23) Its fact is `capInit` (`api/CapPool.lean`): `enableMapMu`'s guard and reader slots,
-- pooled, for `IsCapabilityEnabled` (translated with its body); until then `True`.
namespace go_etcd_io.etcd.server.v3.etcdserver.api

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api :=
  define_is_pkg_init capInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.api

-- raft v3.7's `raftpb`: raft's `Base.lean` (imported above) states its instance, since stage R6
-- of the raft v3.7 retarget (2026-10-16; until then etcd's own raft dependency, types only,
-- stated here).

-- (D22 S-f, 2026-10-19: moved here from the server's `BaseApply.lean`, unchanged) `config` and
-- `snap`, which `storage` imports since `OpenSnapshotBackend` is translated, and the packages
-- `config` imports (`otelgrpc`, `transport` and its `crypto/tls`, `featuregate`, `v3discovery`)

-- grpc's `stats`: its instance is in the cache's `Base.lean` since phase 7 S1 (2026-11-21:
-- grpc imports it, for the model's `serverOptions`)

-- `net/http`'s instance: `Proof/net/http/Base.lean` (prove-http3, 2026-11-21)

-- otel's `propagation` (names only but its package variables: otelgrpc imports it for
-- `var _ propagation.TextMapCarrier = metadataSupplier{}`; prove-misc, 2026-11-20)
namespace go_opentelemetry_io.otel.propagation

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.propagation :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.propagation :=
  build_get_is_pkg_init_wf

end go_opentelemetry_io.otel.propagation

-- otel's `metric` and `metric/embedded` (types only: `MeterProvider`, the type of otelgrpc's
-- `config`'s field, which otelgrpc imports so that `config` translates; grpc-otelopt, 2026-12-04, #81)
namespace go_opentelemetry_io.otel.metric.embedded

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.metric.embedded :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.metric.embedded :=
  build_get_is_pkg_init_wf

end go_opentelemetry_io.otel.metric.embedded

namespace go_opentelemetry_io.otel.metric

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.metric :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.metric :=
  build_get_is_pkg_init_wf

end go_opentelemetry_io.otel.metric

namespace go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc :=
  build_get_is_pkg_init_wf

end go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc

-- `crypto/tls` (names only: the types `transport.TLSInfo`'s fields name; unit N4, 2026-10-17): its
-- instance is in `Proof/crypto/tls/PkgInit.lean` (L1, 2026-11-24)

namespace go_etcd_io.etcd.client.pkg.v3.transport

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.client.pkg.v3.transport

-- `featuregate`'s instance: `Proof/go_etcd_io/etcd/pkg/v3/featuregate/PkgInit.lean` (featuregate-3,
-- 2026-11-23: its fact, `featuregateInit`, is no longer `True`)

namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

namespace go_etcd_io.etcd.server.v3.config

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.config

namespace go_etcd_io.etcd.server.v3.etcdserver.api.snap

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.api.snap

-- `server/v3/storage` (names only: `Quota`, `BackendQuota`; with bodies: the hooks and, D22 S-f,
-- `OpenSnapshotBackend`, and, wal-link L2, the WAL storage of `storage.go`)
namespace go_etcd_io.etcd.server.v3.storage

/-- The storage package's facts (#89 step 9, 2026-12-10; `True` until then): what `NewBackendQuota`
(`quota.go:75-124`) reads of the package variables of `quota.go`, which only the initializer writes:
the gauge `quotaBackendBytes`, read-only, a fixed interface value whose `Set` returns
(`prometheus.NewGauge`, `metric.gaugeSetSpec`); the strings `DefaultQuotaSize` and `maxQuotaSize`,
read-only (`humanize.Bytes` of the constant quotas; their logs only print them); and
`quotaLogOnce`, the zero `sync.Once` the initializer allocates, a `Once` whose action needs and
gives nothing (`NewBackendQuota`'s log lines). -/
abbrev quotaInit : IProp GF :=
  iprop((∃ g : GoInterfaceOk, globalAddr quotaBackendBytes ↦□ GoInterface.ok g ∗
      EtcdGrove.prometheus.metric.gaugeSetSpec g) ∗
    (∃ s : GoString, globalAddr DefaultQuotaSize ↦□ s) ∗
    (∃ s : GoString, globalAddr maxQuotaSize ↦□ s) ∗
    sync.isOnce (globalAddr quotaLogOnce) iprop(True) iprop(True))

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage :=
  define_is_pkg_init quotaInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.storage

namespace go_etcd_io.etcd.server.v3.etcdserver.apply

/-- **`ErrNoSpace` holds an error other than every auth error variable's** (persistent; the auth
plan's E3i, 2026-10-27): from the variables' message cells (`auth.authErrMsgs`). What makes
`applyEntryNormal`'s `errors.Is(ar.Err, ErrNoSpace)` false for an entry the auth layer refuses. -/
def authErrsApart : IProp GF :=
  iprop(□ ∀ g : GoString, ⌜g ∈ (go_etcd_io.etcd.server.v3.auth.authErrMsgs).map Prod.fst⌝ -∗
    EtcdGrove.errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace g)

instance authErrsApart_persistent : Persistent (authErrsApart (GF := GF)) := by
  unfold authErrsApart; infer_instance

/-- **The error variables the applier returns, or compares its result's error with, hold
`errors.New` errors** (`EtcdGrove.errVarLeaf`: leaves of an error tree, pointer errors): its own
wrappers' `ErrCorrupt` and `ErrNoSpace` (`etcdserver/errors`), the txn package's checks'
`ErrKeyNotFound` (`etcdserver/errors`) and `lease.ErrLeaseNotFound`, mvcc's `ErrFutureRev` and
`ErrCompacted` (the range check's; `ErrCompacted` the target of `dispatch`'s `errors.Is`). An
assumption about the initialization of those packages (each `var X = errors.New(...)`), stated
here rather than in their packages' facts (which state each a fixed non-nil error, and which
their proofs destructure by position), as the txn package states its foreign errors; what
`apply.Apply`'s result needs to be one `errors.Is` can take (`applyErrIs`). -/
abbrev applyErrVars : IProp GF :=
  iprop(EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ∗
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ∗
    -- D19k: `ErrNoSpace` holds an error other than the backend's (from the message cells), what
    -- makes `applyEntryNormal`'s `errors.Is(ar.Err, ErrNoSpace)` false at the start's chain
    EtcdGrove.errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace
      go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ∗
    EtcdGrove.errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace
      go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ∗
    EtcdGrove.errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace
      go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ∗
    EtcdGrove.errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace
      go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ∗
    -- (the auth plan's E3i, 2026-10-27) and from the auth package's error variables
    authErrsApart ∗
    -- (lease-grant amendment (E), 2026-11-03) and from the lessor's errors a grant answers
    EtcdGrove.errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace
      go_etcd_io.etcd.server.v3.lease.ErrLeaseExists ∗
    EtcdGrove.errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace
      go_etcd_io.etcd.server.v3.lease.ErrLeaseTTLTooLarge ∗
    -- (lease timing S5 stage B, 2026-12-07) `lease.ErrNotPrimary`, `dispatch`'s claim check's answer
    EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.lease.ErrNotPrimary ∗
    EtcdGrove.errVarApart go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace
      go_etcd_io.etcd.server.v3.lease.ErrNotPrimary)

/-- The apply package's facts: its gauge `alarms` holds a fixed `*prometheus.GaugeVec` (whose
`WithLabelValues` is the trust boundary, `Spec/github_com/prometheus/client_golang/prometheus/
GaugeVec__WithLabelValues.lean`) with its label names (D19l (iii)), `etcdserver/errors.ErrCorrupt` a fixed non-nil error, and the
error variables it returns `errors.New` errors (`applyErrVars`). -/
abbrev applyInit : IProp GF :=
  iprop((∃ gv : Loc, globalAddr alarms ↦□ gv ∗
      ⌜EtcdGrove.prometheus.gaugeVecOk (GF := GF) gv [go!"server_id", go!"alarm_type"]⌝) ∗
    (∃ e : GoInterfaceOk,
      globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt ↦□ GoInterface.ok e) ∗
    applyErrVars)

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply :=
  define_is_pkg_init applyInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.apply

end init

namespace EtcdGrove

section errVars
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [_root_.Perennial.errors.Assumptions]

/-- `ErrCorrupt`'s error, one `errors.Is` can take (`applyErrVars`). -/
theorem applyErrVars_corrupt :
    go_etcd_io.etcd.server.v3.etcdserver.apply.applyErrVars (GF := GF) ⊢
      ∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt ↦□
        GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) := by
  iintro ⟨H, -⟩
  iapply errVarLeaf_get $$ H

/-- `ErrNoSpace`'s error, one `errors.Is` can take (`applyErrVars`). -/
theorem applyErrVars_noSpace :
    go_etcd_io.etcd.server.v3.etcdserver.apply.applyErrVars (GF := GF) ⊢
      ∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace ↦□
        GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) := by
  iintro ⟨-, H, -⟩
  iapply errVarLeaf_get $$ H

end errVars

end EtcdGrove

end Perennial
