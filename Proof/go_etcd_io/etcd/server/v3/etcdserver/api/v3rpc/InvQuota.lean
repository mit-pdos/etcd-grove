/-
**The quota wrapper of the KV service and the server's unary interceptors** (`v3rpc/quota.go`,
`v3rpc/interceptor.go`, unit P3b): `NewQuotaKVServer(s)`
wraps the KV service (`NewKVServer(s)`) in a `*quotaKVServer`, whose `Put` (and `Txn`) first
checks the backend's quota (`quotaAlarmer.check`: `newBackendQuota(s, name).Available`, a quota of
the backend current at the check; if not, it raises the NOSPACE alarm through `s.Alarm` and
answers `ErrGRPCNoSpace`), and whose other methods are the embedded service's (promoted).
Lean-first (no Rocq counterpart).

* `quotaAlarmerAt qa s` (persistent): the `*quotaAlarmer` `qa`, read-only: its server `s` and
  its quota's name (since the fork's 8f793b820, D22g (A),
  `issues/etcd-quota-stale-backend-after-snapshot.md`: until then the quota itself, built over
  the backend current at construction, which a snapshot's install replaces and closes), the
  server's fields `newBackendQuota` reads (`s.lg`, `s.Cfg.QuotaBackendBytes`).
* `quotaRd s` (not persistent): what a check spends and gets back: the reader slots of `s.lgMu`
  and `s.bemu` (`newBackendQuota`'s `s.Logger()` and `s.Backend()`).

**Across a backend swap** (D22 S-k, `notes/decisions.md`, "D22 L1"): nothing here names a
backend or an epoch. `s.Backend()` returns some epoch's backend (`srvBeRO d`, which
`newBackendQuota` drops), `storage.NewBackendQuota` takes any backend and its `isQuota`
needs nothing of it, so a check whose `Size()` runs after `applySnapshot` swapped `s.be` and closed
the old backend is covered (Go answers with the closed backend's last size). No quota predicate
holds a `bOpen` share or any part of a backend: the old backend's `Close` (S8d's W7, `bOpen 1`)
is never blocked by a check, and `bemu`'s write side (the swap) takes the guard, not the reader
slots `quotaRd` carries.
* `quotaKVServerAt q kv s` (persistent): the `*quotaKVServer` `q`, read-only: its embedded
  `KVServer` the value `kv`, its alarmer `quotaAlarmerAt`.
* `QuotaKVServerIsKVServer`: `*quotaKVServer` implements `pb.KVServer` (a method-set fact, which
  the model leaves uninterpreted: `methodSet`; Go's type checker establishes it,
  `NewQuotaKVServer` converts a `*quotaKVServer` to `pb.KVServer`), as context's
  `ErrorStringIsError`: an assumption about the semantics.
* `learnerReqOk req` (persistent): what the unary interceptor's learner check
  (`isRPCSupportedForLearner`) reads of a request: an interface holding a pointer (or `nil`),
  and, for a `*RangeRequest`, its `Serializable` read-only.
-/
module

public import Perennial.Golang.Theory.TypeSet
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthEntry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmEntry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Proof.google_golang_org.grpc.InvGrpc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

/-- **`*quotaKVServer` implements `pb.KVServer`** (a method-set fact; see the file header). -/
class v3rpc.QuotaKVServerIsKVServer [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoLocalContext] [GoSemanticsFunctions] : Prop where
  is_kv : go.typeSetContains (go.GoType.PointerType v3rpc.quotaKVServer.ty)
    etcdserverpb.KVServer.ty = true

/-- `QuotaKVServerIsKVServer` holds, from the method sets goose emits. -/
instance v3rpc.quotaKVServerIsKVServer_inst [GooseExts] [GoGlobalContext] [GoLocalContext]
    [sem : go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] : v3rpc.QuotaKVServerIsKVServer := ⟨by go_type_set⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The `*quotaAlarmer` `qa`** (persistent; see the file header). -/
def v3rpc.quotaAlarmerAt (qa s : Loc) : IProp GF :=
  iprop(∃ (name : GoString) (lg : Loc) (qb : w64),
    structFieldRef v3rpc.quotaAlarmer go!"s" qa ↦□ s ∗
    structFieldRef v3rpc.quotaAlarmer go!"name" qa ↦□ name ∗
    srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ qb)

instance v3rpc.quotaAlarmerAt_persistent (qa s : Loc) :
    Persistent (v3rpc.quotaAlarmerAt (GF := GF) qa s) := by
  unfold v3rpc.quotaAlarmerAt; infer_instance

/-- **What a quota check spends and gets back** (see the file header). -/
def v3rpc.quotaRd (s : Loc) : IProp GF :=
  iprop(srvLgReader s ∗ srvBemuReader s)

/-- **What a failed check raises the alarm with** (persistent; #89 piece G, 2026-12-24): at any context a gRPC run hands a
handler, the server's `raftRequest` of `{Alarm: ACTIVATE NOSPACE by this member}`, over the reader slots `S` of the run, which
come back whatever the proposal answered (`check` drops the answer, `v3rpc/quota.go`). -/
def v3rpc.quotaRaiseOk (s : Loc) (S : IProp GF) : IProp GF :=
  iprop(∃ mid : w64, srvMemberIDAddr s ↦□ mid ∗
    □ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (md : GrpcMd),
      context.isContext ci cd -∗ grpcRunCtx ci -∗ metadata.ctxInMD ci md -∗
      authRaftOk s ci (irrAlarm ⟨W32 1, W32 1, mid⟩) etcdserverpb.AlarmResponse.ty S (fun _ _ => S))

instance v3rpc.quotaRaiseOk_persistent (s : Loc) (S : IProp GF) :
    Persistent (v3rpc.quotaRaiseOk (GF := GF) s S) := by
  unfold v3rpc.quotaRaiseOk; infer_instance

/-- **The check's error**: none, or `ErrGRPCNoSpace` (`etcdserver: mvcc: database space exceeded`). -/
def v3rpc.quotaErr (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ txn.errVarIs go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNoSpace err)

instance v3rpc.quotaErr_persistent (err : GoInterface) : Persistent (v3rpc.quotaErr (GF := GF) err) := by
  unfold v3rpc.quotaErr; infer_instance

/-- **A contract's caller owes the error outcome at the no-space description** (#89, 2026-12-24): what a quota check that refuses the
request spends the call's precondition on, since a client reads that description as the handler's (`handlerDescs`).
The description does NOT mean that the write was not applied, and no contract may say so: the quota applier applies the write first
and sets the error after it (`apply/quota.go:36-61`; seen in etcd for `Put` and `Txn`, `notes/axiom-review/nospace-desc.md`). -/
def v3rpc.noSpaceOk {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) : Prop :=
  ∀ (md : GrpcMd) (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF),
    Spec md m Φ Ψe ⊢ Ψe go_etcd_io.etcd.cache.v3.noSpaceDesc

/-- A contract that takes the caller's outcome at every description. -/
theorem v3rpc.noSpaceOk_md {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep) :
    v3rpc.noSpaceOk (GrpcSpec.md Spec) := by
  intro md m Φ Ψe
  iintro ⟨-, #H⟩
  iapply H

/-- **The `*quotaKVServer` `q`** over the service `kv` and the server `s` (persistent; see the
file header). -/
def v3rpc.quotaKVServerAt (q : Loc) (kv : GoInterfaceOk) (s : Loc) : IProp GF :=
  iprop(⌜q ≠ null⌝ ∗
    structFieldRef v3rpc.quotaKVServer go!"KVServer" q ↦□ GoInterface.ok kv ∗
    v3rpc.quotaAlarmerAt (structFieldRef v3rpc.quotaKVServer go!"qa" q) s)

instance v3rpc.quotaKVServerAt_persistent (q : Loc) (kv : GoInterfaceOk) (s : Loc) :
    Persistent (v3rpc.quotaKVServerAt (GF := GF) q kv s) := by
  unfold v3rpc.quotaKVServerAt; infer_instance

/-- **What the interceptors read of a request** (persistent; see the file header): the learner check a
range's `Serializable`, the log interceptor what `logUnaryRequestStats` formats (`EtcdPb.reqLogOk`;
2026-12-28). -/
def v3rpc.learnerReqOk (req : GoInterface) : IProp GF :=
  iprop(⌜req = GoInterface.nil ∨ ∃ (t : go.GoType) (l : Loc), req = interface.mkOk t #l⌝ ∗
    (∀ r : Loc, ⌜req = interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #r⌝ →
      ∃ b : Bool, structFieldRef etcdserverpb.RangeRequest go!"Serializable" r ↦□ b) ∗
    EtcdPb.reqLogOk req)

instance v3rpc.learnerReqOk_persistent (req : GoInterface) :
    Persistent (v3rpc.learnerReqOk (GF := GF) req) := by
  unfold v3rpc.learnerReqOk; infer_instance

end defs

end EtcdGrove
end Perennial
