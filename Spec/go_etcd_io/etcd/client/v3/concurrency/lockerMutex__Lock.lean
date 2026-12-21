/-
`concurrency.lockerMutex.Lock()` (`client/v3/concurrency/mutex.go`). Lean-first (no Rocq counterpart); see
`InvMutex.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvAcquisition

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- **`lm.Lock()`** (`NewLocker`'s `sync.Locker`): `Mutex.Lock(client.Ctx())` on the wrapped
mutex `m`, for a client whose context is cancelable (`Mutex.Lock` takes one), knowing etcd has
reached `lo`: `Mutex.Lock`'s `nil` case (the lock held, or the key re-created); or, on any error
(which every client call allows), the panic `panic(err)` (`PanicV` of the error as an
`interface{}`), with the mutex in some state.

On success, `acquisition` records whether the initial transaction created the session key
or reused one already present. -/
abbrev lockerMutex.Lock.spec : Prop :=
  ∀ (lm m s : Loc) (γ : SessionNames) (client : Loc) (id : w64) (pfx : GoString) (st : MutexSt)
    (cctx : GoInterfaceOk) (ccs : context.ContextDesc (IProp GF)) (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗ (structFieldRef lockerMutex go!"Mutex" lm ↦ m ∗ isMutex m s γ client id pfx ∗ mutexState m st ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" client ↦□ GoInterface.ok cctx ∗
      context.isContext cctx ccs ∗ metadata.outgoingCtxOkC cctx ∗ context.isCancelCtxCtx cctx ccs ∗ etcdReached lo) }}
    (App (Val (lm @!! go.GoType.PointerType lockerMutex.ty @!! go!"Lock")) (Val #()))
  {{ (r : val), RET r; levelTok 0 ∗ (structFieldRef lockerMutex go!"Mutex" lm ↦ m ∗
      ((⌜r = #()⌝ ∗ ∃ (key : GoString) (rev R : w64) (hdr : Loc),
        mutexState m ⟨key, rev, hdr⟩ ∗ hdrRevAt hdr R ∗ etcdReached R ∗
        (lockedAt pfx key rev R ∨ keyRecreated pfx key rev R) ∗
        (∃ (resp : Loc) (fresh : Bool), acquisition pfx key id rev resp fresh) ∗
        ⌜pfx <+: key ∧ sint.Z lo ≤ sint.Z R ∧ 0 < sint.Z rev ∧ sint.Z rev ≤ sint.Z R⌝) ∨
      (∃ err : GoInterface, ⌜err ≠ GoInterface.nil ∧ r = PanicV #err⌝ ∗
        ∃ st' : MutexSt, mutexState m st'))) }}

end spec

end concurrency
end EtcdGrove
end Perennial
