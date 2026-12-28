/-
`apply.checkLeasePutsKeys` (auth.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`checkLeasePutsKeys(as, ai, l)`**: `nil` for an admin (`IsAdminPermitted`); else `IsPutPermitted` of each of the lease's keys (`l.Keys()`): the first error, or `nil`; the `AuthInfo` kept, nothing written. By the lease owner, its resource opened at `l`, the lease of `id` (`lease.leaseOwnOpen`, which the owner's `Lookup(id)` gives), lent and given back: a `nil` answer gives the lease's class at the owner's item map `I` (an admin, or every key `I` attaches to `id` writable: `leaseKeysClass`). -/
abbrev apply.checkLeasePutsKeys.spec : Prop :=
  ∀ (st : GoInterface) (γ : mvcc.api.MvccName) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RD : IProp GF) (on : auth.AuthMode) (RW : IProp GF)
    (ai : Loc) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (dq : DFrac) (l : Loc) (id : w64)
    (γl : GName) (L : List w64) (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (w : Option lease.LWin),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.isAuthStore st Pk f BT RD on RW ∗ ai ↦{dq} info ∗ lease.leaseOwnOpenW γl L I id l w ∗ RD }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.checkLeasePutsKeys))
      (Val #st)) (Val #ai)) (Val #l))
  {{ (err : GoInterface), RET #err; ai ↦{dq} info ∗ RD ∗ lease.leaseOwnOpenW γl L I id l w ∗
      apply.authChkErrIs on err ∗ ⌜on.isOn = false → err = GoInterface.nil⌝ ∗
      (∀ _ : err = GoInterface.nil, apply.leaseKeysClass on info I id) }}

end spec

end EtcdGrove
end Perennial
