/-
`s.claimLeasePrimary()`: a `LeasePrimary` request naming this member proposed (`raftRequest`) at a
`ReqTimeout` child of `s.ctx`, a warning logged on an error.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.claimLeasePrimary()`** (`leasePrimaryLoop`), at the proposer's and the reader's views (`s.ctx`,
the member id, the logger), with what `raftRequest` takes (a reader slot of `leadTimeMu`, the auth
store's reader resource, an id credential) and a reader slot of the logger's lock. A nonzero
member has observed itself elected before proposing this claim. -/
abbrev EtcdServer.claimLeasePrimary.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
      srvMemberIDAddr s ↦□ id ∗ □ (⌜id ≠ W64 0⌝ -∗ enteredByCluster ρ.raft.raft.cl id) ∗
      srvLeadTimeReader s ∗ E.RD ∗
      □ (|==> idCred ρ.ids 1) ∗ srvLgReader s }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"claimLeasePrimary")) (Val #()))
  {{ RET #(); srvLeadTimeReader s ∗ E.RD ∗ srvLgReader s }}

end spec

end EtcdGrove
end Perennial
