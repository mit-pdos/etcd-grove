/-
`s.leasePrimaryLoop()` (`Start`'s goroutine): every `δ/2` and on a kick, until `s.stopping`, a
confirmation of the own claim (`confirmLeaseClaim`) or, at a leader whose lessor is demoted, a claim
(`claimLeasePrimary`).
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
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

/-- **`s.leasePrimaryLoop()`** (attached by `Start`), at the proposer's and the reader's views (the
lease-primary fields, `s.stopping`, the configuration's tick fields and `D`'s, at a value whose `δ/2` is
positive, `srvLeaseClaimInv`'s `leaseExtOk`), the leader check's fields (`isLeader`), with a reader slot
of the read loop's lock (`confirmLeaseClaim`) and what `claimLeasePrimary` takes, and the levels from 1
of the goroutine's thread token (`GoAttach`'s): it returns them once `s.stopping` is closed. -/
abbrev EtcdServer.leasePrimaryLoop.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvMemberIDAddr s ↦□ id ∗ leadCell (srvLeadAddr s) ρ.raft.raft.cl id ∗
      srvReadReader s γr ∗ srvLeadTimeReader s ∗ E.RD ∗ □ (|==> idCred ρ.ids 1) ∗ srvLgReader s ∗
      threadTokFrom 1 }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leasePrimaryLoop")) (Val #()))
  {{ RET #(); srvReadReader s γr ∗ srvLeadTimeReader s ∗ E.RD ∗ srvLgReader s ∗ threadTokFrom 1 }}

end spec

end EtcdGrove
end Perennial
