/-
`s.ApplyLeasePrimary(member)` (`apply.LeasePrimaryApplier`): under the batch transaction's lock, the
previous claim read (`schema.UnsafeReadLeasePrimaryClaim`, any bytes) and the next claim, its number plus one,
persisted in the backend; `leaseClaimLatest` set, and the lessor promoted (own claim) or demoted. (2026-12-07,
ledger 2026-12-07) Its pre holds the batch lock's contract and tokens, as `applyConfChange`'s.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `7da211ad` (lease-fix3); the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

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

/-- **`s.ApplyLeasePrimary(member)`**, the apply thread (`isServer`, its view of the server, which holds the
claim fields and its backend's contract, `srvBeHooked`), with the wake-up channel (`srvLeaseConfInv`), a reader slot
of `bemu` (`s.Backend()`) with the apply thread's share of the current backend's ghost variable `E.γbe` at `d`'s key
(which ties `s.Backend()`'s backend to `d`) and the thread's token (the lessor's `Promote`); and (ledger 2026-12-07)
what its write under the batch lock takes, as `applyConfChange`'s: the environment's backend `d` (`E.BkTie`), its
frozen post-lock hook, a write-back token and the reader token of `d`, and the critical-section contract at `d`'s
batch-lock invariant. It takes the lock (`Post`), reads the previous claim's number `prev` and puts the claim
`(prev + 1, member)` into `Meta` (`schema.UnsafeUpdateLeasePrimaryClaim`) and unlocks; it returns the slot, the
share, the token and the reader token. -/
abbrev EtcdServer.ApplyLeasePrimary.spec : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (member : w64) (d : mvcc.KBReal) (dq : DFrac) (Pre Q Post : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServer s γ ci TM E ρ γr ∗
      srvLeaseConfInv s ∗ srvBemuReaderAt s E.γbe E.γlv ∗ threadTok ∗
      E.BkTie d ∗ dghostVar E.γbe dq (bkKey d) ∗ backend.plHookRO d.γB E.f ∗ apply.bkWT d ∗ apply.bkRT d ∗
      srvApi.csContractA (E.Pk d) E.f Pre Q Post }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ApplyLeasePrimary")) (Val #member))
  {{ RET #(); Post ∗ srvBemuReaderAt s E.γbe E.γlv ∗ threadTok ∗ dghostVar E.γbe dq (bkKey d) ∗
      apply.bkRT d }}

end spec

end EtcdGrove
end Perennial
