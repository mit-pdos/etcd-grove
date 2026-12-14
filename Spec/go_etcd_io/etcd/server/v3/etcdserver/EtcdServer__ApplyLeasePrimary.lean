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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnDefs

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

/-- **`s.ApplyLeasePrimary(member)`**, the apply thread (lease timing S5 stage B, the claim tie's ghost, ledger
2026-12-07: what `dispatch` lends the `LeasePrimaryApplier`, `apply.lpOk`): the server's current backend with its
hooks (`srvBeHooked` at the installed `PrW` and a data family `TMs` with the claim write's law `tmClaimLaw` under `□ R`, its post-lock hook `E.f` not nil), its lease-primary facts (`srvLeaseFacts`: the claim fields
at the claim ghost `E.γcl`, the wake-up channel, the lessor, the member id), the apply thread's half of the claim
ghost at `c`, a reader slot of `bemu` (`s.Backend()`) with a share of the current backend's ghost variable `E.γbe` at
`d`'s key (which ties `s.Backend()`'s backend to `d`) and the thread's token (the lessor's `Promote`); and (ledger
2026-12-07) what its write under the batch lock takes, as `applyConfChange`'s: the environment's backend `d`
(`E.BkTie`), its frozen post-lock hook, a write-back token and the reader token of `d`, and the critical-section
contract at `d`'s batch-lock invariant. It takes the lock (`Post`), reads the previous claim's number `prev` (`c`,
the claim key's tie) and puts the claim `(prev + 1, member)` into `Meta` (`schema.UnsafeUpdateLeasePrimaryClaim`),
unlocks and makes `leaseClaimLatest` the claim `c + 1`, the half with it; it returns the slot, the share, the token
and the reader token. (G1(a) part 2, ledger 2026-12-08) The put of the claim key, an open-value key of the backend,
takes the client's half of its flag (`E.γok`, the backend's `okOwn`) and gives it back (raised). (Lease timing stage
B step 4, #84 7519754546, ledger 2026-12-08) The apply thread's share of `γck` is `⅜`; (2026-12-14, coordinator-E #84
7703922381) the contract is the lease-primary write's (`apply.cPreLP`): after the hook, its accessor (`apply.lpCl`)
lends the hook keys and the other `⅝` of `γck` under the lock, the put moves all of `γck` to the new claim, and the
close, given the thread's `⅜` back, ends the critical section after the put. (Lease stage B, #90
ruling 1, ledger 2026-12-08) And the apply thread's half of the lessor's epoch (`srvLessorEpoch`), which the
promotion moves and gives back; (#90 r47, ledger 2026-12-09 r47) at the claim (`c`, then `c + 1`), which bounds the
epoch, the new claim not wrapping (the caller's, from the applied index), so the promotion raises the epoch to exactly
the new claim. (S5 step 5b of the promise ghost, #90, ledger 2026-12-10 pg16; `notes/lease-promise-ghost-s6.md` §3.4's
live-list part) With a share `q` of the lessor owner's live set `L` (`lease.leaseLiveList` at the store's lessor name),
which the promotion lends to `Promote`, given back. (#90 S7b, pg34, coordinator-E #84 7600057239, 7600276006) With an
applied index's invariant over `E` (`srvAppliedInvM`), whose T3′ floor the new claim raises (`appliedFloor`), and the
apply thread's share of `γcl` a `¼` (the floor holds the other `¼`). (I-B; D67 step 3b, ledger 4ca16693ab7/5b4bcc60623) The contract's hook
is lent `d`'s batch-lock read (`rtHeldBL`), which `LockInsideApply` gives it and takes back. -/
abbrev EtcdServer.ApplyLeasePrimary.spec : Prop :=
  ∀ (PrW : GMap GoString backend.BktData → IProp GF)
    -- (2026-12-14, #92 7696846918) the batch lock's data family, at the claim write's law (`srvBeHookedAny`'s)
    -- (codex-1 #92 7697480445) under its persistent premise `R`, given in the pre
    -- (ledger "Amendment D1 held family, layer 2") and the hook lock's held family, any
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) (R : IProp GF), tmClaimLaw TMs R →
  ∀ (s : Loc) (γk : KVNames) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF) (γr : ReadNames) (member : w64) (d : mvcc.KBReal)
    (dq : DFrac) (c : w64) (Pre Q Post : IProp GF) (q : Qp) (L : List w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvBeHooked s γ ci cl E (PrW := PrW) (TMs := TMs) (TMh := TMh) ∗ □ R ∗
      ⌜E.f ≠ func.nil⌝ ∗ srvLeaseFacts s γk E.γcl E.lg ∗
      -- (#90 S7b, pg34, coordinator-E #84 7600057239, 7600276006) an applied index's invariant over `E`, whose
      -- floor (`appliedFloor`) holds a `¼` of `γcl`, the apply thread's share the other `¼`
      srvAppliedInvM s E γr ∗
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗
      -- (claim tie step 4, ledger 2026-12-08) the apply thread's share of the backend's claim-key ghost: its `⅜`
      -- (2026-12-14, #84 7703922381: the parked `⅛` is the writer link's claim slot's, lent by `apply.lpCl`)
      dghostVar E.γck (DFrac.own apply.claimFrac38) c ∗
      -- (G1(a) part 2, ledger 2026-12-08) the apply thread's half of the backend's open-value keys' flag
      (∃ n : Nat, monoNatAuthOwn E.γok (1 : Qp).half n) ∗ srvBemuReaderAt s E.γbe E.γlv ∗ threadTok ∗
      srvLessorEpoch s γk (mvcc.api.mvccLeases E.γ) c ∗ ⌜uint.Z c + 1 < 2 ^ 64⌝ ∗ E.BkTie d ∗ dghostVar E.γbe dq (bkKey d) ∗ backend.plHookRO d.γB E.f ∗ apply.bkWT d ∗ apply.bkWT d ∗ apply.bkRT d ∗
      -- (2026-12-14, #84 7703922381) the lease-primary write's contract: the claim put before the close
      apply.cPreLP (E.Pk d) E.f Pre Q Post (backend.rtHeldBL d.γB d.P d.be) d E.γck c ∗ lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L ∗
      -- (S5c, pg19) the claim's evidence (`E.LPEv`, the server's): its spend, its prefix, the live list in its table
      srvLPEv γk E.lg member (c + W64 1) L }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ApplyLeasePrimary")) (Val #member))
  {{ RET #(); Post ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (c + W64 1) ∗
      dghostVar E.γck (DFrac.own apply.claimFrac38) (c + W64 1) ∗ (∃ n : Nat, monoNatAuthOwn E.γok (1 : Qp).half n) ∗
      srvBemuReaderAt s E.γbe E.γlv ∗
      threadTok ∗ srvLessorEpoch s γk (mvcc.api.mvccLeases E.γ) (c + W64 1) ∗ dghostVar E.γbe dq (bkKey d) ∗ apply.bkRT d ∗
      lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L }}

end spec

end EtcdGrove
end Perennial
