/-
`(*lessor).Promote` (`server/lease/lessor.go`; proved over its body since prove-ps2-promote,
2026-11-21). Lean-first (no Rocq counterpart); see `Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTime
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `le.Promote(extend)` (write-locked): makes the lessor primary (a fresh `demotec`), refreshes
every lease's expiry, registers it with the expiry notifier and schedules its checkpoint, and
spreads out the expiries of piled-up leases (float arithmetic, a float-to-integer conversion,
`sort.Sort` of the leases by `Remaining()`, which read-locks each lease's `expiryMu`); it touches
only the lessor's memory under its lock. It indexes the sorted leases' first only when there are
at least `leaseRevokeRate` of them, which `lessorCfg` makes positive (audit B4b, 2026-10-18: a
negative rate with no lease panics; until then the configuration's rate was unconstrained). Its
checkpoint scheduling logs (`scheduleCheckpointIfNeeded`'s `le.lg.Debug`, under `le.lg != nil`)
through `lessorCfg`'s logger, nil or a zap logger (`zapLoggerOk`; 2026-11-10, the user's decision
of 2026-11-07, sweep B3-2: until then unconstrained, and a zero `&zap.Logger{}` panicked here).
(prove-ps2-lease, 2026-11-21) Its `le.demotec = make(chan struct{})` (`lessor.go:534`, under the write
lock) keeps `demotec`'s ghost state (`lessorExtra`'s `demoteTie`, InvLessor.lean): the fresh channel
is idle and owned (`chan.wp_make1`); a fresh token `γt` and `onceChanInv` at `.Idle` are
allocated, and around the store (one atomic step) the invariant `demoteOuter` is opened, the ghost
variable (half the lock's, held whole under the write lock, half the invariant's) set to the new
channel, and its token put in. (lease-fix11, 2026-12-08, fork 73400ee, `notes/lease-fix11-demotec.md`)
Before it, a set old `demotec` (a previous `Promote` with no `Demote` in between) is closed
(`lessor.go:531-533`), as `Demote` closes it: its token taken out of `demoteOuter` and put into the
channel's `onceChanInv` (`demote_close`), so that a `Renew` waiting on it returns `ErrNotPrimary`.
Until then the old channel's token was dropped and the channel never closed, which left a `Renew`
waiting on it blocked until a later revocation, `Demote` or `Stop`. Ghost state only: no Go
behavior is assumed for it, and the precondition and postcondition are unchanged.
(prove-ps2-promote, 2026-11-21; ledger 2026-11-21, "the lessor's `Promote` lacks the resources its
sort's `Remaining()` takes") With `leaseRevokeRate` or more leases it sorts them
(`leasesByExpiry`, whose `Less` calls `Remaining()`) and calls `Remaining()` on each, each a read
lock of the lease's `expiryMu`, a reader slot borrowed from the lease's leveled pool: so, as
`Leases`, it takes the level-0 token (`levelTok lessorLvl`, given back), at most `2^30 - 1` live
threads, and `receiptBound GF ≤ 2^62` (the sort takes at most `2^62` elements; the lease map is
smaller than the receipts' bound). Until then the axiom took neither.
(Lease stage B, #90 ruling 1 (a), ledger 2026-12-08) It takes the apply thread's half of the lessor's epoch
(`epochHalf γl ε`) and gives it back at `ε + 1`: a promotion starts a fresh epoch (`lessorTimeMu_bump`, under the
write lock), in which its `.promote` history entries go. Ghost state only.
(Lease stage B step 4, #90 r7 option (P1), coordinator-E #84 7532176176, ledger 2026-12-08) And the payload of
those entries (`notes/lease-stage-b.md` §2.1): `Wp γl id (ε + 1)` of every lease it extends, persistent. Stated of
every id (`∀ id`), as the server's `Wp` is trivial (`srvWPins`); §2.1's live-list form (`leaseLiveList γl L ∗
[∗list] id ∈ L, □ Wp γl id n`) replaces it when the server's `Wp` gets content.
(Lease stage B step 4, #90 r21, ledger 2026-12-09) The extension is not negative (`0 ≤ d`; the server passes
`LeasePromoteExtensionOrDefault()`, positive): each refresh's new expiry is then never the zero `Time`
(`Lease.refresh.spec`'s r20 post), which the primacy conjunct of the lessor's time share needs at the epoch's end.
(#90 r41, ledger 2026-12-09 r41) And at most `promoteDMax` (the server's `config.leaseD_range` under `leaseExtOk`),
with `receiptBound GF ≤ 2 ^ 48` (the server's; until then `2 ^ 62`), and (through `lessorCfg`) a revoke rate in
`[995, 1333333333]`: the floor class (`xClass`) and the piled refreshes' no-overflow bound
(`promote_no_overflow_piled`: fewer than `2^42` leases, a target of at least 746).
(#90 r46, the coordinator's option (i), ledger 2026-12-09 r46) The new epoch is a ghost argument `n > ε`, not `ε + 1`:
the server passes its claim number, so that the lessor's epochs are the claims (`notes/lease-stage-b.md` §1.2).
(S5 step 5b of the promise ghost, #90, approved by coordinator-E #84 7584980576, ledger 2026-12-10 pg7) `Wp` only of
the live leases: a share of the owner's live set `L` (`leaseLiveList`, given back), against which every lease in the
lessor's map is in `L`, and `Wp` of each id of `L`; until then `Wp` of every id (`∀ id`), which no real `Wp` gives.
(S7c of the promise ghost, #90, design `notes/lease-promise-ghost-s78.md` §1.2, coordinator-E #84 7597332174, rulings
#84 7602833783 (1) and 7603320159; ledger 2026-12-11 pg41, pg42) A bound `X` real time has reached at the call
(`reachedBy X`) or a non-positive one, and the new epoch's start recorded at or after it (`epochRec`, `X ≤ τs`), under
the class the lessor's floor facts are proved in (S3, and the lessor's no-expiry bit false, `lessorNx γl false`; nx,
D1: until 2026-12-11 `xS3 ∧ ¬ leasesNoExpiry`): the start is a reading made after the
call began. Until then the post gave no record.
(#90 pg86, W4; coordinator-E #84 7616100597, ledger pg86) And the caller's start pin's fact of the new epoch from its
start's record at or after `X` (`lessorWs`, through the pin `NewLessor` fixed): `Promote` records it with the start,
under the write lock (`promote_finishQ`, `promote_finish0`), so every started epoch carries it (`epochRec_ws`). (#90 pg91, ledger pg90 U3) The pin's fact is asked at the epoch's
`D`, `d` (the value `Promote` records), so that the caller can record it. -/
abbrev lease.lessor.Promote.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (d : _root_.Perennial.time.Duration) (ε n : Nat) (q : Qp) (L : List w64) (X : Rat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lessorInv lp γl ∗
      lessorCfg lp ∗ levelTok lessorLvl ∗ epochHalf γl ε ∗ ⌜ε < n⌝ ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      ⌜receiptBound GF ≤ 2 ^ 48⌝ ∗ ⌜0 ≤ sint.Z d⌝ ∗ ⌜sint.Z d ≤ promoteDMax⌝ ∗ leaseLiveList γl q L ∗
      ([∗list] id ∈ L, □ lessorWp γl id n) ∗ (reachedBy X ∨ ⌜X ≤ 0⌝) ∗
      □ (∀ τs : Rat, ∀ ms : Int, epochRec γl n τs ms (sint.Z d) -∗ ⌜X ≤ τs⌝ -∗ lessorWs γl n) }}
    (App (Val (lp @!! go.GoType.PointerType lessor.ty @!! go!"Promote")) (Val #d))
  {{ RET #(); levelTok lessorLvl ∗ epochHalf γl n ∗ leaseLiveList γl q L ∗
      (⌜xS3⌝ -∗ lessorNx γl false -∗ ∃ (τs : Rat) (ms D : Int), epochRec γl n τs ms D ∗ ⌜X ≤ τs⌝) }}

end spec

end EtcdGrove
end Perennial
