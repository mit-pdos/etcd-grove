/-
`s.leasePromote(index)`: under `leasePrimaryMu`, the lessor's `Promote(D)` and `leaseClaimMine` to
`index`; then `kickLeasePrimary`.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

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

/-- **`s.leasePromote(index)`**, at the server's lease-primary fields and its lessor (`lessorOk`, whose
`Promote` borrows the caller's thread token): it returns the token. (Lease stage B, #90 ruling 1, ledger 2026-12-08)
With the apply thread's half of the lessor's epoch at `ε` (`lessorEpoch`), below the claim `index`, which the promotion
moves to the claim number `uint.nat index` (the post; epochs are numbered by claim, `notes/decisions.md`).
(#90 r46, the coordinator's option (i), ledger 2026-12-09 r46) To a ghost `n > ε` at least the claim `index`
(`Promote(n)`), with the lessor's reader pool: the stored claim is then tied to the lessor's epoch (`claimMineTie`).
(#90 r47, ledger 2026-12-09 r47) The ghost is the claim itself, `n = uint.nat index` (the caller keeps its epoch at most
its claim, `srvLessorEpoch`): the lessor's epoch after the promotion is the claim number.
(S5 step 5b of the promise ghost, #90, ledger 2026-12-10 pg16; `notes/lease-promise-ghost-s6.md` §3.2's live-list part)
With a share `q` of the lessor owner's live set `L` (`lease.leaseLiveList`), lent to `Promote` and given back.
(S5c of the promise ghost, #90, ledger 2026-12-10 pg19; `notes/lease-promise-ghost-s5c.md` §3.2) With the claim's
evidence (`srvLPEv`) and, in a revocable deployment, the member's spender row below the claim, which the promotion spends
(`claimSpend`): the row at the claim and the claim's promote record, owned by `γl`.
(S7c of the promise ghost, #90, design `notes/lease-promise-ghost-s78.md` §1.2, rulings #84 7602833783 and 7603320159;
ledger 2026-12-11 pg41, pg42) And, in a revocable deployment, the claim's promote record (`promoRecK`, its time `τp`)
and, in the class `xS3` at the no-expiry bit `false` (`lease.lessorNx γl false`; nx, D1, until 2026-12-11 `xS3 ∧ ¬ leasesNoExpiry`), the new epoch's start recorded at or after `τp` (`lease.epochRec`): the
promotion's start is a reading made after the record. -/
abbrev EtcdServer.leasePromote.spec : Prop :=
  ∀ {NX : Prop} (s : Loc) (γk : KVNames) (γcl : GName) (lg on : Bool) (l : GoInterface) (index : w64) (γl : GName) (ε : Nat)
    (q : Qp) (L : List w64) (mid : w64) (γa : GName) (f : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv s γcl γk γl ∗ srvLeaseConfInv γk s ∗ srvLessorAddr s ↦□ l ∗ lessorOk γk lg on l NX ∗
      threadTok ∗ lessorEpoch γk l γl ε ∗ ⌜ε < uint.nat index⌝ ∗ lease.lessorRdPool γl ∗
      -- (S5 step 5b, ledger 2026-12-10 pg16) a share of the lessor owner's live set, lent to `Promote`
      lease.leaseLiveList γl q L ∗
      -- (S5c, pg19) the claim's evidence, and in a revocable deployment the member's spender row below the claim
      srvLPEv γk lg mid index L ∗
      (⌜γk.lm = .revocable⌝ -∗ srvMemberIDAddr s ↦□ mid ∗ spRow γk mid γa f ∗ ⌜f < uint.nat index⌝) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leasePromote")) (Val #index))
  {{ RET #(); threadTok ∗ lessorEpoch γk l γl (uint.nat index) ∗ lease.leaseLiveList γl q L ∗
      (⌜γk.lm = .revocable⌝ -∗ spRow γk mid γa (uint.nat index) ∗
        uint.nat index ↪[γk.lt.eo]□ (some γl : Option GName) ∗
        ∃ τp : Rat, promoRecK γk index τp γl ∗
          (⌜lease.xS3⌝ -∗ lease.lessorNx γl false -∗
            ∃ (τs : Rat) (ms D : Int), lease.epochRec γl (uint.nat index) τs ms D ∗ ⌜τp ≤ τs⌝)) }}

end spec

end EtcdGrove
end Perennial
