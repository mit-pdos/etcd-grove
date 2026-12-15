/-
Lease resources at server startup.

`lease.bootCfg lm m on` relates the KV mode and the server mode. Both auth settings allow
revocable leases. The expiry worker obtains credentials separately when the server starts.

`lease.srvInv s E m` records the lessor's history from the empty snapshot on a first start.
`lease.srvInvAt s E m σ₀` records it from the restored snapshot on restart. The lessor
allocates its ghost name at construction.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRun

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

-- `lease.Mode`: `LeaseRun.lean` (2026-11-04, for `lease.runCfg`).

section slots
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Boot uses the same lease modes as the running server. Revocable leases
can expire in either auth mode. Start supplies the expiry worker's credentials. -/
@[no_expose] def lease.bootCfg (lm m : lease.Mode) (_on : Bool) : Prop :=
  lease.runCfg (GF := GF) lm m

theorem lease.bootCfg_none (lm : lease.Mode) (on : Bool) (hlm : lm = .none) :
    lease.bootCfg (GF := GF) lm .none on := by
  subst lm
  exact lease.runCfg_none

theorem lease.bootCfg_lm {lm m : lease.Mode} {on : Bool}
    (h : lease.bootCfg (GF := GF) lm m on) : lm = m :=
  lease.runCfg_lm h

theorem lease.bootCfg_run {lm m : lease.Mode} {on : Bool}
    (h : lease.bootCfg (GF := GF) lm m on) : lease.runCfg (GF := GF) lm m := h

theorem lease.bootCfg_of_run {lm m : lease.Mode} {on : Bool}
    (h : lease.runCfg (GF := GF) lm m) : lease.bootCfg (GF := GF) lm m on := h

/-- **The lease subsystem's part of the built server, its lessor's history starting at `σ₀`**
(sealed, persistent), of the server `s` at the apply environment `E` (whose
`(mvcc.api.mvccLeases E.γ)` is the lessor's name), the auth mode `on` (unused since auth-lease S3c,
decision C2′, 2026-11-15: until then "with auth on, its lessor finds no lease", `srvLessorNil`, which no
apply-thread proof reads since S2) and the lease mode `m`: the
peers' round tripper (`srvPeerRt`, `LeaseRenew`'s forwarding); the lessor's reader side
(`srvLessorRd`) and its reader pool (`lease.lessorRdPool`, the lease checks' `Lookup`s); (the
lease-expiry plan's X2, 2026-11-04) the lessor's mode, monotone exactly in the mode `mono`
(`NewLessor`'s `decide (m = mono)`), which turns a grant's mode-free fact into `leaseGrantedAt`
(`lease.srvInvAt_grantedAt`); the lessor's history's first snapshot `σ₀` (`lease.lessorAt … 0 σ₀`,
`lease.srvInvAt_first`). (Restart S6, CP2 review finding 2, 2026-11-13: the first snapshot a
parameter, so that a restart, whose `NewLessor` recovers the leases of the image's `lease` bucket,
states the recovered one, `NewServer.specR`; a first start's is the empty one, `lease.srvInv`.) -/
@[no_expose] def lease.srvInvAt (s : Loc) (E : apply.AEnv GF) (m : lease.Mode)
    (σ₀ : lease.LSnap) : IProp GF :=
  iprop(srvPeerRt s ∗ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗
    lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ lease.lessorModeIs (mvcc.api.mvccLeases E.γ) (decide (m = .mono)) ∗
    lease.lessorAt (mvcc.api.mvccLeases E.γ) 0 σ₀)

instance lease.srvInvAt_persistent (s : Loc) (E : apply.AEnv GF) (m : lease.Mode)
    (σ₀ : lease.LSnap) : Persistent (lease.srvInvAt s E m σ₀) := by
  unfold lease.srvInvAt; infer_instance

/-- **The lease subsystem's part of a first start's built server** (sealed, persistent): its
lessor's history starts empty (`lease.lessorAt … 0 (∅, ∅, ∅)`, `lease.srvInv_first`; the lease-expiry
plan's E3 (c), 2026-11-05), `lease.srvInvAt` at the empty snapshot (restart S6, CP2: until then the
body itself). -/
@[no_expose] def lease.srvInv (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    IProp GF :=
  lease.srvInvAt s E m (∅, ∅, ∅)

theorem lease.srvInv_at_empty (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    lease.srvInv s E m ⊢ lease.srvInvAt s E m (∅, ∅, ∅) := by
  unfold lease.srvInv; exact .rfl

instance lease.srvInv_persistent (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    Persistent (lease.srvInv s E m) := by
  unfold lease.srvInv; infer_instance

/-- **`lease.srvInvAt` from `NewServer`'s construction**: its five facts. -/
theorem lease.srvInvAt_intro (s : Loc) (E : apply.AEnv GF) (m : lease.Mode)
    (σ₀ : lease.LSnap) :
    srvPeerRt s ∗ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗
      lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ lease.lessorModeIs (mvcc.api.mvccLeases E.γ) (decide (m = .mono)) ∗
      lease.lessorAt (mvcc.api.mvccLeases E.γ) 0 σ₀ ⊢
      lease.srvInvAt s E m σ₀ := by
  unfold lease.srvInvAt; exact .rfl

/-- **`lease.srvInv` from `NewServer`'s construction**: its five facts. -/
theorem lease.srvInv_intro (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    srvPeerRt s ∗ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗
      lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ lease.lessorModeIs (mvcc.api.mvccLeases E.γ) (decide (m = .mono)) ∗
      lease.lessorAt (mvcc.api.mvccLeases E.γ) 0 (∅, ∅, ∅) ⊢
      lease.srvInv s E m := by
  unfold lease.srvInv; exact lease.srvInvAt_intro s E m _

/-- **The lessor's history starts at `σ₀`**. -/
theorem lease.srvInvAt_first (s : Loc) (E : apply.AEnv GF) (m : lease.Mode)
    (σ₀ : lease.LSnap) :
    lease.srvInvAt s E m σ₀ ⊢ lease.lessorAt (mvcc.api.mvccLeases E.γ) 0 σ₀ := by
  unfold lease.srvInvAt
  iintro ⟨-, -, -, -, #H⟩
  iexact H

/-- **The lessor's history starts empty** (the lease-expiry plan's E3 (c), 2026-11-05): its first
snapshot has no lease, no item, no TTL. -/
theorem lease.srvInv_first (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    lease.srvInv s E m ⊢ lease.lessorAt (mvcc.api.mvccLeases E.γ) 0 (∅, ∅, ∅) := by
  unfold lease.srvInv; exact lease.srvInvAt_first s E m _

/-- **What `LeaseRenew`'s forwarding takes from `lease.srvInvAt`**: the peers' round tripper. -/
theorem lease.srvInvAt_peerRt (s : Loc) (E : apply.AEnv GF) (m : lease.Mode)
    (σ₀ : lease.LSnap) : lease.srvInvAt s E m σ₀ ⊢ srvPeerRt s := by
  unfold lease.srvInvAt
  iintro ⟨#H, -⟩
  iexact H

/-- **What `LeaseRenew`'s forwarding takes from `lease.srvInv`**. -/
theorem lease.srvInv_peerRt (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    lease.srvInv s E m ⊢ srvPeerRt s := by
  unfold lease.srvInv; exact lease.srvInvAt_peerRt s E m _

/-- The local mode is fixed when the lessor opens, also on recovery. -/
theorem lease.srvInvAt_mode (s : Loc) (E : apply.AEnv GF) (m : lease.Mode)
    (σ₀ : lease.LSnap) :
    lease.srvInvAt s E m σ₀ ⊢
      lease.lessorModeIs (mvcc.api.mvccLeases E.γ) (decide (m = .mono)) := by
  unfold lease.srvInvAt
  iintro ⟨-, -, -, #Hm, -⟩
  iexact Hm

/-- **What the served lease reads take from `lease.srvInvAt`** (`raftLeaseRead_server`, through
`etcdstart.srvLeaseRd`): the lessor's reader side and its reader pool. -/
theorem lease.srvInvAt_lessorRd (s : Loc) (E : apply.AEnv GF) (m : lease.Mode)
    (σ₀ : lease.LSnap) :
    lease.srvInvAt s E m σ₀ ⊢
      srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) := by
  unfold lease.srvInvAt
  iintro ⟨-, #H1, #H2, -⟩
  iframe H1 H2

/-- **What the served lease reads take from `lease.srvInv`**. -/
theorem lease.srvInv_lessorRd (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    lease.srvInv s E m ⊢ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) := by
  unfold lease.srvInv; exact lease.srvInvAt_lessorRd s E m _

/-- (the lease-expiry plan's X2, 2026-11-04) **A grant's mode-free fact in the monotone mode**: a
lease live in the lessor's history from `i` (what the grant's reply carries, `leaseLiveFrom`) was
granted at an index `j ≥ i` of the monotone history (`leaseGrantedAt`, which every later listing
lists). What v3rpc's `lessorGrantOkLM_of_server` takes. Whatever the first snapshot. -/
theorem lease.srvInvAt_grantedAt (s : Loc) (E : apply.AEnv GF) (σ₀ : lease.LSnap)
    (i : Nat) (id : w64) (l : Loc) :
    lease.srvInvAt s E .mono σ₀ ∗ lease.leaseLiveFrom (mvcc.api.mvccLeases E.γ) i id l ⊢
      ∃ j : Nat, ⌜i ≤ j⌝ ∗ lease.leaseGrantedAt (mvcc.api.mvccLeases E.γ) j id := by
  unfold lease.srvInvAt
  rw [show decide (lease.Mode.mono = lease.Mode.mono) = true from rfl]
  iintro ⟨⟨-, -, -, #Hm, -⟩, #Hl⟩
  iapply lease.leaseGrantedAt_of_live (mvcc.api.mvccLeases E.γ) i id l
  isplitl
  · iexact Hm
  · iexact Hl

/-- `lease.srvInvAt_grantedAt` at a first start. -/
theorem lease.srvInv_grantedAt (s : Loc) (E : apply.AEnv GF) (i : Nat) (id : w64)
    (l : Loc) :
    lease.srvInv s E .mono ∗ lease.leaseLiveFrom (mvcc.api.mvccLeases E.γ) i id l ⊢
      ∃ j : Nat, ⌜i ≤ j⌝ ∗ lease.leaseGrantedAt (mvcc.api.mvccLeases E.γ) j id := by
  unfold lease.srvInv; exact lease.srvInvAt_grantedAt s E _ i id l

end slots

end EtcdGrove
end Perennial
