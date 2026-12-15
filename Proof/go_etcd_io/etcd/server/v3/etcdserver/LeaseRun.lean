/-
The running server carries `∃ m, lease.runCfg lm m`. The lease mode agrees with the KV
names. It either excludes grants or supplies the expiry worker's revocation proof and
thread bounds. Boot gives this fact through `lease.bootCfg_run` in LeaseApi.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRunRes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__revokeExpiredLeases

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (the lease-expiry plan's X5, revision 4, 2026-11-04; Part X-a) **The open case of a
revocable-lease cluster, by name**: `run`'s expiry arm calls `revokeExpiredLeases`
(`EtcdServer.revokeExpiredLeases.spec`), whose proof waits on thread tokens by level (the plan's
P1). `run` takes it as `lease.runCfg`'s revocable conjunct instead of a callee spec, so that its
proof (a marked `sorry` once written) is in the trust base of the revocable cluster's results only
(as `srvGrantOpen`, the granting cluster's snapshot job, was of the granting ones' until the plan's
S2–S4 removed it, 2026-11-05). Sealed; `run` opens it with `srvRevokeOpen_spec`. -/
@[no_expose] def srvRevokeOpen : Prop := EtcdServer.revokeExpiredLeases.spec (GF := GF) (hG := hG)

/-- The open case's triple (`run`'s expiry arm in the revocable mode). -/
theorem srvRevokeOpen_spec :
    srvRevokeOpen (GF := GF) → EtcdServer.revokeExpiredLeases.spec (GF := GF) (hG := hG) := id

/-- (revoke-open, 2026-11-06) The open case, from a proof of the spec (`leaseexpiry`'s
`MainLinked`). -/
theorem srvRevokeOpen_intro (h : EtcdServer.revokeExpiredLeases.spec (GF := GF) (hG := hG)) :
    srvRevokeOpen (GF := GF) (hG := hG) := h
end defs

-- `lease.Mode`: `Proof/go_etcd_io/etcd/server/v3/lease/LessorBackend.lean` (2026-11-04, X2: `srvSnapRO`
-- and the rest model name it, below this module).

section runCfg
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A running member either grants no leases or processes expiry with the revocation
worker. The KV names and server agree on the mode. -/
@[no_expose] def lease.runCfg (lm : lease.Mode) (m : lease.Mode) : Prop :=
  lm = m ∧ m ≠ .mono ∧
    (m = .revocable → srvRevokeLevels (GF := GF) ∧ srvRevokeOpen (GF := GF) (hG := hG))

/-- `lease.runCfg` for a cluster that grants no lease. -/
theorem lease.runCfg_none : lease.runCfg (GF := GF) .none .none := by
  unfold lease.runCfg
  refine ⟨rfl, ?_, ?_⟩ <;> intro h <;> cases h

/-- `lease.runCfg` for a cluster that grants revocable leases: the level bound and the open case of
the expiry arm. -/
theorem lease.runCfg_revocable (hlev : srvRevokeLevels (GF := GF))
    (hrev : srvRevokeOpen (GF := GF) (hG := hG)) :
    lease.runCfg (GF := GF) .revocable .revocable := by
  unfold lease.runCfg
  refine ⟨rfl, ?_, fun _ => ⟨hlev, hrev⟩⟩
  intro h; cases h

/-- **The KV names' mode is the mode** (X7 option (iii); until then `lease.runCfg_lg`). -/
theorem lease.runCfg_lm {lm : lease.Mode} {m : lease.Mode} (h : lease.runCfg (GF := GF) lm m) :
    lm = m := h.1

theorem lease.runCfg_ne_mono {lm m : lease.Mode} (h : lease.runCfg (GF := GF) lm m) :
    m ≠ .mono := h.2.1

/-- **What `run`'s expiry arm takes from `lease.runCfg` in the revocable mode**: the level bound
(`srvRevokeLevels`) and the open case (`srvRevokeOpen`, opened by `srvRevokeOpen_spec`). -/
theorem lease.runCfg_revoke {lm : lease.Mode} (h : lease.runCfg (GF := GF) lm .revocable) :
    srvRevokeLevels (GF := GF) ∧ srvRevokeOpen (GF := GF) (hG := hG) := h.2.2 rfl

end runCfg

end EtcdGrove
end Perennial
