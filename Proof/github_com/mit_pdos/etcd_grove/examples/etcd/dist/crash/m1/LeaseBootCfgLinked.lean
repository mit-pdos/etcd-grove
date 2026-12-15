/- Lease configuration at both first start and restart. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.ClusterStartCC
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart

/-- The cluster grants this member's prefix whenever its mode is revocable.
Keep this fact when projecting the rest of `ClusterOk` into `memberClOk`. -/
theorem ClusterOk.member_grant_prefix [GooseExts] {c : ClusterNames} {d : Deployment}
    {ps : List w64} {boot : List LogEntry} {lm : lease.Mode} {cret : Nat} {au : Bool} {i : Nat} {m : Member}
    (h : ClusterOk c ps boot lm cret d.ids au) (hm : d.members[i]? = some m) :
    c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlm, -, -, hpfx, -⟩ := h
  intro hrev
  apply hpfx _ _ (hlm.symm.trans hrev)
  rw [memberIdD, ids_getD d i m hm]
  exact List.mem_of_getElem? (ids_getElem? d i m hm)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member's lease-mode premise**: either the cluster runs without leases (`lm = .none`, any
deployment class: nothing about the workloads is needed), or `lm` is the deployment's own mode `lmOf d` with
the workload assumption on non-expiring leases (the premise pair the etcd_safe path takes). -/
abbrev leaseModeOk (d : Deployment) (lm : lease.Mode) : Prop :=
  lm = .none ∨ (lmOf d = lm ∧ ((∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry))

/-- `leaseBootCfg_of_revoke` over `leaseModeOk`: at `.none` no premise on the deployment. -/
theorem leaseBootCfg_of_revoke_lx {d : Deployment} {lm km : lease.Mode} {au : Bool}
    (hd : d.WellFormed) (hlx : leaseModeOk d lm) (hkm : km = lm) (ha : au = d.cfg.auth)
    (hl : srvRevokeLevels (GF := GF)) (ho : srvRevokeOpen (GF := GF)) :
    lease.bootCfg (GF := GF) km lm au := by
  subst km au
  rcases hlx with hn | ⟨hlm, hexp⟩
  · subst hn
    apply lease.bootCfg_of_run lease.runCfg_none
    intro _ hm
    exact absurd hm (by decide)
  apply lease.bootCfg_of_run
  · cases lm with
    | none => exact lease.runCfg_none
    | mono => exact lease.runCfg_mono (lmOf_mono_noExpiry hexp hlm)
    | revocable => exact lease.runCfg_revocable hl ho
  · intro hon hm
    exact lmOf_auth_revocable hd hexp hon (hlm.trans hm)

/-- The workload assumption covers monotone leases and authLease. A deployment
that exercises expiry instead needs the server's expiry worker. -/
theorem leaseBootCfg_of_revoke {d : Deployment} {lm km : lease.Mode} {au : Bool}
    (hd : d.WellFormed)
    (hexp : (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (hlm : lmOf d = lm) (hkm : km = lm) (ha : au = d.cfg.auth)
    (hl : srvRevokeLevels (GF := GF)) (ho : srvRevokeOpen (GF := GF)) :
    lease.bootCfg (GF := GF) km lm au :=
  leaseBootCfg_of_revoke_lx hd (Or.inr ⟨hlm, hexp⟩) hkm ha hl ho

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- `leaseBootCfg_at` over `leaseModeOk`. -/
theorem leaseBootCfg_at_lx {d : Deployment} {lm km : lease.Mode} {au : Bool}
    (hd : d.WellFormed) (hlx : leaseModeOk d lm) (hkm : km = lm) (ha : au = d.cfg.auth)
    (ht : threadBound GF = etcdThreads) :
    lease.bootCfg (GF := GF) km lm au := by
  have hlev : srvLevels (GF := GF) := by
    unfold srvLevels
    rw [ht]
    unfold etcdThreads srvLevelK srvRevokeK
    omega
  exact leaseBootCfg_of_revoke_lx hd hlx hkm ha (srvRevokeLevels_of_srvLevels hlev)
    (srvRevokeOpen_intro EtcdServer.wp_revokeExpiredLeases)

/-- The real expiry worker and the deployment thread bound discharge the
revocation premises in every generation. -/
theorem leaseBootCfg_at {d : Deployment} {lm km : lease.Mode} {au : Bool}
    (hd : d.WellFormed)
    (hexp : (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (hlm : lmOf d = lm) (hkm : km = lm) (ha : au = d.cfg.auth)
    (ht : threadBound GF = etcdThreads) :
    lease.bootCfg (GF := GF) km lm au :=
  leaseBootCfg_at_lx hd (Or.inr ⟨hlm, hexp⟩) hkm ha ht

end

end Perennial.EtcdGrove.etcd_dist
