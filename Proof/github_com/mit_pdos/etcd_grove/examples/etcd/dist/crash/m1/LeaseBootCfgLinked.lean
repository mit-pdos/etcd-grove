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

/-- The workload assumption covers monotone leases and authLease. A deployment
that exercises expiry instead needs the server's expiry worker. -/
theorem leaseBootCfg_of_revoke {d : Deployment} {lm km : lease.Mode} {au : Bool}
    (hd : d.WellFormed)
    (hexp : (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (hlm : lmOf d = lm) (hkm : km = lm) (ha : au = d.cfg.auth)
    (hl : srvRevokeLevels (GF := GF)) (ho : srvRevokeOpen (GF := GF)) :
    lease.bootCfg (GF := GF) km lm au := by
  subst km au
  apply lease.bootCfg_of_run
  · cases lm with
    | none => exact lease.runCfg_none
    | mono => exact lease.runCfg_mono (lmOf_mono_noExpiry hexp hlm)
    | revocable => exact lease.runCfg_revocable hl ho
  · intro hon hm
    exact lmOf_auth_revocable hd hexp hon (hlm.trans hm)

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- The real expiry worker and the deployment thread bound discharge the
revocation premises in every generation. -/
theorem leaseBootCfg_at {d : Deployment} {lm km : lease.Mode} {au : Bool}
    (hd : d.WellFormed)
    (hexp : (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (hlm : lmOf d = lm) (hkm : km = lm) (ha : au = d.cfg.auth)
    (ht : threadBound GF = etcdThreads) :
    lease.bootCfg (GF := GF) km lm au := by
  have hlev : srvLevels (GF := GF) := by
    unfold srvLevels
    rw [ht]
    unfold etcdThreads srvLevelK srvRevokeK
    omega
  exact leaseBootCfg_of_revoke hd hexp hlm hkm ha (srvRevokeLevels_of_srvLevels hlev)
    (srvRevokeOpen_intro EtcdServer.wp_revokeExpiredLeases)

end

end Perennial.EtcdGrove.etcd_dist
