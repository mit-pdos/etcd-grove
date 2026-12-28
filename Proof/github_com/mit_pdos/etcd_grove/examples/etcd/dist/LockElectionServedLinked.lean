/-
The lock and election services beside the member's whole table (`LockElectionServices.lean`), at what the ghost step of the served member
gives (`servesOff_maintenanceOn`: `registrationAt` and `grpcServes`): what `embed`'s `serve` needs after `RegisterElectionServer` and
`RegisterLockServer`, for the table with the Maintenance and Snapshot entries. (real start-up P11, 2026-12-25; lean-first, no Rocq counterpart)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LockElectionServices
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotLinked

@[expose] public section

set_option synthInstance.maxSize 4096

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net backend.SnapshotPipe
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [clientSem : go_etcd_io.etcd.client.v3.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The table with the Snapshot entry has no entry for the two services. -/
theorem withSnapshot_lockElection (Γ : DistView) (wl : Option KVWl) (mid : w64) (H : w64 → w64 → w32 → IProp GF)
    (fl : Nat → IProp GF) (accept : backend.Data → Nat → Prop) (digest : List w8 → List w8) (e l : GoInterface)
    (x : GoString × GoFunc × GoInterface)
    (h : x ∈ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l) ++
      (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l)) :
    withSnapshot (etcdSvcMaintW (GF := GF) Γ wl mid H fl) accept digest x.1 = none := by
  have h0 := etcdSvcMaintW_lockElection (GF := GF) Γ wl mid H fl e l x h
  have := lockElection_names e l x h
  revert this h0
  generalize x.1 = n
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro h0 hn
  unfold withSnapshot
  rw [h0]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- **The member's server with the two services registered**: the full names are distinct (`grpcSrvNodup`), and it serves the same table. -/
theorem registrationAt_lockElection (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (wl : Option KVWl) (c : GrpcSrvCfg GF) (Svc : GrpcSvc GF) (e l : GoInterface)
    (hn : ∀ x ∈ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l) ++
      (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l), Svc x.1 = none) :
    registrationAt extra s E ρ wl c ∗ grpcServes Svc c.ics c.sics c.regs c.sregs ⊢
      ⌜(((c.regs ++ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l)) ++
        (c.sregs ++ (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l))).map Prod.fst).Nodup⌝ ∗
      grpcServes Svc c.ics c.sics (c.regs ++ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l))
        (c.sregs ++ (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l)) := by
  iintro ⟨Hr, Hs⟩
  iunfold registrationAt at Hr
  icases Hr with ⟨%C, %q, %pw, %ql, %pc, %pa, %pm, %il, %im, %iu, ⟨-, -, %hregs, -⟩, -⟩
  isplitr
  · ipureintro; exact lockElection_nodup q pw ql pc pa pm e l _ _ hregs
  iapply grpcServes_lockElection_of Svc e l hn $$ Hs

end Perennial.EtcdGrove.etcd_dist
end
