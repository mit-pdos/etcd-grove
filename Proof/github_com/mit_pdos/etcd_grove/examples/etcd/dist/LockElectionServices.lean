/-
**The lock and election services beside etcd's own** (real start-up P10, 2026-12-25): `embed.serve` registers them on the
grpc server `v3rpc.Server` returns (`v3electionpb.RegisterElectionServer`, `v3lockpb.RegisterLockServer`), before it
serves. The deployment's service table (`etcdSvcW`) names none of their methods, so the right to serve what
`v3rpc.Server` registered is the right to serve all of it (`grpcServes_lockElection`), with nothing to prove of the
seven handlers and with etcd's own entries unchanged; the full names stay distinct (`lockElection_nodup`).

What this leaves out: no program of the deployment can call the lock or election services (a call is only provable at
a name of the table), and nothing is claimed of a client outside the deployment that does. To give a program these
services, the table gets their entries, and the handlers' run contracts (`lockServer.Lock.spec` and the others) need
the in-process client as `lockClientOk`, which `v3client.New.spec` does not give. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintService
public import Proof.google_golang_org.grpc.RegisterMore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.Registered
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.Registered

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section pure
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- `v3rpc.Server` has registered neither service: the premises of `RegisterElectionServer.spec` and, after it,
`RegisterLockServer.spec`, on its result. -/
theorem lockElection_newSvcs : go!"v3electionpb.Election" ∉ v3rpc.serverSvcs ∧
    go!"v3lockpb.Lock" ∉ v3rpc.serverSvcs ++ [go!"v3electionpb.Election"] := by
  unfold v3rpc.serverSvcs; decide

/-- What the two registrations add, methods then stream. -/
theorem lockElection_names (e l : GoInterface) (x : GoString × GoFunc × GoInterface)
    (h : x ∈ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l) ++
      (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l)) :
    x.1 ∈ [go!"/v3electionpb.Election/Campaign", go!"/v3electionpb.Election/Proclaim",
      go!"/v3electionpb.Election/Leader", go!"/v3electionpb.Election/Resign", go!"/v3lockpb.Lock/Lock",
      go!"/v3lockpb.Lock/Unlock", go!"/v3electionpb.Election/Observe"] := by
  have := List.mem_map_of_mem (f := Prod.fst) h
  simpa only [v3electionpb.electionRegs, v3lockpb.lockRegs, v3electionpb.electionSRegs, v3lockpb.lockSRegs,
    List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil] using this

end pure

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]

/-- **All full names are distinct** once the two services are registered beside `v3rpc.Server`'s. -/
theorem lockElection_nodup (q pw ql pc pa pm : Loc) (e l : GoInterface)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (h : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) :
    (((regs ++ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l)) ++
      (sregs ++ (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l))).map Prod.fst).Nodup := by
  obtain ⟨hrs, hsrs, hr, hs, hh, hnd⟩ := h
  refine grpcNames_append _ _ _ _ hnd ?_ ?_
  · simp only [v3electionpb.electionRegs, v3lockpb.lockRegs, v3electionpb.electionSRegs, v3lockpb.lockSRegs,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    decide
  · -- the new names have `v` after the slash, the others `e` or `g`
    have h1 : ∀ x ∈ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l) ++
        (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l), x.1[1]? = some (W8 118) := by
      intro x hx
      have := lockElection_names e l x hx
      revert this
      generalize x.1 = n
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
    have h2 : ∀ y ∈ regs ++ sregs, y.1[1]? ≠ some (W8 118) := by
      intro y hy
      have hc : y ∈ hrs ++ hsrs ∨ y.1 ∈ (v3rpc.kvMethodRegs q ++ v3rpc.leaseRegs ql ++ v3rpc.clusterRegs pc ++
          v3rpc.authAllRegs pa ++ v3rpc.maintRegs pm ++ [v3rpc.kvSReg q, v3rpc.watchSReg pw, v3rpc.leaseSReg ql,
          v3rpc.maintSReg pm]).map Prod.fst := by
        subst hr hs
        by_cases hx : y ∈ hrs ++ hsrs
        · exact Or.inl hx
        · refine Or.inr (List.mem_map_of_mem ?_)
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy hx ⊢
          grind
      rcases hc with hc | hc
      · obtain ⟨t, ht⟩ := hh y hc
        rw [← ht]
        intro hbad
        rw [List.getElem?_append_left (by decide)] at hbad
        exact absurd hbad (by decide)
      · have hall : ∀ n ∈ (v3rpc.kvMethodRegs q ++ v3rpc.leaseRegs ql ++ v3rpc.clusterRegs pc ++
            v3rpc.authAllRegs pa ++ v3rpc.maintRegs pm ++ [v3rpc.kvSReg q, v3rpc.watchSReg pw, v3rpc.leaseSReg ql,
            v3rpc.maintSReg pm]).map Prod.fst, n[1]? ≠ some (W8 118) := by
          simp only [v3rpc.kvMethodRegs, v3rpc.leaseRegs, v3rpc.clusterRegs, v3rpc.authAllRegs, v3rpc.maintRegs,
            v3rpc.kvSReg, v3rpc.watchSReg, v3rpc.leaseSReg, v3rpc.maintSReg,
            List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          decide
        exact hall _ hc
    intro x hx y hy hxy
    exact h2 y hy (hxy ▸ h1 x hx)

/-- **The deployment's table has no entry for the lock and election services.** -/
theorem etcdSvcW_lockElection (Γ : DistView) (wl : Option KVWl) (mid : w64) (e l : GoInterface)
    (x : GoString × GoFunc × GoInterface)
    (h : x ∈ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l) ++
      (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l)) :
    etcdSvcW (GF := GF) Γ wl mid x.1 = none := by
  have := lockElection_names e l x h
  revert this
  generalize x.1 = n
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (unfold etcdSvcW etcdKvSvcW etcdLeaseSvc etcdWatchSvc etcdSvcOn
     cases Γ.auth <;> rfl)

/-- **Nor has the table with the Maintenance entries** (`etcdSvcMaintW`, at any hash relation and floor). -/
theorem etcdSvcMaintW_lockElection (Γ : DistView) (wl : Option KVWl) (mid : w64) (H : w64 → w64 → w32 → IProp GF)
    (fl : Nat → IProp GF) (e l : GoInterface) (x : GoString × GoFunc × GoInterface)
    (h : x ∈ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l) ++
      (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l)) :
    etcdSvcMaintW (GF := GF) Γ wl mid H fl x.1 = none := by
  have h0 := etcdSvcW_lockElection (GF := GF) Γ wl mid e l x h
  have := lockElection_names e l x h
  revert this h0
  generalize x.1 = n
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro h0 hn
  unfold etcdSvcMaintW
  rw [h0]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold etcdMaintSvc; cases Γ.auth <;> rfl)

/-- **Serving a table that names neither service is serving it with the lock and election services registered too.** -/
theorem grpcServes_lockElection_of (Svc : GrpcSvc GF) (e l : GoInterface)
    (hn : ∀ x ∈ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l) ++
      (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l), Svc x.1 = none)
    (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface)) :
    grpcServes Svc ics sics regs sregs ⊢
      grpcServes Svc ics sics (regs ++ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l))
        (sregs ++ (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l)) :=
  grpcServes_append _ _ _ _ _ _ _ hn

/-- `grpcServes_lockElection_of` at etcd's table. -/
theorem grpcServes_lockElection (Γ : DistView) (wl : Option KVWl) (mid : w64) (e l : GoInterface)
    (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface)) :
    grpcServes (etcdSvcW (GF := GF) Γ wl mid) ics sics regs sregs ⊢
      grpcServes (etcdSvcW Γ wl mid) ics sics (regs ++ (v3electionpb.electionRegs e ++ v3lockpb.lockRegs l))
        (sregs ++ (v3electionpb.electionSRegs e ++ v3lockpb.lockSRegs l)) :=
  grpcServes_lockElection_of _ e l (etcdSvcW_lockElection Γ wl mid e l) ics sics regs sregs

end

end etcd_dist
end EtcdGrove
end Perennial
