/- Instantiate the same deployment and client proof with the lease handlers
that connect recovered member generations. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshLawGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseServeOffLinked
@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

-- (#99 boot6) `hCL`: the #99 premises (`distCorruptLinks.law`), on the #99 branches only: THE LANDING GATE
theorem etcdBootCOff_mono (hCL : distCorruptLinks.law)
    -- (proposal, 2026-12-25) not proved: `embed`'s `init()`, and the branch of the program that runs etcd's own main
    (hhost : distDefaultHost.law) (hEM : distMainBranch.law) :
    EtcdBootCAt (fun d => d.NoMaint ∧ d.cfg.auth = false ∧ lmOf d = .mono) := by
  apply etcdBootCMode_of_serve false .mono hCL hhost hEM
  intro _ _ _ _ _ _ _ _ _ G π L
  exact Serve_dist.specAtOffMono_holds (hG := ⟨G, atCtx L⟩)

-- (#99 boot6) `hCL`: the #99 premises (`distCorruptLinks.law`), on the #99 branches only: THE LANDING GATE
theorem etcdBootCOff_revocable (hCL : distCorruptLinks.law)
    -- (proposal, 2026-12-25) not proved: `embed`'s `init()`, and the branch of the program that runs etcd's own main
    (hhost : distDefaultHost.law) (hEM : distMainBranch.law) :
    EtcdBootCAt (fun d => d.NoMaint ∧ d.cfg.auth = false ∧ lmOf d = .revocable) := by
  apply etcdBootCMode_of_serve false .revocable hCL hhost hEM
  intro _ _ _ _ _ _ _ _ _ G π L
  exact Serve_dist.specAtOffRevocable_holds (hG := ⟨G, atCtx L⟩)

end Perennial.EtcdGrove.etcd_dist.Skel
