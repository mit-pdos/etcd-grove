module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshReadLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 7100000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Only the unopened phase mentions the physical apply names, and
its mirror does not change when the backend names are filled in. -/
theorem freshPhaseShares_be (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (lw : GName) (b : Loc) :
    freshPhaseShares (GF := GF) π { d with be := b } D γs lw =
      freshPhaseShares π d D γs lw := by
  funext i; cases i <;> rfl

theorem freshPhaseShares_futPhys (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (lw : GName) :
    freshPhaseShares (GF := GF) (futPhys π d.γB) d D γs lw =
      freshPhaseShares π d D γs lw := by
  funext i; cases i <;> rfl

/-- The timer reads the names and parameters of the backend. It
does not inspect the Go pointer used to call its methods. -/
theorem freshPhasePermission_be (γr : ReadNames) (d : mvcc.KBReal)
    (ρ : GName) (γs : KVSNames) (lw gr : GName) (b : Loc) :
    freshPhasePermission (GF := GF) γr { d with be := b } ρ γs lw gr =
      freshPhasePermission γr d ρ γs lw gr := by
  funext i; cases i <;> rfl

theorem freshPhaseState_be (N : Namespace) (g : GName) (γr : ReadNames)
    (π : ApplyPhys) (d : mvcc.KBReal) (D : Data) (γs : KVSNames) (lw gr ρ : GName) (b : Loc) :
    freshPhaseState (GF := GF) N g (freshPhaseShares π { d with be := b } D γs lw)
      (freshPhasePermission γr { d with be := b } ρ γs lw gr) =
    freshPhaseState N g (freshPhaseShares π d D γs lw)
      (freshPhasePermission γr d ρ γs lw gr) := by
  rw [freshPhaseShares_be, freshPhasePermission_be]

/-- Allocate inside the linear open callback, then use the invariant
at the backend returned by OpenBackend with the selected apply names. -/
theorem freshPhaseState_bootKB (g : GName) (γr : ReadNames) (π : ApplyPhys)
    (γB : BNames) (gx : GName) (lim : w64) (D : Data) (γs : KVSNames)
    (lw gr ρ : GName) (b : Loc) :
    freshPhaseState (GF := GF) incomingN g (freshPhaseShares π (bootKB γB null gx lim) D γs lw)
      (freshPhasePermission γr (bootKB γB null gx lim) ρ γs lw gr) =
    freshPhaseState incomingN g (freshPhaseShares (futPhys π γB) (bootKB γB b gx lim) D γs lw)
      (freshPhasePermission γr (bootKB γB b gx lim) ρ γs lw gr) := by
  have he : freshPhaseShares (GF := GF) (futPhys π γB) (bootKB γB b gx lim) D γs lw =
      freshPhaseShares π (bootKB γB b gx lim) D γs lw :=
    freshPhaseShares_futPhys π (bootKB γB b gx lim) D γs lw
  rw [he]
  exact (freshPhaseState_be incomingN g γr π (bootKB γB null gx lim) D γs lw gr ρ b).symm

end Perennial.EtcdGrove.etcd_dist.Skel
