/- A read of the local member as leader carries evidence of its entered
campaign. The evidence persists across role changes. Zero is the initial
value, so it does not require an election. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

def leadSeen (cl : Cluster) (id v : w64) : IProp GF :=
  iprop(□ (⌜v = id ∧ id ≠ W64 0⌝ -∗ enteredByCluster cl id))

instance (cl : Cluster) (id v : w64) : Persistent (leadSeen (GF := GF) cl id v) := by
  unfold leadSeen; infer_instance

def leadCell (a : Loc) (cl : Cluster) (id : w64) : IProp GF :=
  inv srvN iprop(∃ v : w64, sync.atomic.ownUint64 a (DFrac.own 1) v ∗ leadSeen cl id v)

instance (a : Loc) (cl : Cluster) (id : w64) : Persistent (leadCell (GF := GF) a cl id) := by
  unfold leadCell; infer_instance

theorem leadCell_alloc (a : Loc) (cl : Cluster) (id : w64) :
    ⊢ sync.atomic.ownUint64 a (DFrac.own 1) (W64 0) ={⊤}=∗ leadCell (GF := GF) a cl id := by
  iintro H
  unfold leadCell
  imod (inv_alloc srvN ⊤ iprop(∃ v : w64,
    sync.atomic.ownUint64 a (DFrac.own 1) v ∗ leadSeen cl id v)) $$ [H] with #HI
  · inext
    iexists W64 0
    iframe H
    unfold leadSeen
    iintro !> %he
    exact absurd he.1.symm he.2
  imodintro; iexact HI

end Perennial.EtcdGrove
