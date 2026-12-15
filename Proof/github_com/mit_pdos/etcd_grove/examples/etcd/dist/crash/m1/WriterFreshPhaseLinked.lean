module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingMasksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshMiddleLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshPublishedLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewTimer.Results
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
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

/-- The timer observes the store from the instant New publishes its
MVCC state, before the server installs the KV invariant. -/
inductive FreshPhase where
  | unopened
  | installed
  | pending (γm : MvccName) (r : GName)
  | restored
  | linked
  | retired

def freshPhaseCode (i : FreshPhase) : Nat × Option (MvccName × GName) :=
  match i with
  | .unopened => (0, none)
  | .installed => (1, none)
  | .pending γm r => (2, some (γm, r))
  | .restored => (3, none)
  | .linked => (4, none)
  | .retired => (5, none)

instance FreshPhase.countable : Pos.Countable FreshPhase :=
  .ofInjective (fun i => Pos.Countable.encode (freshPhaseCode i)) (by
    intro a b h
    have he := Pos.encode_inj h
    cases a <;> cases b <;> simp [freshPhaseCode] at he ⊢ <;> exact he)

/-- Keep the exact pre-New shares used by newStoreHandoff, including
the deletion share that the empty-view observation leaves untouched. -/
def freshPhaseShares (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (lw : GName) (i : FreshPhase) : IProp GF :=
  let q := (1 : Qp).half.half
  let un := dghostVar (GF := GF) lw (DFrac.own q) (none : Option SrvLate)
  match i with
  | .unopened => ghostVar π.mt (1 : Qp).half π.m0.1
  | .installed => iprop(un ∗ mvcc.preNewImageWit d D)
  | .pending γm r => iprop(un ∗ TimerSlot.live r ∗ mvccState γm mvccStart)
  | .restored => iprop(un ∗ ghostVar γs.st q (mvccStart.log, (none : Option (List mvcc.Change))) ∗
      ghostVar γs.cr q mvccStart.crev)
  | .linked => lendRead lw false
  | .retired => iprop(True)

instance freshPhaseShares_timeless (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (lw : GName) (i : FreshPhase) :
    Timeless (freshPhaseShares (GF := GF) π d D γs lw i) := by
  cases i <;> unfold freshPhaseShares <;> infer_instance

/-- The store handle and late names are only chosen after backend
open. The reader learns them from the corresponding phase. -/
def freshPhasePermission (γr : ReadNames) (d : mvcc.KBReal) (ρ : GName)
    (γs : KVSNames) (lw gr : GName) (i : FreshPhase) : IProp GF :=
  match i with
  | .pending γm r => iprop(□ TimerSlot.readRule γm d r)
  | .restored => iprop(□ ∃ (kv : GoInterface) (γm : MvccName) (on : Bool),
      kvStoreInv kv γm γr on γs ∗ □ SnapshotRow.timer γm d ρ)
  | .linked => iprop(□ ∃ (kv : GoInterface) (γm : MvccName) (on : Bool) (nm : SrvLate),
      ⌜γr.raft = lateRN γr.raft.raft nm ∧ nm.γk = γr.kv⌝ ∗
      kvStoreInv kv γm γr on nm.γs ∗ □ SnapshotRow.timer γm d ρ ∗ latePub lw nm ∗ freshRestHot gr)
  | .retired => srvRetired ρ
  | _ => iprop(True)

def freshPhaseState (N : Namespace) (g : GName) (L F : FreshPhase → IProp GF) : IProp GF :=
  inv N iprop(∃ i : FreshPhase, ghostVar g (1 : Qp).half i ∗ L i ∗ F i)

theorem freshPhaseState_alloc (N : Namespace) (E : CoPset) (L F : FreshPhase → IProp GF) :
    L .unopened ∗ F .unopened ={E}=∗
    ∃ g : GName, freshPhaseState N g L F ∗ ghostVar g (1 : Qp).half FreshPhase.unopened := by
  iintro H
  imod ghostVar_alloc (GF := GF) FreshPhase.unopened with ⟨%g,Hg⟩
  icases (ghostVar_split_half g 1 FreshPhase.unopened).1 $$ Hg with ⟨Hg,Hg'⟩
  imod inv_alloc N E iprop(∃ i : FreshPhase, ghostVar g (1 : Qp).half i ∗ L i ∗ F i)
    $$ [Hg H] with #Hi
  · inext; iexists FreshPhase.unopened; iframe Hg H
  imodintro; iexists g; iunfold freshPhaseState; iframe Hi Hg'

/-- Consume the old shares and return the new ones inside the same
update. The observer only ever sees one of the two complete states. -/
theorem freshPhaseState_exchange (N : Namespace) (E : CoPset) (hN : ↑N ⊆ E)
    (g : GName) (L F : FreshPhase → IProp GF) (i j : FreshPhase) [Timeless (L i)] :
    freshPhaseState N g L F ∗ ghostVar g (1 : Qp).half i
      ={E,E ∖ ↑N}=∗ L i ∗ (L j ∗ F j ={E ∖ ↑N,E}=∗ ghostVar g (1 : Qp).half j) := by
  unfold freshPhaseState
  iintro ⟨#Hi,Hg⟩
  imod inv_acc hN $$ Hi with ⟨Hb,Hclose⟩
  imod later_exists_except0 $$ Hb with ⟨%k,Hb⟩
  icases Hb with ⟨>Hk,HL,-⟩
  ihave %he := ghostVar_agree g _ _ _ _ $$ Hg Hk
  subst k
  imod HL with HL
  imod ghostVar_update_halves j g _ _ $$ Hg Hk with ⟨Hg,Hk⟩
  imodintro; iframe HL
  iintro H
  imod Hclose $$ [Hk H] with -
  · inext; iexists j; iframe Hk H
  imodintro; iexact Hg

end Perennial.EtcdGrove.etcd_dist.Skel
