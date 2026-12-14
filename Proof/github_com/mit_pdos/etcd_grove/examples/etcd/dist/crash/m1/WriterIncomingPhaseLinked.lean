/- I-L, I-B. The timer reads the resources left by SetBackend, Restore
and relink. The matching caller half lets each step take back exactly
the linear resources it deposited, holding the invariant open only
across the atomic exchange. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingLiveLinked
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

inductive IncomingPhase where
  | unopened
  | installed
  | restored
  | linked
  | retired
  deriving DecidableEq

instance IncomingPhase.countable : Pos.Countable IncomingPhase :=
  .ofInjective (fun i => Pos.Countable.encode i.ctorIdx) (by
    intro a b h
    have hidx := Pos.encode_inj h
    cases a <;> cases b <;> first | rfl | contradiction)

/-- The changing part contains only timeless resources. The timer rule
is separate so a caller needs no later credit at an exchange. -/
def incomingShares (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (A : List EntryModel) (lw : GName)
    (t : ApplyState) (i : IncomingPhase) : IProp GF :=
  let q := (1 : Qp).half.half
  let pin := iprop(ghostVar γ.st (1 : Qp).half t ∗
    dghostVar π.ck (DFrac.own q.half) (claimOfP d.P D))
  match i with
  | .unopened => ghostVar π.mt (1 : Qp).half π.m0.1
  | .installed => iprop(pin ∗ ghostVar d.γB.view q (sData d.P D) ∗
      ghostVar d.γB.dls q (∅ : VData) ∗ ghostVar d.γB.fkd q (fkVals D))
  | .restored => iprop(pin ∗ ∃ pd : Option (List mvcc.Change),
      ghostVar γs.st q.half (kvModel γr.kv A, pd) ∗ ghostVar γs.cr q (crevOf γr.kv A))
  | .linked => lendRead lw false
  | .retired => iprop(True)

instance incomingShares_timeless (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (A : List EntryModel) (lw : GName)
    (t : ApplyState) (i : IncomingPhase) :
    Timeless (incomingShares (GF := GF) γ π d D γs γr A lw t i) := by
  cases i <;> unfold incomingShares <;> infer_instance

def incomingPermission (γm : MvccName) (d : mvcc.KBReal) (ρ : GName) (i : IncomingPhase) : IProp GF :=
  match i with
  | .restored | .linked => iprop(□ SnapshotRow.timer γm d ρ)
  | .retired => srvRetired ρ
  | _ => iprop(True)

def incomingState (N : Namespace) (g : GName) (L F : IncomingPhase → IProp GF) : IProp GF :=
  inv N iprop(∃ i : IncomingPhase, ghostVar g (1 : Qp).half i ∗ L i ∗ F i)

theorem incomingState_alloc (N : Namespace) (E : CoPset) (L F : IncomingPhase → IProp GF) :
    L .unopened ∗ F .unopened ={E}=∗
    ∃ g : GName, incomingState N g L F ∗ ghostVar g (1 : Qp).half IncomingPhase.unopened := by
  iintro H
  imod ghostVar_alloc (GF := GF) IncomingPhase.unopened with ⟨%g,Hg⟩
  icases (ghostVar_split_half g 1 IncomingPhase.unopened).1 $$ Hg with ⟨Hg,Hg'⟩
  imod inv_alloc N E iprop(∃ i : IncomingPhase, ghostVar g (1 : Qp).half i ∗ L i ∗ F i)
    $$ [Hg H] with #Hi
  · inext; iexists IncomingPhase.unopened; iframe Hg H
  imodintro; iexists g; iunfold incomingState; iframe Hi Hg'

/-- Consume the old shares and return the new ones inside the same
update. The observer only ever sees one of the two complete states. -/
theorem incomingState_exchange (N : Namespace) (E : CoPset) (hN : ↑N ⊆ E)
    (g : GName) (L F : IncomingPhase → IProp GF) (i j : IncomingPhase) [Timeless (L i)] :
    incomingState N g L F ∗ ghostVar g (1 : Qp).half i
      ={E,E ∖ ↑N}=∗ L i ∗ (L j ∗ F j ={E ∖ ↑N,E}=∗ ghostVar g (1 : Qp).half j) := by
  unfold incomingState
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
