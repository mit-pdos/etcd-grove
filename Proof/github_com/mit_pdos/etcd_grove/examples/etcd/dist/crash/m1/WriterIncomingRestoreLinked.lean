/- I-L, I-B. The server hands the received image to Restore and publishes
the timer while the incoming snapshot invariant is still open. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingRelinkLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimer.Results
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


theorem incomingRestore_writerMask : (↑mvcc.writerN : CoPset) ⊆ ⊤ ∖ ↑incomingN := by
  have hd : (↑mvccN : CoPset) ## ↑incomingN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun e => hd p ⟨nclose_subseteq mvccN "writer" p hp, e⟩⟩

/-- After relink the server can withdraw the live permission exactly once,
using the retirement fact for this generation. -/
def incomingTimerReady (g : GName) (γm : MvccName) (d : mvcc.KBReal) (ρ r : GName) : IProp GF :=
  iprop(ghostVar g (1 : Qp).half IncomingPhase.restored ∗ □ SnapshotRow.timer γm d ρ ∗
    (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ srvRetired ρ ={N}=∗ TimerSlot.live r))

/-- The AU leaves the restored state share with the caller. Exchange the
three image shares for access to the new writer in the final restore round. -/
theorem incomingRestore_handoff [HasExt reflectExt]
    (g : GName) (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (A : List EntryModel) (lw : GName)
    (t : ApplyState) (γm : MvccName) (ρ : GName) :
    incomingState incomingN g (incomingShares γ π d D γs γr A lw t) (incomingPermission γm d ρ) ∗
      ghostVar g (1 : Qp).half IncomingPhase.installed ∗
      wStQ γs (1 : Qp).half.half.half (kvModel γr.kv A) (crevOf γr.kv A) ⊢
    restoreTimerHandoff γm d D (⊤ ∖ ↑incomingN) (incomingTimerReady g γm d ρ) := by
  iintro ⟨Hi,Hg,Hs⟩
  iunfold restoreTimerHandoff
  imod incomingRestore_exchange ⊤ CoPset.subseteq_top g γ π d D γs γr A lw t γm ρ
    $$ [$Hi $Hg] with ⟨Hv,Hdl,Hfk,Hback⟩
  imodintro
  isplitl [Hv Hdl Hfk]
  · iunfold mvcc.preNewImageWit; iframe Hv Hdl Hfk
  iintro %r ⟨#Hrule,Hlive⟩
  imod (token_alloc (GF := GF)) with ⟨%u,Hu⟩
  imod inv_alloc SnapshotRow.timerN (⊤ ∖ ↑incomingN)
    iprop(TimerSlot.live r ∨ srvRetired ρ ∗ token u) $$ [Hlive] with #Hinv
  · inext; ileft; iexact Hlive
  ihave Htimer : □ SnapshotRow.timer γm d ρ $$ []
  · iintro !>; iunfold SnapshotRow.timer; iexists r,u; iframe Hrule Hinv
  icases Htimer with #Htimer
  imod Hback $$ [$Hs $Htimer] with Hg
  imodintro
  iunfold incomingTimerReady
  iframe Hg Htimer
  iintro %N %hn #Hretired
  imod inv_acc hn $$ Hinv with ⟨Hr,Hclose⟩
  imod Hr with (Hr | ⟨-,Hu'⟩)
  · imod Hclose $$ [Hu] with -
    · inext; iright; iframe Hretired Hu
    imodintro; iexact Hr
  iexfalso; icases token_exclusive u $$ Hu Hu' with ⟨⟩

/-- The withdrawal used by `SnapshotRow.packGuarded` after relink. The
timer supplies its live permission, and the MVCC slot returns the share. -/
theorem incomingTimerReady_release (g : GName) (γm : MvccName) (d : mvcc.KBReal)
    (ρ r k : GName) (Pk : IProp GF) :
    incomingTimerReady g γm d ρ r ∗
      □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗ TimerSlot.live r -∗ TimerSlot.observing γm d k ={N}=∗
            mvccBackend γm TimerSlot.quarter (etcdStorage d) Pk) ⊢
    ghostVar g (1 : Qp).half IncomingPhase.restored ∗ □ SnapshotRow.timer γm d ρ ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗ srvRetired ρ -∗
        TimerSlot.observing γm d k ={N}=∗ srvShareQ γm d) := by
  iintro ⟨Hready,#Hret⟩
  iunfold incomingTimerReady at Hready
  icases Hready with ⟨Hg,#Htimer,Htake⟩
  iframe Hg Htimer
  iintro %N %hn %hm Hretired Hobs
  imod Htake $$ %N %hn Hretired with Hlive
  imod Hret $$ %N %hm Hlive Hobs with Hq
  imodintro; iunfold srvShareQ; iexists Pk; iexact Hq

end Perennial.EtcdGrove.etcd_dist.Skel
