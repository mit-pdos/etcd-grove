/- Restart binds the snapshot ticket to the actual recovered writer before
publishing the backend for concurrent defrag. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.ObserveOneVoterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublishModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefragSupply

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

def _root_.Perennial.EtcdGrove.etcd_dist.server.liveDfAt (L : GooseLocalGS etcdDistGF)
    (s : Loc) (E : apply.AEnv etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  etcd_dist.server.srvLiveDf s E

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Iris.Std Fs backend storage

theorem memberRestart_publishMode (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (dd : GoString) (hdd : dd = (memberDataNU c d bl i).dd)
    (δ : ApplyNames) (ρw p : GName) (s : Loc) (k : Nat) (b : mvcc.KBReal)
    (I J : Ino) (idx : w64) (γbe γlv : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ ghostVar p (1 : Qp).half ρw ∗ applyRegd δ ∗
      (memberRestartSeam c d bl i π a L γw γd γf δ ρw).TkS s k b.γB I J idx ∗
      bootDf L γf (memberDataNU c d bl i).dd ∗ dghostVar γbe (.own (1 : Qp).half.half) (bkKey b) ∗
      srvBeDf b (config.backendPathOf dd) true ∗ bPathQ b.γB.db (config.backendPathOf dd) srvRowShare J ∗
      (⌜1 ≤ uint.nat idx ∧ ∃ voter, c.γ.vs = [voter]⌝ -∗
        backend.SnapshotPipe.observedBackend b restore.oneVoterImage) -∗
      |NC={⊤}=> ∃ key : GName,
        (memberPinSeamFor c d bl i π a L γw γd γf (some ρw) δ p (some key)).TkS s k b.γB I J idx ∗
        srvDfReady s γbe γlv ∗ pinSlot L c d bl i γd γf key s γbe γlv dd J) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  subst dd
  iintro ⟨Hp, #Hreg, Htk, Hdf, Hg, Hbe, Hpath, -⟩
  ihave Htk := (memberRestartPinned_seed c d bl i π a L γw γd γf δ ρw p s k b.γB I J idx) $$ [$Hp $Hreg $Htk]
  iapply memberPin_publishMode c d bl i π a L γw γd γf (some ρw) δ p s k b I J idx γbe γlv
  iunfold bootDf at Hdf
  icases Hdf with ⟨Hpermit, Htmp⟩
  iframe Hg Hbe Hpath Hpermit
  isplitl [Htk]; · iExactEq Htk; rfl
  iExactEq Htmp; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
