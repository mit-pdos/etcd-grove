/- Lean-first. The received-snapshot row a node start takes, from the running member and data stores (I-S). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RecvStore
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartSeamStartDefs

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-S. (member-start lead 26, #92 7667553548 item 2) **The received-snapshot row at a member's live generation**: the
row `NodeStartSpec` and `seamRecv.law` take (`seamRecvRow`, `isRaftNode`'s), at the WAL hook `srvSnapSd γsd γf`, from what
the member holds once its data store is open: the member invariant and its availability receipt, the data store at the
floor `γf` and the snapshot directory at that floor's removal law (`recv_store`). The same for a first start
(`codeFresh`'s `memberInvU`, `Create`'s `snapAvailR γa 0`) and for a restart. -/
theorem recv_row (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (γ : SrvRaft)
    (RH WH RU FU : IProp GF) (id : w64) (γw γc γt γa : GName) (k : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    img L = srvImageM γ → γ.snapLoc id = some c.γsd →
    ⊢ memberInvU (skelK γ.cl) RH WH RU FU γ.cl id γw γd γc γt γa -∗ snapAvailR γa k -∗
      dataStoreB c img eqD L g γd γf WLb -∗
      snapDirInvB (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      Perennial.EtcdGrove.seamRecvRow γ id (bkImage.srvSnapSd c.γsd γf) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro hImg hloc
  iintro #Hmi #Hav #Hs #Hdir
  ihave #Hr := recv_store c img eqD L g γd γf WLb γ RH WH RU FU id γw γc γt γa k hImg $$ Hmi Hav Hs Hdir
  iunfold Perennial.EtcdGrove.seamRecvRow
  iintro !> %j #Hsaved Hlc
  ihave #Hfile := Hsaved $$ %c.γsd %hloc
  iapply Hr $$ %j Hfile Hlc

end Perennial.EtcdGrove.etcd_dist.Skel
