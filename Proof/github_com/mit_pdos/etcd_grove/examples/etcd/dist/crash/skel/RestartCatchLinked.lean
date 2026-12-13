/- I-W, I-CU. The X04 pending WAL through catch-up and reopen. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCatchUpViewLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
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

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Perennial.EtcdGrove.Robust (walAbsOfHist)
variable (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)

/-- I-W, I-R. Shared handle state. The incarnation, floor and history
names remain fixed even when the program closes and reopens a WAL.
Its abstract mark may lag the end of the history until Sync. -/
def seamOwner (γw : GName) (h : WalH etcdDistGF) (w : WalAbs)
    (S : RaftState) (σ : StorContents) (H : WalHist) (m : Nat) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (γf γs g γb : GName) (xc : CrashNames) (Hs0 : WalHist) (qp : Qp),
    ⌜h.dir = cfg.DedicatedWALDir' ∧ m ≤ H.length ∧ walRead H = some σ ∧
      w = walAbsOfHist h.md H m ∧ σ = walLastRead w⌝ ∗
    storeInvR h.toWalA γw c.γ.cl (memberIdD d i) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) ∗
    histSR γw Hs0 S ∗ histGsR γw γs ∗ sdAtR γw g γf ∗ storeBindR γw γb xc ∗
    walHistInvK h γs (walAbsPartK γw h.md) ∗ walHistShLbK γs H ∗
    walAbsU (GF := etcdDistGF) γw (1 : Qp).half w ∗
    ghostVar (GF := etcdDistGF) (WalU.auxOf γw).2.1 (1 : Qp).half
      ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
    WalU.walAreaKeepU (memberWalLoc (memberNameD d i)) h.toWalA ∗ walAreaHeld h.toWalA qp ∗
    (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc m) ∗
    ∃ S' : RaftState, seamStart c L S S' ∗ wal.crashImageR c.γ.cl S' σ)

/-- I-CU. The ordinary arm is clean. SaveSnapshot has one pending
snapshot above the old commit and keeps the preceding read. -/
def seamOpen (γw : GName) (wl : Loc) (w : WalAbs) (S : RaftState)
    (σ : StorContents) (tail : Option SnapshotMetadataM) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (h : WalH etcdDistGF) (H : WalHist) (m : Nat),
    ⌜h.w = wl ∧ match tail with
      | none => walNeedsDrop H = false
      | some md => ∃ B al, H = B ++ [.snap md al] ∧ walRead B = some σ ∧ m = H.length⌝ ∗
    seamOwner c d bl i L cfg γw h w S σ H m ∗ storage.walOpen h 1 ∗ walPurgeRight h ∗
    (letI := h.W; iprop(⌜m < H.length⌝ → WalFs.walLenLb h.w h.dir h.γ.inc H.length)))

/-- I-W. The unlocked token and the half call permission replace the
open and purge rights during reopen. The disk owner stays installed. -/
def seamClosed (γw : GName) (w : WalAbs) (S : RaftState) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (h : WalH etcdDistGF) (H : WalHist),
    seamOwner c d bl i L cfg γw h w S (walLastRead w) H H.length ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
     iprop(WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half)))

/-- I-CU. catchUpStore adds the pending half in the open arm. The two
other arms carry that same half until the open arm is restored. -/
def seamCatch : CatchUpWI etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  { WOw := fun γw wl w S σ => seamOpen c d bl i L cfg γw wl w S σ none
    WOs := fun γw wl w S σ md => iprop(allocPendR γw (1 : Qp).half ∗
      seamOpen c d bl i L cfg γw wl w S σ (some md))
    WCc := fun γw w S => iprop(allocPendR γw (1 : Qp).half ∗ seamClosed c d bl i L cfg γw w S) }

/-- I-W. Reinsert the same pending authority after Open, Sync and
Save. The store, read-back history and metadata are the ones already
carried by the physical handle. -/
theorem seam_open_wrap (γw : GName) (wl : Loc) (w : WalAbs) (S : RaftState) (σ : StorContents) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    allocPendR γw (1 : Qp).half ∗ seamOpen c d bl i L cfg γw wl w S σ none ⊢
      (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)).WOw γw wl w S σ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [catchUpStore, seamCatch]
  iintro ⟨Hp, Hopen⟩
  iunfold seamOpen at Hopen
  icases Hopen with ⟨%h, %H, %m, %hwl, Howner, Hop, Hpur, Hlen⟩
  iunfold seamOwner at Howner
  icases Howner with ⟨%γf, %γs, %g, %γb, %xc, %Hs, %q, %hread, #Hi, #Hr, Hrest⟩
  iexists h.toWalA, (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf), Hs
  iframe Hi Hr Hp
  isplitl
  · iunfold seamOpen
    iexists h, H, m
    iframe Hop Hpur Hlen
    isplitr
    · ipureintro; exact hwl
    iunfold seamOwner
    iexists γf, γs, g, γb, xc, Hs, q
    iframe Hi Hr Hrest
    ipureintro; exact hread
  ipureintro
  exact ⟨h.md, _, _, hread.2.2.2.1⟩

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
