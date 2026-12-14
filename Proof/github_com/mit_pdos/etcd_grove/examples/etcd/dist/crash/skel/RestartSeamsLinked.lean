/- W27. The common member's restart seam at the WAL owner's generation. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMBRmSup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RecvStore
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROpenR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReplaySeed
public import Proof.go_etcd_io.raft.v3.BootCommitView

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

/-- I-W. W24 at the model used by the integrated WAL. -/
def seamLb (L : GooseLocalGS etcdDistGF) (γf : GName) (j : Nat) : IProp etcdDistGF :=
  walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
    (skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).αw γf j

/-- I-B, I-S. The same born store at bootstrap, at the node and at Start (at shared `W* := seamLbStar`). -/
def seamDM : GooseLocalGS etcdDistGF → RestartDM etcdDistGF :=
  restartDMB (memberDataNU c d bl i) (image c d bl) sameImage (seamLbStar c d i) c.γ

/-- I-R, I-CU. The post-catch-up state is either unchanged or exactly
the one selected by the live boot law. The crash image alone would not
identify that state. -/
def seamStart (L : GooseLocalGS etcdDistGF) (S0 S : RaftState) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(⌜S0 = S⌝ ∨ ∃ (l : List LogEntry) (ci : Nat) (e : LogEntry) (rt k : w64),
    ⌜0 < ci ∧ ci < 2 ^ 64 ∧ l[ci - 1]? = some e ∧ uint.Z S0.base.index' < ci ∧
      (plogTermAt S0.base S0.ents (W64 ci) ≠ some e.term → uint.nat S0.commit < ci) ∧
      ci ≤ uint.nat k ∧ rt ≠ W64 0 ∧ S = raftBootFix S0 ci e.term rt⌝ ∗
    isCommittedLogLb c.γ.cl l ∗ committedAtTerm c.γ.cl srvClusterN rt k)

/-- I-R, I-CU. At the handoff use the pending owner's real state and
the armed vacancy, and return both resources at the chosen state. -/
theorem seamStart_live (L : GooseLocalGS etcdDistGF) (S0 S : RaftState)
    (xc : CrashNames) (E : CoPset) (he : ↑srvClusterN ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    letI : CrashGS etcdDistGF := L.goose_crashGS
    letI := srvStor (GF := etcdDistGF) c.γ
    seamStart c L S0 S ∗ notCrashed ∗ isCluster c.γ.cl srvClusterN ∗
      nodeVacantA c.γ.cl (memberIdD d i) xc ∗ raftState c.γ.cl (memberIdD d i) S0 ⊢
      |={E}=> notCrashed ∗ nodeVacantA c.γ.cl (memberIdD d i) xc ∗ raftState c.γ.cl (memberIdD d i) S := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : CrashGS etcdDistGF := L.goose_crashGS
  letI := srvStor (GF := etcdDistGF) c.γ
  unfold seamStart
  iintro ⟨Hstart, Hnc, #Hcl, Hvac, Hs⟩
  icases Hstart with (%h | ⟨%l, %ci, %e, %rt, %k, %hf, #Hlb, #Hcat⟩)
  · subst S
    imodintro
    iframe
  obtain ⟨hi, h64, hl, hb, hm, hk, hr, rfl⟩ := hf
  iapply raftBootFix_law c.γ.cl srvClusterN (memberIdD d i) xc S0 l ci e rt k E
    he hi h64 hl hb hm hk hr $$ Hnc Hcl Hvac Hlb Hcat Hs

/-- I-W, I-R, I-CU. The code side of the open WAL at its actual handle.
The owner keeps raft state. The pending half prevents a second allocation.
The durable state at the read may already incorporate a catch-up. -/
def seamPending (L : GooseLocalGS etcdDistGF) (γw γf : GName) (h : WalH etcdDistGF)
    (σ : StorContents) (S : RaftState) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (Hs0 : WalHist) (S0 : RaftState) (γs : GName) (w : WalAbs),
    storeInvR h.toWalA γw c.γ.cl (memberIdD d i) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (c.γ.snapLoc (memberIdD d i)) ∗
    histSR γw Hs0 S0 ∗ histGsR γw γs ∗
    (∃ g : GName, sdAtR γw g γf) ∗
    (∃ (γb : GName) (xc : CrashNames), storeBindR γw γb xc) ∗ allocPendR γw (1 : Qp).half ∗
    walHistInvK h γs (walAbsPartK γw h.md) ∗ walAbsU (GF := etcdDistGF) γw (1 : Qp).half w ∗
    ghostVar (GF := etcdDistGF) (WalU.auxOf γw).2.1 (1 : Qp).half
      ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
    ⌜σ = walLastRead w⌝ ∗ wal.crashImageR c.γ.cl S σ ∗
    seamStart c L S0 S ∗
    ∃ H : WalHist, ⌜walRead H = some σ ∧ w = Robust.walAbsOfHist h.md H H.length ∧ walNeedsDrop H = false⌝ ∗
      walHistShLbK γs H ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc H.length))

/-- I-R, I-W. A durable prefix observed before handing the owner to raft.
The constructor compares this prefix with the *actual* backend log. -/
def seamLog (L : GooseLocalGS etcdDistGF) (S : RaftState) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(committedAtTerm c.γ.cl srvClusterN S.term S.commit ∗
    ∃ fp : List EntryM, ⌜FullOk S.base fp ∧ PlogWf S.base S.ents ∧ uint.nat S.commit ≤ (fp ++ S.ents).length⌝ ∗
      ⌜S.ents.Pairwise (fun a b => uint.nat a.Term' ≤ uint.nat b.Term' ∧ uint.nat a.Index' < uint.nat b.Index')⌝ ∗
      isCommittedLogLb c.γ.cl (strip ((fp ++ S.ents).take (uint.nat S.commit))))

/-- I-W, I-R. The WAL operations read the same record as the code handle.
The success row fixes the pointer, read history and applied index. (I-S; WAL lead 72) `sdAt` also carries the data
store's floor registry at the walk's names (`floorInvB`, `dataStoreB`'s), which the scan reads with the crash token
(`floorInvB_scanK`, `X04.restart_wal_vseF`). -/
def seamWI (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    : RestartWI etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  { sdAt := fun γw γd γf => iprop((∃ g : GName, sdAtR (GF := etcdDistGF) γw g γf) ∗
      floorInvB (memberDataNU c d bl i).γr (memberDataNU c d bl i).γsd γd γf)
    sdAt_persistent := by intros; infer_instance
    recR := recRR
    recR_persistent := by intros; infer_instance
    WO := fun γw w pair md => iprop(∃ (γf g γb : GName) (xc : CrashNames) (H : WalHist) (S : RaftState),
      sdAtR γw g γf ∗ storeBindR γw γb xc ∗
      (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j) ∗ histSR γw H S ∗
      ⌜Perennial.EtcdGrove.Robust.walNz H ≠ []⌝ ∗ wal.crashImageR c.γ.cl S ((walRead H).getD walFresh) ∗
      allocPendR γw (1 : Qp).half ∗
      walWOR (memberWalLoc (memberNameD d i)) c.γ.cl (memberIdD d i)
      (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (c.γ.snapLoc (memberIdD d i)) cfg γw w pair md)
    readR := readRR
    WOh := fun γw w h σ Hs j => iprop(∃ (S : RaftState) (γf : GName),
      ⌜w = h.w ∧ walRead Hs = some σ ∧ uint.nat j ≤ σ.commit ∧ 0 < c.γ.cl.bootLen⌝ ∗
      seamPending c d bl i L γw γf h σ S ∗ seamLog c L S ∗
      WalU.walAreaKeepU (memberWalLoc (memberNameD d i)) h.toWalA)
    snapsR := snapsRR
    newestR := newestRR
    tornR := tornLbR
    newestR_of_snaps := newestRR_of_snaps }

/-- I-R, I-W. The armed vacancy joins the open WAL at node allocation. (WAL lead 77) The restart rows' `0 < bootLen`
travels with it to the handoff's anchor. -/
def seamBasePr (L : GooseLocalGS etcdDistGF) (γw γf : GName) (h : WalH etcdDistGF)
    (σ : StorContents) (S : RaftState) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((∃ (γb : GName) (xc : CrashNames), storeBindR γw γb xc ∗ nodeVacantA c.γ.cl (memberIdD d i) xc) ∗
    £ 2 ∗ seamPending c d bl i L γw γf h σ S ∗ ⌜0 < c.γ.cl.bootLen⌝ ∗
    -- (I-W; WAL lead 84) the restart's floor-raise witness (`codeW`'s boot arm), for `seamQo`'s conversion
    floorNz γf)

/-- I-S. A received snapshot at the member's directory can be recorded
at this generation's floor. The receiver supplies the credit when it uses
the rule, after the network has saved the file. -/
def seamRecv (L : GooseLocalGS etcdDistGF) (γf : GName) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let γsd := (memberDataNU c d bl i).γsd
  iprop(⌜c.γ.snapLoc (memberIdD d i) = some γsd⌝ ∗
    □ (∀ j : w64, snapSaved γsd j -∗ £ 1 -∗ |NC={⊤}=> □ bkImage.srvSnapSd γsd γf j))

/-- I-S. The receiving node's transport supplies a saved file at its
configured location. Record that file at the floor bound to the WAL. -/
theorem seamRecv_hook (L : GooseLocalGS etcdDistGF) (γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    seamRecv c d bl i L γf ⊢
      iprop(□ (∀ j : w64, snapSavedAt (c.γ.snapLoc (memberIdD d i)) j -∗ £ 1 -∗
        |NC={⊤}=> □ bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf j)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold seamRecv
  iintro ⟨%hloc, #Hrecv⟩ !> %j #Hsaved Hlc
  iunfold snapSavedAt at Hsaved
  ihave #Hfile := Hsaved $$ %(memberDataNU c d bl i).γsd %hloc
  iapply Hrecv $$ %j Hfile Hlc

/-- I-R, I-W, I-S. Node allocation consumes the WAL owner input and
retains the receive rule for the node's snapshot hook. -/
def seamPr (L : GooseLocalGS etcdDistGF) (γw γf : GName) (h : WalH etcdDistGF)
    (σ : StorContents) (S : RaftState) : IProp etcdDistGF :=
  iprop(seamBasePr c d bl i L γw γf h σ S ∗ seamRecv c d bl i L γf)

/-- I-R, I-W. The receipt, binding and history owner of the allocated node. -/
def seamQo (L : GooseLocalGS etcdDistGF) (γw γf : GName) (n : RNNames etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(allocatedR γw ∗ storeBindR γw n.walK.γc n.walK.x ∗ walHandedK n.walK γw n.wal.h.md ∗
    -- (I-W; WAL lead 84) the node's non-empty log is the generation's floor-raise witness (`seams_hn`): a restart's
    -- by the boot arm (constant), a first start's through the live pin at the node's own log (`freshSeamW`)
    □ (∀ l : List LogEntry, Perennial.EtcdGrove.walCommitLb n.wal l -∗ ⌜l ≠ []⌝ -∗ floorNz γf))

/-- I-S, I-W. Persistent evidence retained by the server for this store. -/
def seamQs (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (_i0 : Fs.Ino)
    (h : WalH etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((∃ g : GName, sdAtR (GF := etcdDistGF) γw g γf) ∗ WalU.walAreaKeepU (memberWalLoc (memberNameD d i)) h.toWalA ∗
    -- (I-W; ledger "The restart mode's commit receipt is the generation's WAL bound") the open's pin at the store's
    -- binding: the node's WAL commit is the generation's bound (`seams_cb`)
    ∃ (γb : GName) (xc : CrashNames), storeBindR γw γb xc ∗ walPinF γf (γw, γb))

/-- I-S, I-W. Only the directory receipt varies with the selected writer. -/
def seamQb (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (Qd : backend.BNames → Fs.Ino → backend.Data → IProp etcdDistGF)
    (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH etcdDistGF) (σ : StorContents) (Hs : WalHist)
    (idx : w64) (A : List EntryModel) (D : backend.Data) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let γ := c.γ
  let id := memberIdD d i
  let cfg := memberCfgD d i
  let W := seamWI c d bl i L cfg
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  let rm := (seamDM c d bl i L).Rm γd γf

  iprop(⌜idx = metaIdx D ∧ uint.nat idx = A.length ∧ σ.b ≤ uint.nat idx ∧ uint.nat idx ≤ σ.commit⌝ ∗
    srvRLogLb ⟨γ, [], W64 0⟩ A ∗ (∃ w : Loc, W.WOh γw w h σ Hs idx) ∗
    Qd γB i0 D ∗ memStorCells (∅ : GMap Loc MemStorNamesRec) ∗
    ksSnapDir cfg.DataDir' γ id rm false)

/-- I-R, I-W, I-B, I-S. W27 at this member. Spell out the two code
families before tying BuiltR to the seam, to avoid a recursive definition
of the member. The equality below checks the choice against KSwalk. -/
def seams (G : GooseGlobalGS .hasLC etcdDistGF) (π : NetProtoGS) (bl : List LogEntry)
    (c : ClusterNames) (d : Deployment) (i : Nat) : RestartSeams etcdDistGF :=
  letI := G
  fun L γw γd γf =>
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
    let γ := c.γ
    let id := memberIdD d i
    let cfg := memberCfgD d i
    let W := seamWI c d bl i L cfg
    let DM := seamDM c d bl i
    letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
    { Pb := iprop(codeW c d bl i L γw γf ∗
          CodeDBc (memberDataNU c d bl i) (image c d bl) sameImage L γd γf (seamLbStar c d i L γf) ∗ W.sdAt γw γd γf ∗
          memStorCells (∅ : GMap Loc MemStorNamesRec) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩)
      Qb := seamQb c d bl i L γw γd γf ((DM L).Qd γd γf)
      Eb := iprop(True)
      Pr := seamPr c d bl i L γw γf
      Qo := seamQo L γw γf
      RD := (DM L).RD γd γf
      Tk := (DM L).Tk γd γf
      TkS := (DM L).TkS γd γf
      Mem := (DM L).Mem γd γf
      Rm := (DM L).Rm γd γf
      Qs := seamQs d i L γw γd γf
      Sd := bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf
      Cb := (DM L).Cb γd γf
      Hn := floorNz γf }

theorem seams_walk (π : NetProtoGS) (a : Inputs) (ha : a.lb = seamLb c d bl)
    (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : cfg.DataDir' = (memberCfgD d i).DataDir') :
    seams G π bl c d i L γw γd γf =
      KSwalk (member c d bl i a) (seamWI c d bl i L cfg) (seamDM c d bl i)
        (fun L γw => seamPr c d bl i L γw γf) (fun L γw => seamQo L γw γf) (seamQs d i)
        (fun L γf => letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩; bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf)
        (fun _ γf => floorNz γf) cfg { c.γ with reg := r } (memberIdD d i) L γw γd γf := by
  cases a
  simp only at ha
  subst_vars
  rw [KSwalk_member _ _ _ _ _ _ _ _ cfg (memberCfgD d i) c.γ _ r hc]
  rfl

/-- I-B, I-S. The run ticket already names the installed inode. Binding it
does not depend on the starting commit; it keeps the server's data directory field (review point 3). -/
theorem seams_bind (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (dd : GoString)
    (hdd : dd = (memberDataNU c d bl i).dd) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    RestartSeam.bind.law (seams G π bl c d i L γw γd γf) dd := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s c0 γB I J a
  subst hdd
  iintro ⟨#Hdd, H⟩
  imodintro
  isimp only [seams, seamDM, restartDMB]
  isplitl [H]
  · iExactEq H; rfl
  · iExactEq Hdd; rfl

/-- I-W. **The node's WAL commit is the mode's commit receipt at the member** (`RestartSeam.cb.law`): the restart's
`Qs` holds the WAL open's pin `walPinF γf (γw, γb)` at the store's binding `storeBindR γw γb`, and raft's restart
`Qo` binds the node's commit names to the same store (`storeBindR γw γrn.walK.γc`), so `γb` is the node's; the
pin's arm of `walLbF` then reads the node's bound as the generation's (`seamLb`). -/
theorem seams_cb (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    RestartSeam.cb.law (seams G π bl c d i L γw γd γf) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro i0 h γrn
  isimp only [seams, seamQs, seamQo, seamDM, restartDMB, seamLbStar]
  iintro ⟨⟨Hsd, Hk, %γb, %xc, #Hb, #Hpn⟩, Hal, #Hb', Hh⟩
  ihave %heq := storeBindR_agree γw γb γrn.walK.γc xc γrn.walK.x $$ Hb Hb'
  obtain ⟨rfl, -⟩ := heq
  iframe Hsd Hk Hal Hb' Hh Hpn
  iintro !> %j Hj
  iunfold walLbN
  ileft
  iunfold walLbF
  ileft
  iexists (γw, γrn.walK.γc)
  iframe Hpn Hj

/-- I-W. **The node's non-empty log is the generation's floor-raise witness at the member** (`RestartSeam.hn.law`; WAL
lead 84): `seamQo` carries the conversion to `floorNz γf` (a restart's by the boot arm, a first start's through the
live pin at the node's own log). -/
theorem seams_hn (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    RestartSeam.hn.law (seams G π bl c d i L γw γd γf) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro i0 h γrn
  isimp only [seams, seamQo]
  iintro ⟨Hs, Hal, #Hb, #Hh, #Hconv⟩
  iframe Hs Hal Hb Hh Hconv

/-- I-W (WAL lead 84). **The member's start modes carry the generation's floor-raise witness**: `bornTicket_rmOpt`'s
`hHn : Ld.Hn ⊢ floorNz γf` at `Ld := (seams …).modeAt s c0` is `(seams_modeAt_hn …).le` (`rfl`). -/
theorem seams_modeAt_hn (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (s : Loc) (c0 : Nat) :
    ((seams G π bl c d i L γw γd γf).modeAt s c0).Hn = floorNz (GF := etcdDistGF) γf := rfl

/-- I-W. The generation's WAL bound is downward closed (`bornTicket_rmOpt`'s `hW`). -/
theorem seamLb_le (L : GooseLocalGS etcdDistGF) (γf : GName) (j k : Nat) (hjk : j ≤ k) :
    seamLb c d bl L γf k ⊢ seamLb c d bl L γf j := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold seamLb walLbF
  iintro (⟨%κ, #Hp, #Hl⟩ | ⟨%w0, #Hb, %hw⟩)
  · ileft
    iexists κ
    iframe Hp
    iapply (rnCommitLb_le κ.2 hjk) $$ Hl
  · iright
    iexists w0
    iframe Hb
    ipureintro
    exact ⟨fun md H m he i hi hm => Nat.le_trans hjk (hw.1 md H m he i hi hm), fun hj => hw.2 (by omega)⟩

instance seamLb_persistent (L : GooseLocalGS etcdDistGF) (γf : GName) (j : Nat) :
    Persistent (seamLb c d bl L γf j) := by
  unfold seamLb; infer_instance

instance seamLb_timeless (L : GooseLocalGS etcdDistGF) (γf : GName) (j : Nat) :
    Timeless (seamLb c d bl L γf j) := by
  unfold seamLb; infer_instance

/-- I-B, I-S, I-W. **The restart mode's removal supply at the member** (`SrvLent.rmOpt` at `(seams …).modeAt s c0`,
`startOk`'s middle conjunct): `bornTicket_rmOpt` at the born store, its ticket the mode's (`TkS`, `rfl`), its removal
facts `rmTB γf (seamLb γf)`, its own-snapshot evidence the seam's hook `srvSnapSd γsd γf` (the floor's arm), and its
commit receipt the generation's WAL bound (`Cb := seamLb γf`). -/
theorem seams_rmOpt (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (s : Loc) (c0 : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    SrvLent.rmOpt (GF := etcdDistGF) (some ((seams G π bl c d i L γw γd γf).modeAt s c0)) :=
  bornTicket_rmOpt (memberDataNU c d bl i) (image c d bl) sameImage L γd γf (seamLbStar c d i L γf)
    (fun j k h => walLbN_mono (memberNr c d i L) L γf j k h) _
    (letI : HeapGS .hasLC etcdDistGF := ⟨G, Robust.atCtxD L⟩;
      iprop(srvCfgFieldAddr s go!"DataDir" ↦□ (memberDataNU c d bl i).dd))
    (fun _ _ _ _ => rfl) (fun _ => .rfl)
    (fun ai => by
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      show monoNatLbOwn γf (uint.nat ai) ⊢ bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf ai
      unfold bkImage.srvSnapSd
      iintro #H
      iright
      iexact H)
    (fun _ => .rfl) .rfl

theorem seams_tkMono (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ s c0, SrvLent.TkMono ((seams G π bl c d i L γw γd γf).modeAt s c0) := by
  intro s c0 γB I J k k' hle
  simp only [seams, RestartSeam.modeAt, seamDM, restartDMB]
  iintro ⟨H, Hdd⟩
  iframe Hdd
  iapply (bornActive_mono (memberDataNU c d bl i) (image c d bl) sameImage L γd γf
    (seamLbStar c d i L γf) γB I k k' hle) $$ H

/-- I-S. The same member row used on the first start pins the snapshot
location across a restart, independently of its new storage registry. -/
theorem seams_mem (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName)
    (h : ∃ γs : GName, c.γ.snapLoc (memberIdD d i) = some γs) :
    ∀ (s : Loc) (γr : ReadNames) (c0 : Nat), γr.raft.raft = { c.γ with reg := r } →
      (seams G π bl c d i L γw γd γf).Mem s γr (memberIdD d i) c0 := by
  intro s γr c0 hr
  obtain ⟨γs, hs⟩ := h
  refine ⟨⟨r, hr⟩, ?_⟩
  change c.γ.snapLoc (memberIdD d i) = some ((c.γ.snapLoc (memberIdD d i)).getD 0)
  rw [hs]; rfl

/-- I-R. Obtain the read's log facts with raft state still in the owner's
hands. This runs inside the WAL invariant, before the durable handoff. -/
theorem seamLog_observe (L : GooseLocalGS etcdDistGF) (S : RaftState)
    (E : CoPset) (he : ↑srvClusterN ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    letI := srvStor (GF := etcdDistGF) c.γ
    isCluster (GF := etcdDistGF) c.γ.cl srvClusterN ∗ raftState c.γ.cl (memberIdD d i) S ⊢
      |={E}=> raftState c.γ.cl (memberIdD d i) S ∗ seamLog c L S := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) c.γ
  iintro ⟨#Hcl, Hs⟩
  imod raftState_committedAtTerm c.γ.cl (memberIdD d i) S srvClusterN E he $$ [$Hcl $Hs] with ⟨Hs, Hc⟩
  imod raftState_logViewE c.γ.cl (memberIdD d i) S srvClusterN E he $$ [$Hcl $Hs] with ⟨Hs, Hlog⟩
  imodintro
  iunfold seamLog
  iframe Hs Hc
  icases Hlog with ⟨%fp, %hf, %ho, Hlb⟩
  iexists fp
  iframe Hlb
  isplitr
  · ipureintro; exact hf
  ipureintro; exact ho.sublist (List.sublist_append_right ..)

/-- I-R, I-W. Compare the two committed prefixes *after* the backend has
chosen its applied index. No assumption that the entire boot batch was applied. -/
theorem seamLog_read (L : GooseLocalGS etcdDistGF) (S : RaftState) (σ : StorContents)
    (j : w64) (A : List EntryModel) (hi : uint.nat j = A.length)
    (hb : σ.b ≤ uint.nat j) (hc : uint.nat j ≤ σ.commit) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    letI := srvStor (GF := etcdDistGF) c.γ
    seamLog c L S ∗ wal.crashImageR c.γ.cl S σ ∗ srvRLogLb ⟨c.γ, [], W64 0⟩ A ⊢
      wal.stopImage c.γ.cl S σ j ∗
      ⌜ViewOkB (restartView c.γ S σ A) σ ∧
        (σ.ents.map EntryModel.ofM).Pairwise
          (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
        PlogWf S.base S.ents ∧ DurAgrees S (A.map EntryModel.toLE)⌝ ∗
      committedAtTerm c.γ.cl srvClusterN S.term S.commit := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) c.γ
  unfold seamLog wal.crashImageR srvRLogLb
  iintro ⟨⟨Hcat, %fp, %hf, %ordered, #Hcommit⟩, ⟨%hh, Hcert, Hold⟩, ⟨#Hl, -⟩⟩
  iframe Hcat
  obtain ⟨holds, hr⟩ := hh
  isplitl [Hcert Hold]
  · iapply (wal.stopImage_intro c.γ.cl S σ j holds hc hr); iframe Hcert Hold
  let l := A.map EntryModel.toLE
  ihave #Hl' : isCommittedLogLb c.γ.cl l $$ []
  · iExactEq Hl; rfl
  ihave %hcmp := isCommittedLogLb_agree c.γ.cl l (strip ((fp ++ S.ents).take (uint.nat S.commit))) $$ [$Hl' $Hcommit]
  ipureintro
  have hle : l.length ≤ uint.nat S.commit := by
    simp only [l, List.length_map]
    rw [← hi]
    exact Nat.le_trans hc holds.2.2.2.2.2.2.1
  have hd : l <+: strip ((fp ++ S.ents).take (uint.nat S.commit)) := by
    rcases hcmp with h | h
    · exact h
    · have hlen : (strip ((fp ++ S.ents).take (uint.nat S.commit))).length = uint.nat S.commit := by
        simp only [strip, List.length_map, List.length_take, Nat.min_eq_left hf.2.2]
      have hle' := h.length_le
      rw [h.eq_of_length (by omega)]; exact List.prefix_refl _
  have ha := replayDurAgrees S fp l hf.1 hf.2.1 hd
  refine ⟨?_, ?_, hf.2.1, ha⟩
  · have hl : (l.take σ.b).length = σ.b := by simp [l, Nat.min_eq_left (show σ.b ≤ A.length by omega)]
    have hv := viewOk_restart S σ (l.take σ.b) holds (by omega) (by omega)
      (durAgrees_prefix S _ l (List.take_prefix ..) ha)
    simpa only [restartView, srvLE, List.nil_append, l, List.map_take] using hv
  · have hs : σ.ents.Sublist S.ents := by
      rw [holds.2.2.1, RaftState.entsFrom]
      exact List.drop_sublist ..
    exact List.pairwise_map.mpr (ordered.sublist hs)

/-- I-W, I-S. The code handle still carries W33's persistent record.
Equality of the data store's generation name is unnecessary here since
the member fixes its snapshot-directory identity independently. -/
theorem seam_open_record (L : GooseLocalGS etcdDistGF) (γw γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    codeW c d bl i L γw γf ⊢ codeW c d bl i L γw γf ∗ (∃ g : GName, sdAtR γw g γf) ∗
      (∃ (γb : GName) (xc : CrashNames), storeBindR γw γb xc ∗ walPinF γf (γw, γb)) ∗ floorNz γf := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold codeW
  iintro ⟨Hw, Ha, %Hs, %S, %γb, %xc, #Hr, Hnz, #Hci, #Hb, #Hpn, #Hcm, #Hcv, #Hrows, #Hrec, #Hfz, #Hnm, #Hbp⟩
  isplitl
  · iframe Hw Ha
    iexists Hs, S, γb, xc
    iframe Hr Hnz Hci Hb Hpn Hcm Hcv Hrows Hrec Hfz Hnm Hbp
  iframe Hrec Hfz
  iexists γb, xc
  iframe Hb Hpn

/-- I-W. On the clean WAL arm (`newestRR γw p`), the history's snapshot index is bounded by the
read hard state's commit, yielding `walLbF walOf γf (uint.nat p.1)` from `codeW`'s persistent
`rnCommitLb` and `walPinF` without consuming `codeW`. -/
theorem codeW_newest_walLbF (L : GooseLocalGS etcdDistGF) (γw γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    codeW c d bl i L γw γf ⊢ codeW c d bl i L γw γf ∗
      □ (∀ p : w64 × w64, WalKeepR.newestRR γw p -∗ walLbF (P := skelP) walOf γf (uint.nat p.1)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold codeW
  iintro ⟨Hw, Ha, %Hs, %S, %γb, %xc, #Hr, Hnz, #Hci, #Hb, #Hpn, ⟨#Hlb, %hread⟩, #Hcv, #Hrows, #Hrec, #Hnm, #Hbp⟩
  isplitl
  · iframe Hw Ha
    iexists Hs, S, γb, xc
    iframe Hr Hnz Hci Hb Hpn Hlb Hcv Hrows Hrec Hnm Hbp
    ipureintro; exact hread
  ihave #Hat := WalKeepR.histSR_histAtR γw Hs S $$ Hr
  iintro !> %p Hnw
  iunfold WalKeepR.newestRR at Hnw
  icases Hnw with ⟨%Hs0, #Hat0, %hp⟩
  ihave %heq := WalKeepR.histAtR_agree γw Hs0 Hs $$ Hat0 Hat
  subst Hs0
  have hmem := walNewestPair_mem hp.symm
  have hle : uint.nat p.1 ≤ ((walRead Hs).getD walFresh).commit := by
    have hhs := walRead_hs_eq hread
    unfold StorContents.commit
    rw [hhs]
    unfold walValidSnaps at hmem
    simp only [↓reduceIte, List.mem_append, List.mem_singleton, List.mem_filterMap] at hmem
    rcases hmem with rfl | ⟨o, -, ho⟩
    · simp
    · cases o with
      | snap m al =>
        simp only at ho
        split at ho
        · cases ho; omega
        · cases ho
      | save _ _ => cases ho
      | drop _ => cases ho
  iunfold walLbF
  ileft
  iexists (γw, γb)
  iframe Hpn
  iunfold rnCommitLb at Hlb
  simp only
  iunfold rnCommitLb
  iapply monoNatLbOwn_le (uint.nat p.1) hle $$ Hlb

/-- I-S, I-M. Construct the receiver using only persistent directory evidence. -/
theorem seam_receive_store (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (g : DataGB) (hloc : ∃ γs, c.γ.snapLoc (memberIdD d i) = some γs) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := memberDataNU c d bl i;
    ⊢ memberReceipt (member c d bl i a) L γw γd -∗
      dataStoreB C (image c d bl) sameImage L g γd γf (seamLbStar c d i L γf) -∗
      snapDirInvH (config.snapDirOf C.dd) C.γsd (image c d bl L) (rmTB γf (seamLbStar c d i L γf)) -∗
      seamRecv c d bl i L γf := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ∀ j, Timeless (seamLbStar c d i L γf j) :=
    fun j => seamLbStar_timeless c d i L γf j
  intro C
  iintro Hm #Hst #Hd
  iunfold memberReceipt at Hm
  icases Hm with ⟨%γr, %γc, %γt, %γa, #Hm, #Hav⟩
  iunfold seamRecv
  isplitr
  · ipureintro
    obtain ⟨γs, hs⟩ := hloc
    change c.γ.snapLoc (memberIdD d i) = some ((c.γ.snapLoc (memberIdD d i)).getD 0)
    rw [hs]; rfl
  ihave #Hdir := snapDirInvH_bare _ _ _ _ $$ Hd
  let R := member c d bl i a
  ihave Hrecv := recv_store (memberDataNU c d bl i) (image c d bl) sameImage L g γd γf
    (seamLbStar c d i L γf) c.γ (R.RH L γw γr) (R.WH L γw) iprop(emp) iprop(emp)
    (memberIdD d i) γw γc γt γa 0 rfl $$ [] [] [] []
  · iExactEq Hm; rfl
  · iExactEq Hav; rfl
  · iExactEq Hst; rfl
  · iExactEq Hdir; rfl
  iExactEq Hrecv; rfl

/-- I-W, I-R, I-S. Combine the exact success row of the walk with the
armed vacancy kept by the caller. The backend path share is returned
unchanged. Its open code provides the install ticket at the actual inode. -/
theorem seams_facts_at {ι : Type} (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf r : GName) (x : DiskImage) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : cfg.DataDir' = (memberCfgD d i).DataDir')
    (Qd : ι → backend.BNames → Fs.Ino → backend.Data → IProp etcdDistGF)
    (Tk : ι → backend.BNames → Fs.Ino → Fs.Ino → w64 → IProp etcdDistGF)
    (takeTicket : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      ∀ z γB i0 J D, (∃ γs, c.γ.snapLoc (memberIdD d i) = some γs) →
        memberReceipt (member c d bl i a) L γw γd ∗ Qd z γB i0 D ⊢
          Tk z γB i0 J (metaIdx D) ∗ seamRecv c d bl i L γf) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (member c d bl i a).CodeR L γw (.image x) ∗ codeW c d bl i L γw γf ∗
      memberReceipt (member c d bl i a) L γw γd ⊢
      codeW c d bl i L γw γf ∗
      ∀ z : ι, restartFactsLaw { (seams G π bl c d i L γw γd γf) with
        Qb := seamQb c d bl i L γw γd γf (Qd z), Tk := Tk z } cfg { c.γ with reg := r } (memberIdD d i) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) c.γ
  haveI : Persistent (memberReceipt (member c d bl i a) L γw γd) := by
    unfold memberReceipt memberInvU snapAvailR
    infer_instance
  iintro ⟨Hr, Hw, #Hm⟩
  icases seam_open_record c d bl i L γw γf $$ Hw with ⟨Hw, #Hrec, #Hpin, #Hfz⟩
  iframe Hw
  ihave Hvac : iprop(∃ (γb : GName) (xc : CrashNames), storeBindR γw γb xc ∗ nodeVacantA c.γ.cl (memberIdD d i) xc) $$ [Hr]
  · dsimp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realCodeR]
    icases Hr with ⟨%γb, %xc, #Hb, Hv, -⟩
    iexists γb, xc
    isplitr
    · iExactEq Hb; rfl
    iExactEq Hv; rfl
  iintro %z
  iunfold restartFactsLaw
  iintro %i0 %h %σ %Hs %j %A %D %γB %J HQ Hp Hlc
  ihave Hlc2 := lc_weaken 2 (by decide) $$ Hlc
  isimp only [seamQb, seamWI, seamDM, restartDMB] at HQ
  icases HQ with ⟨%hidx, #HA, ⟨%w, %S, %γf', %hwo, Hpend, Hlog, Harea⟩, HQd, -, Hdir⟩
  iunfold ksSnapDir at Hdir
  icases Hdir with ⟨%γs, %hsl, Hdir⟩
  icases takeTicket z γB i0 J D ⟨γs, hsl⟩ $$ [$Hm $HQd] with ⟨Hticket, Hrecv⟩
  isimp only [← hidx.1] at Hticket
  obtain ⟨-, hi, hb, hj⟩ := hidx
  ihave ⟨Hpend, #Himg, %hff⟩ : iprop(seamPending c d bl i L γw γf' h σ S ∗ wal.crashImageR c.γ.cl S σ ∗ ⌜γf = γf'⌝) $$ [Hpend]
  · iunfold seamPending at Hpend
    icases Hpend with ⟨%Hs0, %S0, %γs, %wa, Hi, Hr, Hg, #Hsd, Hbind, Ha, Hinv, Hw', Hpin, He, #Himg, Hfix, Hfull⟩
    isplitl
    · iunfold seamPending
      iexists Hs0, S0, γs, wa
      iframe Hi Hr Hg Hsd Hbind Ha Hinv Hw' Hpin He Himg Hfix Hfull
    isplitr
    · iexact Himg
    icases Hrec with ⟨%g, #Hsd0⟩
    icases Hsd with ⟨%g', #Hsd1⟩
    ihave %heq := sdAtR_agree γw g γf g' γf' $$ Hsd0 Hsd1
    ipureintro; exact heq.2
  subst γf'
  icases seamLog_read c L S σ j A hi hb hj $$ [$Hlog $Himg $HA] with ⟨Hstop, %hs, Hcat⟩
  imodintro
  iexists S
  isimp only [seams, seamPr, seamQs, seamDM, restartDMB]
  iframe Hstop Hcat Hp Hticket Harea Hrec Hpin
  isplitr
  · ipureintro; exact hs
  isplitl [Hvac Hlc2 Hpend Hrecv]
  · iframe Hrecv
    iunfold seamBasePr
    iframe Hvac Hlc2 Hpend Hfz
    ipureintro; exact hwo.2.2.2
  iexists γs
  isplitr
  · ipureintro; exact hsl
  rw [hc]
  iExactEq Hdir; rfl

/-- I-R, I-S. The plain restart has just one choice of receipt. -/
theorem seams_facts (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf r : GName) (x : DiskImage) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : cfg.DataDir' = (memberCfgD d i).DataDir') :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (member c d bl i a).CodeR L γw (.image x) ∗ codeW c d bl i L γw γf ∗
      memberReceipt (member c d bl i a) L γw γd ⊢
      codeW c d bl i L γw γf ∗
      restartFactsLaw (seams G π bl c d i L γw γd γf) cfg { c.γ with reg := r } (memberIdD d i) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let DM := seamDM c d bl i L
  have takeTicket : ∀ (_z : Unit) γB i0 J D, (∃ γs, c.γ.snapLoc (memberIdD d i) = some γs) →
      memberReceipt (member c d bl i a) L γw γd ∗ DM.Qd γd γf γB i0 D ⊢
        DM.Tk γd γf γB i0 J (metaIdx D) ∗ seamRecv c d bl i L γf := by
    intro _ γB i0 J D hloc
    haveI : Persistent (memberReceipt (member c d bl i a) L γw γd) := by
      unfold memberReceipt memberInvU snapAvailR
      infer_instance
    iintro ⟨#Hm, HQd⟩
    isimp only [DM, seamDM, restartDMB, bornRunCode] at HQd
    icases HQd with ⟨⟨%g, %u, %pin, %hg, #Hst, Hv, #Hbk⟩, -, #Hd⟩
    ihave Hrecv := seam_receive_store c d bl i a L γw γd γf g hloc $$ Hm Hst Hd
    iframe Hrecv
    simp only [DM, seamDM, restartDMB, bornActive]
    isplitl [Hv]
    · iexists (none : Option GName)
      iunfold bornRunCode
      iexists g, u, pin
      iframe Hst Hv Hbk
      ipureintro; exact hg
    iunfold memberReceipt at Hm
    icases Hm with ⟨%γr, %γc, %γt, %γa, #Hmi, #Hav⟩
    let R := member c d bl i a
    iunfold bornMember
    iexists (R.RH L γw γr), (R.WH L γw), iprop(emp), iprop(emp), R.id, γw, γc, γt, γa
    isplitr
    · iExactEq Hmi; rfl
    iExactEq Hav; rfl
  iintro H
  icases seams_facts_at c d bl i π a L γw γd γf r x cfg hc
    (fun _ => DM.Qd γd γf) (fun _ => DM.Tk γd γf) takeTicket $$ H with ⟨Hw, Hfacts⟩
  iframe Hw
  ispecialize Hfacts $$ %()
  iExactEq Hfacts; rfl

/-- I-R, I-S. W33's persistent member row reaches the restart walk. -/
theorem seam_code_rows (L : GooseLocalGS etcdDistGF) (γw γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    codeW c d bl i L γw γf ⊢ codeW c d bl i L γw γf ∗ memberRowsD c d bl i := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold codeW
  iintro ⟨Hw, Ha, %Hs, %S, %γb, %xc, #Hr, Hnz, #Hci, #Hb, #Hpn, #Hcm, #Hcv, #Hrows, #Hrec, #Hnm, #Hbp⟩
  isplitl
  · iframe Hw Ha
    iexists Hs, S, γb, xc
    iframe Hr Hnz Hci Hb Hpn Hcm Hcv Hrows Hrec Hnm Hbp
  iexact Hrows

/-- I-W, I-B. Compare a recovered backend's provenance with the
pending store's authority. The discarded binding identifies the counter,
while W33's conversion accepts either arm of the WAL lower bound. -/
theorem seamProvenance (L : GooseLocalGS etcdDistGF) (γw γb γf : GName) (xc : CrashNames)
    (Hs : WalHist) (r : Option Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    storePendingR γw Hs ∗ storeBindR γw γb xc ∗
      (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j) ∗
      (□ ∀ j, ⌜r = some j⌝ → seamLb c d bl L γf j) ⊢
      storePendingR γw Hs ∗ ⌜∀ j, r = some j → j ≤ ((walRead Hs).getD walFresh).commit⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Hp, #Hb, #Hcv, #Hlb⟩
  cases r with
  | none =>
    iframe Hp
    ipureintro; simp
  | some j =>
    iunfold storePendingR at Hp
    icases Hp with ⟨Ha, %γb', %xc', #Hb', Hauth⟩
    ihave %he := storeBindR_agree γw γb γb' xc xc' $$ Hb Hb'
    obtain ⟨rfl, rfl⟩ := he
    ihave #Hj : walLbF (P := skelP) walOf γf j $$ []
    · ispecialize Hlb $$ %j %rfl
      iExactEq Hlb; rfl
    ihave #Hcommit := Hcv $$ %j Hj
    iunfold rnCommitLb at Hcommit
    ihave %hle := monoNatLbOwn_valid γb 1 _ j $$ Hauth Hcommit
    isplitl
    · iunfold storePendingR
      iframe Ha
      iexists γb, xc
      iframe Hb Hauth
    ipureintro
    intro k hk
    exact Option.some.inj hk ▸ hle.2

/-- I-R, I-CU. Observe the certified log after catch-up while retaining
the old state until the armed node consumes it. A raised commit uses
the old log at the certified entry. A replacement uses its full prefix. -/
theorem seamLog_catch (L : GooseLocalGS etcdDistGF) (S T : RaftState)
    (E : CoPset) (he : ↑srvClusterN ⊆ E) (hb : 0 < c.γ.cl.bootLen) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    letI := srvStor (GF := etcdDistGF) c.γ
    isCluster (GF := etcdDistGF) c.γ.cl srvClusterN ∗ raftState c.γ.cl (memberIdD d i) S ∗
      seamStart c L S T ⊢ |={E}=> raftState c.γ.cl (memberIdD d i) S ∗ seamLog c L T ∗
        ⌜1 ≤ uint.Z T.commit → 1 ≤ uint.Z T.term⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) c.γ
  iintro ⟨#Hcl, Hs, Hstart⟩
  imod seamLog_observe c d i L S E he $$ [$Hcl $Hs] with ⟨Hs, Hlog⟩
  iunfold seamStart at Hstart
  icases Hstart with (%hs | ⟨%l, %ci, %e, %rt, %k, %hf, #Hlb, #Hcat⟩)
  · subst T
    icases raftState_termPos c.γ.cl (memberIdD d i) S hb $$ Hs with ⟨Hs, %hpos⟩
    imodintro
    iframe Hs Hlog
    ipureintro; exact hpos
  obtain ⟨hi, hi64, hl, -, -, hk, hr, rfl⟩ := hf
  iunfold seamLog at Hlog
  icases Hlog with ⟨#Hold, %fp, %hfp, %hord, #Hpre⟩
  imod bootCommit_view c.γ.cl srvClusterN E he l ci e rt k hi hi64 hl hk hr $$
    [$Hcl $Hlb $Hcat] with ⟨%hle, #Hnew, %F, %hF, #HF⟩
  let t := if uint.Z S.term < uint.Z rt then rt else S.term
  have ht : 1 ≤ uint.Z t := by
    have hp : 1 ≤ uint.Z rt := by word
    unfold t; split <;> omega
  have hci : uint.nat (W64 ci) = ci := by word
  ihave #Hcommit : committedAtTerm c.γ.cl srvClusterN t (W64 ci) $$ []
  · unfold t
    split
    · iexact Hnew
    · iapply committedAtTerm_mono_term c.γ.cl srvClusterN rt S.term (W64 ci) S.commit (by omega) $$ Hnew Hold
  iunfold seamLog
  simp only [raftBootFix, if_pos hle]
  by_cases hA : plogTermAt S.base S.ents (W64 ci) = some e.term
  · simp only [if_pos hA]
    by_cases hlt : uint.nat S.commit < ci
    · simp only [if_pos hlt]
      imod raftState_bootFixLog c.γ.cl srvClusterN E he (memberIdD d i) S l ci e rt k hi hi64 hl hk hr hA
        $$ [$Hcl $Hlb $Hcat $Hs] with ⟨Hs, %B, %hB, #HB⟩
      imodintro
      iframe Hs Hcommit
      isplitr
      · iexists B
        rw [hci]
        iframe HB
        isplitr
        · ipureintro; exact ⟨hB.1, hfp.2.1, hB.2⟩
        ipureintro; exact hord
      ipureintro; exact fun _ => ht
    · simp only [if_neg hlt]
      ihave #Hsame : committedAtTerm c.γ.cl srvClusterN t S.commit $$ []
      · unfold t
        split
        · iapply committedAtTerm_mono_term c.γ.cl srvClusterN S.term rt S.commit k (by omega) $$ Hold Hcat
        · iexact Hold
      imodintro
      iframe Hs Hsame
      isplitr
      · iexists fp
        iframe Hpre
        isplitr
        · ipureintro; exact hfp
        ipureintro; exact hord
      ipureintro; exact fun _ => ht
  · simp only [if_neg hA, List.append_nil]
    have hlen : F.length = ci := by have := hF.1; word
    imodintro
    iframe Hs Hcommit
    isplitr
    · iexists F
      rw [hci, show F.take ci = F by rw [← hlen, List.take_length]]
      iframe HF
      isplitr
      · ipureintro
        refine ⟨hF, ?_, Nat.le_of_eq hlen.symm⟩
        intro j e he; simp at he
      ipureintro; exact List.Pairwise.nil
    ipureintro; exact fun _ => ht

/-- I-R, I-W. Observe the initial state from the actual pending store.
The allocation half rules out the running owner. The live step rules
out the crash branch and supplies one credit to open the store. -/
theorem seamLog_pending (L : GooseLocalGS etcdDistGF) (γw : GName)
    (a : WalA etcdDistGF) (sd : w64 → IProp etcdDistGF) (Hs : WalHist) (S T : RaftState) (hb : 0 < c.γ.cl.bootLen)
    (E : CoPset) (hE : ↑srvClusterN ⊆ E) (hW : ↑walStoreRN ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    letI := srvStor (GF := etcdDistGF) c.γ
    storeInvR a γw c.γ.cl (memberIdD d i) sd (c.γ.snapLoc (memberIdD d i)) ∗ histSR γw Hs S ∗ allocPendR γw (1 : Qp).half ∗
      notCrashed (hC := L.goose_crashGS) ∗ £ 1 ∗ isCluster c.γ.cl srvClusterN ∗ seamStart c L S T ⊢ |={E}=>
        notCrashed (hC := L.goose_crashGS) ∗ allocPendR γw (1 : Qp).half ∗ seamLog c L T ∗
          ⌜1 ≤ uint.Z T.commit → 1 ≤ uint.Z T.term⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) c.γ
  iintro ⟨#Hinv, #Hhist, Hp, Hnc, Hlc, #Hcl, Hstart⟩
  have hC : (↑srvClusterN : CoPset) ⊆ E ∖ ↑walStoreRN := by
    have hd : (↑srvRaftN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨hE p hp, fun hw => hd p ⟨srvClusterN_sub p hp, hw⟩⟩
  iunfold storeInvR at Hinv
  imod inv_acc hW $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with (Hcore | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeCoreR at Hcore
  icases Hcore with ⟨%p, %Hs', %S', %γsh, %mid, %mcid, %Hcur, %m, Hbody, #Hown, Hraft⟩
  iunfold storeCoreTR at Hbody
  icases Hbody with ⟨Hrep, #Hsr, #Hgs, Hct, Hpin⟩
  icases histSR_agree γw _ _ _ _ $$ Hhist Hsr with %he
  obtain ⟨rfl, rfl⟩ := he
  iunfold storeRaftR at Hraft
  icases Hraft with (⟨Hrs, Hpend⟩ | ⟨-, Ha, -⟩)
  rotate_left
  ·
    iexfalso
    iapply allocPendR_allocatedR γw _ $$ Hp Ha
  imod seamLog_catch c d i L S T _ hC hb $$ [$Hcl $Hrs $Hstart] with ⟨Hrs, Hlog⟩
  imod Hclose $$ [Hrep Hct Hpin Hrs Hpend] with -
  · inext
    ileft
    iunfold storeCoreR
    iexists p, Hs, S, γsh, mid, mcid, Hcur, m
    iframe Hown
    isplitr [Hrs Hpend]
    · iunfold storeCoreTR
      iframe Hrep Hsr Hgs Hct Hpin
    · iunfold storeRaftR
      ileft
      iframe
  imodintro
  iframe Hnc Hp Hlog

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
