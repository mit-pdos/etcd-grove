/- I-W, I-CU. The X04 pending WAL through catch-up and reopen. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCatchUpViewLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts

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
      w = walAbsOfHist h.md H m ∧ σ = walLastRead w ∧
      (m < H.length → (Robust.walNz (H.take m)).length < (Robust.walNz H).length)⌝ ∗
    storeInvR h.toWalA γw c.γ.cl (memberIdD d i) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (c.γ.snapLoc (memberIdD d i)) ∗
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
      | some md => ∃ B al, H = B ++ [.snap md al] ∧ walRead B = some σ ∧ walNoDangling B ∧ m = H.length⌝ ∗
    seamOwner c d bl i L cfg γw h w S σ H m ∗ storage.walOpen h 1 ∗ walPurgeRight h ∗
    (letI := h.W; iprop(⌜m < H.length⌝ → WalFs.walLenLb h.w h.dir h.γ.inc H.length)))

/-- I-W. The unlocked token and the half call permission replace the
open and purge rights during reopen. The disk owner stays installed. -/
def seamClosed (γw : GName) (w : WalAbs) (S : RaftState) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (h : WalH etcdDistGF) (H : WalHist),
    ⌜walNeedsDrop H = false⌝ ∗ seamOwner c d bl i L cfg γw h w S (walLastRead w) H H.length ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
     iprop(WalFs.walUnlockedTok ∗ Fs.osCallPerm (L := atCtx L) (Fs.callKey h.R h.dir) (1 : Qp).half)))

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
  iexists h.toWalA, (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf), (c.γ.snapLoc (memberIdD d i)), Hs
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


/-- I-W. Closing at the whole abstract mark is safe because a lagging
raw mark in this handle always has a writing suffix. -/
theorem seam_synced_end (md md' : Robust.WalMeta) (B : List StorContents) (H : WalHist) (m : Nat)
    (ha : WalAbs.made md B B.length = walAbsOfHist md' H m) (hm : m ≤ H.length)
    (hw : m < H.length → (Robust.walNz (H.take m)).length < (Robust.walNz H).length) :
    m = H.length := by
  simp only [walAbsOfHist, WalAbs.made.injEq] at ha
  obtain ⟨_, rfl, hmark⟩ := ha
  rw [Robust.walReadsOf_length] at hmark
  exact Nat.le_antisymm hm (Nat.le_of_not_gt fun h => (Nat.ne_of_lt (hw h)) hmark.symm)

/-- I-W. A second open without a write cannot append another drop. -/
theorem seam_drop_clean (H : WalHist) : walNeedsDrop (walRestartHist H) = false := by
  unfold walRestartHist
  split
  · simp [walNeedsDrop, walNeedsDropFrom]
  · next h => exact Bool.eq_false_iff.mpr h

/-- I-W, I-CU. Use the open's real synced lower bound to advance the
pending owner past a possible drop. Preserve the read and its original
generation, and expose a synchronized abstract state at the handle's
metadata. The image here is W33's crash image, before catch-up. -/
theorem seam_open_owner (E : CoPset) (hW : ↑walStoreRN ⊆ E) (hE : ↑walHistKN ⊆ E ∖ ↑walStoreRN)
    (γw γf g γb : GName) (xc : CrashNames) (S : RaftState) (Hs : WalHist)
    (wl : Loc) (pair : w64 × w64) (md : Robust.WalMeta) (hnz : Robust.walNz Hs ≠ []) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    sdAtR γw g γf ∗ storeBindR γw γb xc ∗ histSR γw Hs S ∗ allocPendR γw (1 : Qp).half ∗
      walWOR (memberWalLoc (memberNameD d i)) c.γ.cl (memberIdD d i)
        (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (c.γ.snapLoc (memberIdD d i)) cfg γw wl pair md ∗
      wal.crashImageR c.γ.cl S ((walRead Hs).getD walFresh) ∗ notCrashed (hC := L.goose_crashGS) ⊢
    |={E}=> notCrashed (hC := L.goose_crashGS) ∗
      ∃ (B : List StorContents) (σ : StorContents),
        (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)).WOw γw wl (.made md B B.length) S σ ∗
        ⌜walRead Hs = some σ ∧ σ = walLastRead (.made md B B.length) ∧
          σ.base = entryID.mk pair.2 pair.1⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  haveI : ∀ j, Timeless (sd j) := by intro j; unfold sd bkImage.srvSnapSd snapSaved; infer_instance
  iintro ⟨#Hsd, #Hb, #Hr, Hp, Ho, #Hi, Hnc⟩
  iunfold walWOR at Ho
  icases Ho with ⟨%a, %h, %σ, %mid, %cid, %Hs', %q, %he, #Hinv, #Hkeep, #Hh, Hpin, Hw, Hok, Harea, %γs, #Hgs, #Hlb, ⟨#Hown, #HlenLb⟩⟩
  ihave #Hat := histSR_histAtR γw Hs S $$ Hr
  icases histAtR_agree γw Hs Hs' $$ Hat Hh with %heq
  subst Hs'
  obtain ⟨rfl, rfl, _, hpair⟩ := he
  icases (wal.restartOkL_share cfg mid cid wl h σ Hs).1 $$ Hok with
    ⟨Hop, Hpur, %hw, %hr, -, %hdir, #Hsyn, -⟩
  let H := walRestartHist Hs
  have hrd : walRead H = some σ := by rw [walRead_restartHist]; exact hr
  have hb := walReadCut_base (by rw [walReadCut_zero]; exact hr : walReadCut Hs 0 = some σ) hpair
  have hrw : σ = walLastRead (walAbsOfHist h.md H H.length) := by
    rw [walLastRead, Robust.walAbsOfHist_contents h.md H.length (walNz_restartHist_ne hnz) hrd]
    rfl
  let B := Robust.walReadsOf H
  have hw' : WalAbs.made h.md B B.length = walAbsOfHist h.md H H.length := by
    simp [B, walAbsOfHist]
  isimp only [hr, Option.getD_some] at Hi
  iunfold wOfR at Hw
  isimp only [↓reduceIte] at Hw
  imod storeR_sync E hW hE h γs γw c.γ.cl (memberIdD d i) sd H Hs.length $$
    Hinv Hgs Hown Hlb Hsyn Hnc Hp Hpin Hw with ⟨Hnc, Hp, Hpin, Hw⟩
  imodintro
  iframe Hnc
  iexists B, σ
  rw [hw']
  isplitl
  · iapply seam_open_wrap c d bl i L cfg γw wl _ S σ
    iframe Hp
    iunfold seamOpen
    iexists h, H, H.length
    iframe Hop Hpur
    isplitr
    · ipureintro; exact ⟨hw, seam_drop_clean Hs⟩
    isplitl
    · iunfold seamOwner
      iexists γf, γs, g, γb, xc, Hs, q
      isplitr
      · ipureintro; exact ⟨hdir, Nat.le_refl _, hrd, rfl, hrw, fun h => (Nat.lt_irrefl _ h).elim⟩
      iframe Hinv Hr Hgs Hsd Hb Hown Hlb Hw Hpin Hkeep Harea Hsyn
      iexists S
      iframe Hi
      iunfold seamStart
      ileft; ipureintro; rfl
    iintro %h
    exact (Nat.lt_irrefl _ h).elim
  ipureintro
  exact ⟨hr, hrw, hb⟩

/-- I-W, I-CU. At C12 exit the record's metadata pointer and the
synchronized abstract mark identify the handle's IDs and the complete
raw mark. Keep the physical open separate from the pending owner's
half, exactly as required by the constructor and its later handoff. -/
theorem seam_rows_owner (γw : GName) (v : bootstrappedWAL) (w : WalAbs) (S : RaftState)
    (cid : w64) (hm : walMetaAt w (memberIdD d i) cid) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    catchUpRecord (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)) γw v w S ∗
      v.meta' ↦□ snapshotMetadata.mk (memberIdD d i) cid ⊢
      ∃ (h : WalH etcdDistGF) (Hs : WalHist) (γf : GName) (S' : RaftState),
        wal.restartOkL cfg (memberIdD d i) cid v.w' h (walLastRead w) Hs ∗
        (∃ qp, walAreaHeld h.toWalA qp) ∗ walRecRows (memberIdD d i) cid (walLastRead w) v ∗
        ⌜v.w' = h.w ∧ walRead Hs = some (walLastRead w) ∧ walReadFacts (walLastRead w)⌝ ∗
        seamPending c d bl i L γw γf h (walLastRead w) S' ∗
        WalU.walAreaKeepU (memberWalLoc (memberNameD d i)) h.toWalA := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [catchUpRecord, catchUpStore, seamCatch, seamOpen]
  iintro ⟨⟨⟨%a, %sd, %sloc, %Hs, -, -, Hp, ⟨%h, %H, %m, %hw, Ho, Hop, Hpur, -⟩, -⟩, Hrows⟩, #Hmeta⟩
  iunfold seamOwner at Ho
  icases Ho with ⟨%γf, %γs, %g, %γb, %xc, %Hs0, %q, %hr, #Hi, #Hr, #Hgs, #Hsd, #Hb, #Hown, #Hhlb,
    Hw, Hpin, #Hkeep, Harea, #Hsyn, %S', Hfix, #Himg⟩
  obtain ⟨hdir, hle, hread, he, -, hstrict⟩ := hr
  obtain ⟨B, hb⟩ := hm
  have hmk := seam_synced_end _ _ _ _ _ (hb.symm.trans he) hle hstrict
  subst m
  have hmd : h.md = walMetaEnc (memberIdD d i) cid := (WalAbs.made.inj (hb.symm.trans he)).1.symm
  obtain ⟨hwl, hclean⟩ := hw
  change walNeedsDrop H = false at hclean
  icases crashK.crashImageR_facts c.γ.cl S' (walLastRead w) $$ Himg with ⟨-, %hf⟩
  iexists h, H, γf, S'
  isplitl [Hop Hpur]
  · iapply (wal.restartOkL_share cfg (memberIdD d i) cid v.w' h (walLastRead w) H).2
    rw [walRestartHist_noDrop hclean]
    iframe Hop Hpur Hsyn
    iunfold walMetaIs
    ipureintro; exact ⟨hwl, hread, hmd, hdir, hf⟩
  isplitl [Harea]
  · iexists q; iexact Harea
  isplitl [Hrows]
  · iunfold walRecRows
    iunfold walRecRowsC at Hrows
    icases Hrows with ⟨Hsnap, Hrest⟩
    iframe Hsnap Hmeta Hrest
  isplitr
  · ipureintro; exact ⟨hwl.symm, hread, hf⟩
  iframe Hkeep
  iunfold seamPending
  iexists Hs0, S, γs, w
  iframe Hi Hr Hgs Hp Hown Hw Hpin Himg Hfix
  isplitr
  · iexists g; iexact Hsd
  isplitr
  · iexists γb, xc; iexact Hb
  isplitr
  · ipureintro; rfl
  iexists H
  iframe Hhlb Hsyn
  ipureintro; exact ⟨hread, he, hclean⟩

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
