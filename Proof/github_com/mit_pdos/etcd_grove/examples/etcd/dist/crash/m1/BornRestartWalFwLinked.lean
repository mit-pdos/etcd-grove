/- Lean-first (no Rocq counterpart).

**W06's WAL scan at the restart store** (I-W, I-S; T3-open lead 6, 2026-12-13; the coordinator's decision (b) on
`t3/post-w06be-1.md`): `recoverSnapshot`'s `wal.ValidSnapshotEntries(cfg.Logger, cfg.WALDir())` at the member's
restart image, in the restart walk's form `walR.ValidSnapshotEntries.spec` (`restart/Ops.lean`, the shape
`dataR.bootstrapBackend.spec`'s post uses: `□ (newestR ∨ tornR)`, the newest pair certified by `SD` or, on a torn WAL,
at most the opened backend's index), at `seamWI` (`skel/RestartSeamsLinked.lean`), from the restart store's scan
`walKeepR_vse_linked` (`real/WalKeepRVseLinked.lean`, post `scanResultR`). Consumer: agy-1's restart
`bootstrapBackend` at the born store (W06's `hBackend`).

One stated premise, **`restartTornScan.law`** (O3 of the post): a torn scan's newest pair `s` (`tornScanR`: a snapshot
record of the pre-crash history `H0`) is certified by the snapshot hook (`SDK srvSnapSd`: its `.snap.db` saved, or the
floor at or above it) or at most the opened backend's stored index (`bootMetaAt`). It is the server's `?` torn law
`wal.ValidSnapshotEntries.tornLaw` (`ValidSnapshotEntriesTorn.lean`: etcd's order for the writers of snapshot records)
stated over the restart store's scan instead of the files form `walFilesRTI`; untrusted (a premise of an open hole),
its producer the WAL's redesign of the torn post over `H0` with the server's facts on its snapshot records.

Linking tier (it uses `walKeepR_vse_linked` and `seamWI`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepRVseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalTornCert

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage SDK)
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

/-- (I-W, I-S) **The torn law at the restart store's scan** (see the module docstring; O3): at the generation `L` and
every floor name `γf`, a torn scan's newest pair `s` is certified by the member's snapshot hook at `γf`, or at most
the stored index of a backend whose boot-window meta reads are held. Untrusted premise; producer: the WAL's torn post
over the pre-crash history with the server's snapshot-record facts. -/
def restartTornScan.law (L : GooseLocalGS etcdDistGF) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ∀ (γf γw : GName) (l : List (w64 × w64)) (s : w64 × w64) (γA : ApplyNames) (γB : backend.BNames)
    (P : backend.BParams) (blk : Loc) (be : GoInterface),
    walNewestPair l = some s →
    tornScanR (GF := etcdDistGF) γw l s ∗ bootMetaAt γA γB P blk be ⊢
      SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat s.1) ∨
        ⌜uint.nat s.1 ≤ uint.nat γA.m0.1⌝

variable (a : Inputs) (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)

/-- (I-W, I-S) **`wal.ValidSnapshotEntries` at the member's restart image, in the restart walk's form** (see the
module docstring): from the restart store's scan, the code handle back, and on success the records with the
store's valid pairs (or its torn record), the newest pair's certificate `R.SD` (the realization's `SDK srvSnapSd`)
or, torn, its bound by the opened backend's index, by `restartTornScan.law`. -/
theorem restart_wal_vse (hc : (member c d bl i a).cfgOk cfg) (hT : restartTornScan.law c d bl i L) :
    walR.ValidSnapshotEntries.spec (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg) cfg
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; snapSaved (memberDataNU c d bl i).γsd) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γd γf m
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, seamWI]
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
  have hdir : cfg.DedicatedWALDir' = (memberWalLoc (memberNameD d i)).dir := hc.2
  iintro %Φ ⟨#Hpkg, #Hlg, -, Hc, #Hm⟩ HΦ
  iunfold codeW at Hc
  icases Hc with ⟨⟨%n, Hc⟩, Hrest⟩
  rw [hdir]
  wp_apply (walKeepR_vse_linked (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl (memberIdD d i) sd
      cfg.Logger' γw) $$ [Hc] as %sl %err ⟨Hc, Hr⟩
  · try iframe Hpkg
    try iframe Hlg
    iunfold walCodeR
    iexists n
    iexact Hc
  iapply HΦ
  isplitl [Hc Hrest]
  · iunfold codeW
    isimp only [memberClD, memberClOf]
    iframe Hrest
    iunfold walCodeR at Hc
    iexact Hc
  iunfold scanResultR at Hr
  icases Hr with (%he | ⟨%he, %ps, Hps, %l, #Hsn, Hrec, Hnw⟩)
  · ileft; ipureintro; exact he
  iright
  isplitr
  · ipureintro; exact he
  iexists ps
  iframe Hps
  iexists l
  iframe Hsn Hrec
  icases Hnw with (%hn | ⟨%s, %hs, Hsd⟩)
  · ileft; ipureintro; exact hn
  iright
  iexists s
  isplitr
  · ipureintro; exact hs
  icases Hsd with (#Hsd | Ht)
  · ileft
    iunfold realSD
    imodintro
    iexact Hsd
  icases Hm with ⟨%γA, %γB, %P, %blk, %be, %hm, #Hmeta⟩
  iunfold tornScanR at Ht
  icases Ht with ⟨#Htr, Ht⟩
  ihave Hor := hT γf γw l s γA γB P blk be hs $$ [Ht]
  · isplitl [Ht]
    · iunfold tornScanR
      iframe Htr Ht
    iexact Hmeta
  icases Hor with (#Hsd | %hle)
  · ileft
    iunfold realSD
    imodintro
    iexact Hsd
  iright
  isplitr
  · imodintro
    iexact Htr
  ileft
  ipureintro
  rw [← hm]
  exact hle

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage SDK)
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

/-- (I-S, I-B; named interface, MOVED from `restartTornScan.law`, WI-2 (c)) **The floor bound at the record's floor
name**: a certificate `QF γf x` of the member's cross-generation form, with the boot-window meta reads of an opened
backend, is `x`'s `.snap.db` saved or at most the backend's stored index. Producer: `srvKB` at each crash, with
agy-1's `QF` tying `γf` to a floor recorded before this boot (without the tie it is refutable: `bootMetaAt` is
persistent, so an old boot's `γA` meets a later generation's floor). -/
def restartFloorBound.law (L : GooseLocalGS etcdDistGF) (QF : GName → w64 → IProp etcdDistGF) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ∀ (γf : GName) (x : w64) (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (blk : Loc) (be : GoInterface),
    □ QF γf x ∗ bootMetaAt γA γB P blk be ⊢ snapSaved (memberDataNU c d bl i).γsd x ∨ ⌜uint.nat x ≤ uint.nat γA.m0.1⌝

/-- I-W, I-S. At a scan with the persistent record, the WAL supplies the certificate
through `tornPreCert_law_holds`. Only the relation between its floor and the opened
backend remains a premise here. (WAL lead 45) The conclusion is the three-arm target of the floor law's restatement
(codex-1 #92 7678098866, WAL lead 43's interface): the walk's floor `γf`'s certificate `SDK (srvSnapSd γsd γf)`, the
bare saved fact, or at most the opened backend's index; the present two-arm law reaches only the last two. -/
theorem restartTornScanP (L : GooseLocalGS etcdDistGF) (QF : GName → w64 → IProp etcdDistGF)
    (hF : restartFloorBound.law c d bl i L QF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (γf γw : GName) (l : List (w64 × w64)) (s : w64 × w64) (γA : ApplyNames) (γB : backend.BNames)
      (P : backend.BParams) (blk : Loc) (be : GoInterface),
      walNewestPair l = some s →
      tornScanRP γw l s (memberClD c d bl).γ.cl QF ∗ bootMetaAt γA γB P blk be ⊢
        SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat s.1) ∨
          snapSaved (memberDataNU c d bl i).γsd s.1 ∨ ⌜uint.nat s.1 ≤ uint.nat γA.m0.1⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γf' γw l s γA γB P blk be hs
  iintro ⟨Ht, #Hm⟩
  iright
  ihave ⟨%γf, #Hc⟩ := tornScanRP_cert tornPreCert_law_holds γw l s _ QF hs $$ Ht
  iunfold SDK at Hc
  icases Hc with (%h0 | ⟨%x, %hx, #Hq⟩)
  · iright; ipureintro; omega
  · have hxs : x = s.1 := by word
    subst hxs
    iapply (hF γf s.1 γA γB P blk be)
    iframe Hm; iexact Hq

/-- (I-W, I-S) The restart store's scan result (`scanResultR`) with its torn witness also carrying the store's record
at the scan's own area and history (`tornScanRP`, at the member's cluster and `QF`). -/
def scanResultRP (L : GooseLocalGS etcdDistGF) (QF : GName → w64 → IProp etcdDistGF) (γw : GName)
    (sd : w64 → IProp etcdDistGF) (sl : GoSlice) (err : GoInterface) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(⌜err ≠ GoInterface.nil⌝ ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
      ∃ l : List (w64 × w64), □ (snapsRR γw l ∨ tornRR γw) ∗
        ([∗list] p; it ∈ ps; l, recRR γw p it.1 it.2) ∗
        (⌜walNewestPair l = none⌝ ∨
          ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
            (SDK sd (uint.nat s.1) ∨ tornScanR γw l s ∗ tornScanRP γw l s (memberClD c d bl).γ.cl QF)))

/-- (I-W; named interface, MOVED out of `restartTornScan.law`'s record half, WAL lead 45) **The restart store's scan
with the store's record**: `walKeepR_vse_linked` at the member, its torn witness also carrying `tornScanRP` (the
record `walPreRecR a` at the area `a` of the witness's `tornAtR`). Prerequisite: WAL lead 39's `RestW` switch
(`storeRecR a γw cl QF` in `walCodeRC`), with which `walKeepR_vse` proves it where it destructs the handle, at the
same `a`; that switch discharges this premise (it is not derivable from `tornScanR` alone: `tornAtR`'s saved
proposition does not determine the area). -/
def restartScanRec.law (L : GooseLocalGS etcdDistGF) (QF : GName → w64 → IProp etcdDistGF) : Prop :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ∀ (γf γw : GName) (lg : Loc),
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walCodeR (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (memberWalLoc (memberNameD d i))
          (memberClD c d bl).γ.cl (memberIdD d i) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg))
        (Val #((memberWalLoc (memberNameD d i)).dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walCodeR (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (memberWalLoc (memberNameD d i))
          (memberClD c d bl).γ.cl (memberIdD d i) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) γw ∗
        scanResultRP c d bl L QF γw (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) sl err }}

/-- (I-W, I-S) **W06 at the floor law** (WAL lead 45; HANDOFF "WAL lead 34", step 2): `restart_wal_vse` with
`restartTornScan.law` replaced by the floor law `restartFloorBound.law` at `QF`, the torn arm through
`restartTornScanP` (the WAL's certificate from `tornPreCert_law_holds` at the pinned row): its `SDK` arm is `R.SD`,
its saved arm `Sv`, its bound the old arm. The record half is `restartScanRec.law` (lead 39's switch). -/
theorem restart_wal_vseF (a : Inputs) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (L : GooseLocalGS etcdDistGF) (QF : GName → w64 → IProp etcdDistGF)
    (hc : (member c d bl i a).cfgOk cfg) (hS : restartScanRec.law c d bl i L QF)
    (hF : restartFloorBound.law c d bl i L QF) :
    walR.ValidSnapshotEntries.spec (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg) cfg
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; snapSaved (memberDataNU c d bl i).γsd) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γd γf m
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, seamWI]
  have hdir : cfg.DedicatedWALDir' = (memberWalLoc (memberNameD d i)).dir := hc.2
  iintro %Φ ⟨#Hpkg, #Hlg, -, Hc, #Hm⟩ HΦ
  iunfold codeW at Hc
  icases Hc with ⟨⟨%n, Hc⟩, Hrest⟩
  rw [hdir, show (memberWalLoc (memberNameD d i)).dir = srvWalDirOf (memberDataDir (memberNameD d i)) from rfl]
  have hS' := hS γf γw cfg.Logger'
  rw [show (memberWalLoc (memberNameD d i)).dir = srvWalDirOf (memberDataDir (memberNameD d i)) from rfl] at hS'
  iapply hS' $$ [Hc]
  · try iframe Hpkg
    try iframe Hlg
    iunfold walCodeR
    iexists n
    iexact Hc
  inext
  iintro %sl %err ⟨Hc, Hr⟩
  iapply HΦ
  isplitl [Hc Hrest]
  · iunfold codeW
    isimp only [memberClD, memberClOf]
    iframe Hrest
    iunfold walCodeR at Hc
    isimp only [memberClD, memberClOf] at Hc
    iexact Hc
  iunfold scanResultRP at Hr
  icases Hr with (%he | ⟨%he, %ps, Hps, %l, #Hsn, Hrec, Hnw⟩)
  · ileft; ipureintro; exact he
  iright
  isplitr
  · ipureintro; exact he
  iexists ps
  iframe Hps
  iexists l
  iframe Hsn Hrec
  icases Hnw with (%hn | ⟨%s, %hs, Hsd⟩)
  · ileft; ipureintro; exact hn
  iright
  iexists s
  isplitr
  · ipureintro; exact hs
  icases Hsd with (#Hsd | ⟨Ht, Htp⟩)
  · ileft
    iunfold realSD
    imodintro
    iexact Hsd
  icases Hm with ⟨%γA, %γB, %P, %blk, %be, %hm, #Hmeta⟩
  iunfold tornScanR at Ht
  icases Ht with ⟨#Htr, -⟩
  ihave Hor := restartTornScanP c d bl i L QF hF γf γw l s γA γB P blk be hs $$ [Htp]
  · iframe Htp; iexact Hmeta
  icases Hor with (#Hsd | #Hsv | %hle)
  · ileft
    iunfold realSD
    imodintro
    iexact Hsd
  · iright
    isplitr
    · imodintro
      iexact Htr
    iright
    imodintro
    iexact Hsv
  iright
  isplitr
  · imodintro
    iexact Htr
  ileft
  ipureintro
  rw [← hm]
  exact hle

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
