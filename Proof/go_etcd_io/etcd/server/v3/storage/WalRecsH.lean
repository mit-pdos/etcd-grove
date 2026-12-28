/- Lean-first (no Rocq counterpart).

# The WAL's history (etcd-dist D6, task T2, 2026-11-24; P5 (b), 2026-11-26)

`notes/etcd-dist-d6.md` §3, §10. `walRecs h σ` (`WalRecs.lean`, sealed) says the WAL's records are `σ`
and hides the history they fold from. A crash leaves a prefix of that history (from the synced mark
on; with the fork fix of Q1, a complete prefix: `walImgS`, which the WAL's crash view proves, `walHistH_crash`), so the server's
crash-aware durability invariant (`InvWalCrash.lean`) must say what every such prefix reads as. This
module exposes the history, as the server reads it (`walSrvHist`): `walHistH h Hs sized` says the WAL's
history is `Hs`, nothing said of a fold; `walRecs_iff_hist` relates it to the records (the history's
eager fold). (P5 (b), 2026-11-26) Until then the records with their history, `walRecsH h σ Hs sized`
(`walHistH h Hs sized ∗ ⌜walFoldChkFrom walFresh Hs = some σ⌝`, its definition's content); the
contract and the invariant are over `walHistH` and what `Hs` reads as (`walRead`), and `walRecsH` is gone.

The two durable facts the invariant also uses are the WAL's own: the synced lower bound
`WalFs.walSyncedLb h.dir h.γ.inc n` (persistent; `storage.Save.spec`'s post when the batch must sync) and the
history's growth at each write, which the server's contract states over `walHistH`
(`InvWalCrash.lean`'s `walSaveH.law`, `walSaveSnapH.law`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.WalSnapPos
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.AuFrame
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCrash

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ### (P5, ledger proposal (b), approved 2026-11-25) The records by their history alone

The eager fold (`walFoldChkFrom walFresh`) is not what a restart keeps: the reader (`walRead`) drops a
snapshot record above the last commit, and keeps it again once a later `Save` commits past it.
`walHistH h Hs sized`: the WAL `h`'s history is `Hs` (and its entries sized), nothing said of a fold.
The contract's `Save`/`SaveSnap` and the crash-aware invariant are over it (what `Hs` reads as is the
invariant's, over `walRead`). -/

/-- **The WAL `h`'s history (as the server reads it) is `Hs`** (sealed; exclusive, timeless). (AR-10 graceful rows,
2026-12-03) Nothing purged (`d.cut = 0`, the read position at the first record): `walDurFresh` has it, `Save`,
`SaveSnapshot` and `ReleaseLockTo` keep it, only a purge (`walPurgeW`) moves it, and the etcd server never purges
(`MaxWALFiles = 0`). What makes `Close`'s files `walFilesRT` (`walFilesAt_walFilesRT`). (B4-R gap 3(a), (A), 2026-12-05, etcd-grove-03 #50 7435169240) Nor ever purged (`d.pur = 0`): only a purge raises
`pur`, a crash keeps `min 0 _ = 0`, and the server never purges (`MaxWALFiles = 0`, `srvMonitorsOff`); so a
crash's read position is `0` too (`walFilesRT_crash`). Kept out of the generic WAL's rows (`storage/wal/`). -/
@[no_expose] def walHistH (h : WalH GF) (Hs : WalHist) (sized : Bool := false) : IProp GF :=
  letI := h.W
  iprop(∃ d : WalDur, WalFs.walDiskAtI h.dir h.γ.inc d ∗ monoListAuthOwn h.γh 1 d.H ∗ WalFs.walNamed h.dir h.γ.inc ∗
    ⌜d.metadata = h.md ∧ d.sized = true ∧ (sized = true → walEntsSized d.H) ∧ walSrvHist d.H = Hs ∧ d.cut = 0 ∧ d.pur = 0⌝)

instance walHistH_timeless (h : WalH GF) (Hs : WalHist) (sized : Bool) :
    Timeless (walHistH (GF := GF) h Hs sized) := by
  unfold walHistH; infer_instance

/-- (hNS H7, plan §3 item 8, 2026-12-09) **The opened WAL excludes another fragment of the WAL map** (`walOwn`'s
exclusivity): a lend of the WAL directory's fragment cannot be outstanding beside the opened WAL. -/
theorem walHistH_dirIsI_excl (h : WalH GF) (Hs : WalHist) (sized : Bool) (dir : GoString) (i : Nat)
    (o : Option WalDur) :
    ⊢ walHistH h Hs sized -∗ WalFs.walDirIsI (W := h.W) dir i o -∗ False := by
  unfold walHistH WalFs.walDiskAtI WalFs.walDirIsI
  iintro ⟨%d, ⟨%M, %I, H1, -⟩, -⟩ ⟨%M', %I', H2, -⟩
  iapply WalFs.walOwn_excl (W := h.W) $$ H1 H2

/-- **The records are the history at some history whose eager fold they are** (B2, 2026-11-28: and along
which every prefix's eager fold has its commit within its last index, `walCommitLeFrom walFresh`, which
`walRecs` carries since walcommitle and `walHistH` does not). -/
theorem walRecs_iff_hist (h : WalH GF) (σ : StorContents) (sized : Bool) :
    walRecs (GF := GF) h σ sized ⊣⊢
      ∃ Hs : WalHist, walHistH h Hs sized ∗
        ⌜walFoldChkFrom walFresh (walLive Hs) = some σ ∧ walCommitLeFrom walFresh (walLive Hs)⌝ := by
  unfold walRecs walHistH
  constructor
  · iintro ⟨%d, Hd, Ha, Hn, %hf⟩
    iexists walSrvHist d.H
    isplitl [Hd Ha Hn]
    · iexists d
      iframe Hd Ha Hn
      ipureintro; exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1, rfl, hf.2.2.2.2.2⟩
    · ipureintro; exact ⟨hf.1, hf.2.2.2.2.1⟩
  · iintro ⟨%Hs, ⟨%d, Hd, Ha, Hn, %hf⟩, %hfo⟩
    iexists d
    iframe Hd Ha Hn
    ipureintro
    exact ⟨by rw [hf.2.2.2.1]; exact hfo.1, hf.1, hf.2.1, hf.2.2.1, by rw [hf.2.2.2.1]; exact hfo.2, hf.2.2.2.2⟩

/-- **The history with its eager fold, commit-le along it, is the records.** -/
theorem walHistH_walRecs (h : WalH GF) (σ : StorContents) (Hs : WalHist) (sized : Bool) :
    walHistH (GF := GF) h Hs sized ∗
        ⌜walFoldChkFrom walFresh (walLive Hs) = some σ ∧ walCommitLeFrom walFresh (walLive Hs)⌝ ⊢
          walRecs h σ sized := by
  iintro H
  iapply (walRecs_iff_hist h σ sized).2
  iexists Hs
  iexact H

/-- (P5) **The empty prefix is synced** (the WAL's directory entry is durable, `walNamed`): the synced mark a first start's durability
invariant is allocated at. -/
theorem walHistH_synced0 (h : WalH GF) (Hs : WalHist) (sized : Bool) :
    walHistH (GF := GF) h Hs sized ⊢
      walHistH h Hs sized ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc 0) := by
  letI := h.W
  unfold walHistH
  iintro ⟨%d, Hd, Ha, #Hn, %hf⟩
  isplitl [Hd Ha]
  · iexists d; iframe Hd Ha Hn; ipureintro; exact hf
  · iunfold WalFs.walNamed at Hn
    iunfold WalFs.walSyncedLb
    icases Hn with ⟨%s, %I, #Hp, %hs⟩
    iexists s, I
    iframe Hp
    ipureintro
    rcases hs with ⟨hi, d', hd, -⟩ | hlt
    · exact Or.inl ⟨hi, d', hd, Nat.zero_le _⟩
    · exact Or.inr hlt

/-- (#92 D22, local form, E 7609929119) **The WAL `h`'s history holds `o` at `pos`** (persistent): a lower bound
of `h`'s history records whose server view has `o` there. What the loop keeps of its `Save`'s record for the
*enter*'s unsynced case (`rnDurK_enter.law`: the record a `Save` of no entries). -/
def walOpAt (h : WalH GF) (pos : Nat) (o : WalOp) : IProp GF :=
  iprop(∃ H0 : List (WalOpG WalEnt), monoListLbOwn h.γh H0 ∗ ⌜(walSrvHist H0)[pos]? = some o⌝)

instance walOpAt_persistent (h : WalH GF) (pos : Nat) (o : WalOp) : Persistent (walOpAt (GF := GF) h pos o) := by
  unfold walOpAt; infer_instance

instance walOpAt_timeless (h : WalH GF) (pos : Nat) (o : WalOp) : Timeless (walOpAt (GF := GF) h pos o) := by
  unfold walOpAt; infer_instance

theorem walHistH_opAt (h : WalH GF) (Hs : WalHist) (sized : Bool) (pos : Nat) (o : WalOp)
    (hp : Hs[pos]? = some o) :
    walHistH (GF := GF) h Hs sized ⊢ walHistH h Hs sized ∗ walOpAt h pos o := by
  letI := h.W
  unfold walHistH walOpAt
  iintro ⟨%d, Hd, Ha, #Hn, %hf⟩
  ihave #Hl := monoListLbOwn_get h.γh 1 d.H $$ Ha
  isplitl [Hd Ha]
  · iexists d; iframe Hd Ha Hn; ipureintro; exact hf
  · iexists d.H; iframe Hl; ipureintro; rw [hf.2.2.2.1]; exact hp

theorem walHistH_opAt_agree (h : WalH GF) (Hs : WalHist) (sized : Bool) (pos : Nat) (o : WalOp) :
    walHistH (GF := GF) h Hs sized ∗ walOpAt h pos o ⊢ walHistH h Hs sized ∗ ⌜Hs[pos]? = some o⌝ := by
  letI := h.W
  unfold walHistH walOpAt
  iintro ⟨⟨%d, Hd, Ha, #Hn, %hf⟩, ⟨%H0, #Hl, %hp⟩⟩
  ihave %hv := mono_list_auth_lb_valid h.γh 1 d.H H0 $$ Ha Hl
  isplitl [Hd Ha]
  · iexists d; iframe Hd Ha Hn; ipureintro; exact hf
  · ipureintro
    rw [← hf.2.2.2.1]
    have hpre : walSrvHist H0 <+: walSrvHist d.H := by
      unfold walSrvHist; exact (hv.2.map _).map _
    exact prefix_getElem? hpre hp

/-- (Ledger 2026-12-11, "option 4 amended (A)") **A lower bound of the open WAL `h`'s history** (persistent): `Hp` a
prefix of the history `h`'s records hold (`monoListLbOwn` at `h.γh`, `walOpAt`'s); `[]` always. The lent arm's: the
abstract mark counts the operations that wrote a record (`walNz`), so the store keeps, with the synced raw mark `p`, a
prefix of the history that has at least `m` of them below `p` (I-W: the abstract mark is synced;
`robust/WalStore.lean`'s `walLentAt`). -/
def walHistLb (h : WalH GF) (Hp : WalHist) : IProp GF :=
  iprop(⌜Hp = []⌝ ∨ ∃ H0 : List (WalOpG WalEnt), monoListLbOwn h.γh H0 ∗ ⌜Hp <+: walSrvHist H0⌝)

instance walHistLb_persistent (h : WalH GF) (Hp : WalHist) : Persistent (walHistLb h Hp) := by
  unfold walHistLb; infer_instance

instance walHistLb_timeless (h : WalH GF) (Hp : WalHist) : Timeless (walHistLb h Hp) := by
  unfold walHistLb; infer_instance

/-- `walHistLb` does not depend on the generation's local state. -/
theorem walHistLb_genEq {G : GooseGlobalGS HasLC.hasLC GF} (L L' : GooseLocalGS GF) (h : WalH GF) (Hp : WalHist) :
    walHistLb (hG := ⟨G, L⟩) h Hp = walHistLb (hG := ⟨G, L'⟩) h Hp := by
  unfold walHistLb; rfl

theorem walHistH_lb (h : WalH GF) (Hs : WalHist) (sized : Bool) :
    walHistH (GF := GF) h Hs sized ⊢ walHistH h Hs sized ∗ walHistLb h Hs := by
  letI := h.W
  unfold walHistH walHistLb
  iintro ⟨%d, Hd, Ha, #Hn, %hf⟩
  ihave #Hl := monoListLbOwn_get h.γh 1 d.H $$ Ha
  isplitl [Hd Ha]
  · iexists d; iframe Hd Ha Hn; ipureintro; exact hf
  · iright; iexists d.H; iframe Hl; ipureintro; rw [hf.2.2.2.1]; exact List.prefix_refl _

theorem walHistH_lb_agree (h : WalH GF) (Hs Hp : WalHist) (sized : Bool) :
    walHistH (GF := GF) h Hs sized ∗ walHistLb h Hp ⊢ walHistH h Hs sized ∗ ⌜Hp <+: Hs⌝ := by
  letI := h.W
  unfold walHistH walHistLb
  iintro ⟨⟨%d, Hd, Ha, #Hn, %hf⟩, (%h0 | ⟨%H0, #Hl, %hp⟩)⟩
  · isplitl [Hd Ha]
    · iexists d; iframe Hd Ha Hn; ipureintro; exact hf
    · ipureintro; subst h0; exact List.nil_prefix
  ihave %hv := mono_list_auth_lb_valid h.γh 1 d.H H0 $$ Ha Hl
  isplitl [Hd Ha]
  · iexists d; iframe Hd Ha Hn; ipureintro; exact hf
  · ipureintro
    rw [← hf.2.2.2.1]
    have hpre : walSrvHist H0 <+: walSrvHist d.H := by
      unfold walSrvHist; exact (hv.2.map _).map _
    exact hp.trans hpre

/-- (4(b) steps 5-6, A3) **The history's durable state, after the handle is gone** (catch-up's case (B): after
`Close(.shared)`, the files the store keeps closed, `walFilesK`): `walHistH`'s durable state at the handle's
incarnation, named, with its facts; the history's authority (the handle's) is dropped. -/
theorem walHistH_disk (h : WalH GF) (Hs : WalHist) (sized : Bool) :
    walHistH (GF := GF) h Hs sized ⊢
      (letI := h.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI h.dir h.γ.inc d ∗ WalFs.walNamed h.dir h.γ.inc ∗
        ⌜d.metadata = h.md ∧ d.sized = true ∧ (sized = true → walEntsSized d.H) ∧ walSrvHist d.H = Hs ∧
          d.cut = 0 ∧ d.pur = 0⌝)) := by
  letI := h.W
  unfold walHistH
  iintro ⟨%d, Hd, -, #Hn, %hf⟩
  iexists d
  iframe Hd Hn
  ipureintro; exact hf

/-- (4(b) A3, run 15) **`walHistH`'s durable facts, the history kept** (`walHistH_disk` without giving the history
up): a durable state whose server view is the history, unpurged, at the handle's metadata. -/
theorem walHistH_facts (h : WalH GF) (Hs : WalHist) (sized : Bool) :
    walHistH (GF := GF) h Hs sized ⊢ walHistH h Hs sized ∗
      ⌜∃ d : WalDur, d.metadata = h.md ∧ d.sized = true ∧ (sized = true → walEntsSized d.H) ∧
        walSrvHist d.H = Hs ∧ d.cut = 0 ∧ d.pur = 0⌝ := by
  letI := h.W
  unfold walHistH
  iintro ⟨%d, Hd, Ha, #Hn, %hf⟩
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact hf
  · ipureintro; exact ⟨d, hf⟩

/-- **`Close`'s read of the history** (`walRecs_closeAU` with the history named, item 2): committing with
what makes the WAL's files at the history `Hs` (`walFilesAt`) once the history is synced and the lock and
call permission are back. -/
theorem walHistH_closeAU (h : WalH GF) (σ : StorContents) (Hs : WalHist) (sized : Bool) (id cid : w64)
    (hfold : walFoldChkFrom walFresh (walLive Hs) = some σ) (hcl : walCommitLeFrom walFresh (walLive Hs))
    (hb : σ.b ≤ σ.commit) :
    letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
    walHistH h Hs sized ∗ walMetaIs h id cid ⊢
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d,
          COMM (WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc d.H.length ∗ WalFs.walUnlockedTok (W := h.W) ∗
              Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ∗ WalFs.walCleanI (W := h.W) h.dir h.γ.inc -∗
              walFilesAt h.toWalA id cid σ Hs sized) }> := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
  iintro ⟨Hr, Hm⟩
  iunfold walMetaIs at Hm
  icases Hm with %hm
  unfold walHistH
  icases Hr with ⟨%d, Hd, Ha, #Hn, %hf⟩
  obtain ⟨hmd, hsz, hes, hH, hcut⟩ := hf
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  iframe Hd
  isplit
  · iintro Hd
    imod Hclose with -
    imodintro
    iframe Hd Ha
  · iintro Hd
    imod Hclose with -
    imodintro
    iintro ⟨#Hs, Hu, Hp, #Hcln⟩
    unfold walFilesAt
    iexists h.γ.inc, d
    iframe Hd Hs Hn Hu Hp Hcln
    ipureintro
    subst hH
    exact ⟨rfl, walRead_of_fold hfold hb, hmd.trans hm, hsz, hes, hcl, hcut⟩

/-- **The history across a crash** (P8, 2026-11-25; T5's `walFilesC_crash` on the history): from the crash
view (`walCrashWal`, whole operations since P8), the history `Hs` (given back), its synced mark `n`, the new
generation's lock token and the WAL directory's call permission's half, a crash prefix `j` (`n ≤ j ≤ |Hs|`)
whose read, if it succeeds, the new generation's files hold (`walFilesC`, at the area with the new
generation's WAL names). What T2's crash law's callback runs. -/
theorem walHistH_crash (h : WalH GF) (W' : WalFs.WalGS GF) (Hs : WalHist) (n : Nat)
    (id cid : w64) (hmd : h.md = walMetaEnc id cid) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc n ∗
      WalFs.walUnlockedTok (W := W') ∗ Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ⊢
      walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
        ∀ σ' : StorContents, ⌜walRead (Hs.take j) = some σ' ∧ walCommitLe (Hs.take j) ∧
            walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j)⌝ -∗
          walFilesC { h.toWalA with W := W' } id cid σ' (Hs.take j) true := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩, #Hs, Hu, Hc⟩
  obtain ⟨hm, hsz, hes, hH, hcut⟩ := hf
  icases walFilesC_crash h.toWalA W' h.γ.inc d n id cid (by rw [hm]; exact hmd) hsz (hes rfl) $$
    [Hcs Hd Hs Hn Hu Hc] with ⟨Hd, %j, %hj, Hf⟩
  · iframe Hcs Hd Hs Hn Hu Hc
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact ⟨hm, hsz, hes, hH, hcut⟩
  iexists j
  isplitr
  · ipureintro; rw [← hH]; simpa [walSrvHist] using hj
  iintro %σ' %hr
  rw [← hH]
  iapply Hf
  ipureintro; rw [← hH] at hr; exact hr

/-- (P5) **`Save`'s update of the history, as layer 1's** (no `WalSaveOk` asked, layer 1's `Save`
needs none; the caller's update commits at the history `walSrvHist d.H` the `Save` appended to). -/
theorem walHistH_saveAU (h : WalH GF) (sized : Bool) (hs : HardStateM) (cs : List EntryC)
    (Q : WalHist → IProp GF)
    (hc : ∀ c ∈ cs, ufWire entrySchema c.uf ∧ entrySize c < 2 ^ 48 ∧ (sized = true → entSizeOk c)) :
    (AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
        @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized, COMM Q Hs }>) ⊢
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc { d with H := d.H ++ [(WalOpG.save hs (cs.map walEntW)).toRaw] },
          COMM Q (walSrvHist d.H) }> := by
  iintro Hau
  iauintro
  unfold atomic_acc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%Hs, Hr, Hcl⟩
  unfold walHistH
  icases Hr with ⟨%d, Hd, Ha, #Hn, %hf⟩
  obtain ⟨hf2, hf3, hf4, hH, hcut⟩ := hf
  subst hH
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hf3
  isplit
  · iintro ⟨Hd, -⟩
    icases Hcl with ⟨Habort, -⟩
    iapply Habort
    iexists d
    iframe Hd Ha Hn
    ipureintro; exact ⟨hf2, hf3, hf4, rfl, hcut⟩
  · iintro Hd
    icases Hcl with ⟨-, Hcommit⟩
    isimp only [tforall_nil, Std.Tele.app] at Hcommit
    imod monoListAuthOwn_update_app [(WalOpG.save hs (cs.map walEntW)).toRaw] $$ Ha with ⟨Ha, -⟩
    iapply Hcommit
    iexists { d with H := d.H ++ [(WalOpG.save hs (cs.map walEntW)).toRaw] }
    iframe Hd Ha Hn
    have hsh := walSrvHist_snoc_save d.H hs cs (fun c hcm => ⟨(hc c hcm).1, (hc c hcm).2.1⟩)
    ipureintro
    refine ⟨hf2, hf3, ?_, hsh, hcut⟩
    intro hsz hs' es' hmem e he
    have hmem' : WalOpG.save hs' es' ∈ d.H.map WalOpG.toM ∨
        WalOpG.save hs' es' = WalOpG.save hs (cs.map walEntW) := by
      rw [List.map_append, List.mem_append, List.map_singleton, WalOpG.toM_toRaw,
        List.mem_singleton] at hmem
      exact hmem
    rcases hmem' with hmem' | heq
    · exact hf4 hsz hs' es' hmem' e he
    · injection heq with h1 h2
      subst h2
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
      exact ⟨c, rfl, (hc c hcm).1, (hc c hcm).2.2 hsz⟩

/-- (P5) **`SaveSnap`'s update of the history, as layer 1's** (no premise on the base's term). -/
theorem walHistH_saveSnapAU (h : WalH GF) (sized : Bool) (m : SnapshotMetadataM) (al : Bool)
    (Q : WalHist → IProp GF) :
    (AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
        @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [WalOpG.snap m al]) sized, COMM Q Hs }>) ⊢
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc { d with H := d.H ++ [WalOpG.snap m al] },
          COMM Q (walSrvHist d.H) ∗ monoListLbOwn h.γh (d.H ++ [WalOpG.snap m al]) }> := by
  iintro Hau
  iauintro
  unfold atomic_acc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%Hs, Hr, Hcl⟩
  unfold walHistH
  icases Hr with ⟨%d, Hd, Ha, #Hn, %hf⟩
  obtain ⟨hf2, hf3, hf4, hH, hcut⟩ := hf
  subst hH
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hf3
  isplit
  · iintro ⟨Hd, -⟩
    icases Hcl with ⟨Habort, -⟩
    iapply Habort
    iexists d
    iframe Hd Ha Hn
    ipureintro; exact ⟨hf2, hf3, hf4, rfl, hcut⟩
  · iintro Hd
    icases Hcl with ⟨-, Hcommit⟩
    isimp only [tforall_nil, Std.Tele.app] at Hcommit
    imod monoListAuthOwn_update_app [WalOpG.snap m al] $$ Ha with ⟨Ha, #Hlb⟩
    imod Hcommit $$ [Hd Ha] with HQ
    · iexists { d with H := d.H ++ [WalOpG.snap m al] }
      iframe Hd Ha Hn
      ipureintro
      refine ⟨hf2, hf3, ?_, walSrvHist_snoc_snap _ _ _, hcut⟩
      intro hsz hs' es' hmem e he
      have hmem' : WalOpG.save hs' es' ∈ d.H.map WalOpG.toM ∨
          WalOpG.save hs' es' = (WalOpG.snap m al : WalOpG WalEnt).toM := by
        rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at hmem
        exact hmem
      rcases hmem' with hmem' | heq
      · exact hf4 hsz hs' es' hmem' e he
      · cases heq
    imodintro
    iframe HQ Hlb

/-- (2026-12-12, v6 §2.2, `notes/specs-only/ledger.md`; I-W) **A plain update of the history is a crash-aware one**
(`au_frameComm` at `R := notCrashed`): what a plain client of the contract's `Save`/`SaveSnap` (`isWalStorage`'s laws,
`walSaveH.law`, `walSaveSnapH.law`) passes. -/
theorem walHistH_au_nc (h : WalH GF) (sized : Bool) (o : WalOp) (Q : WalHist → IProp GF) :
    (AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }> @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [o]) sized, COMM Q Hs }>) ⊢
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }> @ WalFs.walAuMask, ∅
          <{ walHistH h (Hs ++ [o]) sized, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) := by
  iintro Hau
  iapply au_frameComm
  iexact Hau

/-- (2026-12-12, v6 §2.2; I-W) **`walHistH_saveAU`, crash-aware**: the history's crash-aware update as layer 1's
crash-aware one (`storage.Save.spec`'s), the generation's `notCrashed` passed through. -/
theorem walHistH_saveAU_nc (h : WalH GF) (sized : Bool) (hs : HardStateM) (cs : List EntryC)
    (Q : WalHist → IProp GF)
    (hc : ∀ c ∈ cs, ufWire entrySchema c.uf ∧ entrySize c < 2 ^ 48 ∧ (sized = true → entSizeOk c)) :
    (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
        @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) ⊢
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc { d with H := d.H ++ [(WalOpG.save hs (cs.map walEntW)).toRaw] },
            COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q (walSrvHist d.H) }>) := by
  iintro Hau Hnc
  ispecialize Hau $$ Hnc
  iapply (walHistH_saveAU h sized hs cs (fun Hs => iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs)) hc)
  iexact Hau

/-- (2026-12-12, v6 §2.2; I-W) **`walHistH_saveSnapAU`, crash-aware** (`storage.SaveSnap.spec`'s update), the
generation's `notCrashed` passed through. -/
theorem walHistH_saveSnapAU_nc (h : WalH GF) (sized : Bool) (m : SnapshotMetadataM) (al : Bool)
    (Q : WalHist → IProp GF) :
    (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
        @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [WalOpG.snap m al]) sized, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) ⊢
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc { d with H := d.H ++ [WalOpG.snap m al] },
            COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q (walSrvHist d.H) ∗ monoListLbOwn h.γh (d.H ++ [WalOpG.snap m al]) }>) := by
  iintro Hau Hnc
  ispecialize Hau $$ Hnc
  ihave Hau := walHistH_saveSnapAU h sized m al (fun Hs => iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs)) $$ Hau
  iapply walAupd_wand_post
  iframe Hau
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iintro %_ ⟨⟨Hnc, HQ⟩, Hlb⟩
  iframe

/-- (P5 (b)) **An update of the records, as one of the history** (the contract's `Save`/`SaveSnap` are over
`walHistH`; the laws over `walRecs` derive from them): the records are the history's eager fold
(`walRecs_iff_hist`), and at the commit the fold's step `hstep` gives the new records; the caller's `Q`
independent of the history. (B2, 2026-11-28) `hstep` also carries the eager fold's commit-le
(`walCommitLeFrom walFresh`, `walRecs`' since walcommitle) across `o`. -/
theorem walRecs_au_toHist (h : WalH GF) (sized : Bool) (P : StorContents → Prop)
    (f : StorContents → StorContents) (o : WalOp) (E : CoPset) (Q : IProp GF)
    (ho : ∀ hd, o ≠ WalOpG.drop hd)
    (hstep : ∀ (Hs : WalHist) (σ : StorContents), walFoldChkFrom walFresh Hs = some σ →
      walCommitLeFrom walFresh Hs → P σ →
      walFoldChkFrom walFresh (Hs ++ [o]) = some (f σ) ∧ walCommitLeFrom walFresh (Hs ++ [o])) :
    (AU <{ ∃∃ (σ : StorContents), walRecs h σ sized ∗ ⌜P σ⌝ }> @ E, ∅
        <{ walRecs h (f σ) sized, COMM Q }>) ⊢
      AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }> @ E, ∅
        <{ walHistH h (Hs ++ [o]) sized, COMM Q }> := by
  iintro Hau
  iauintro
  unfold atomic_acc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%σ, ⟨Hr, %hok⟩, Hcl⟩
  icases (walRecs_iff_hist h σ sized).1 $$ Hr with ⟨%Hs, Hr, %hf⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists Hs
  isplitl [Hr]
  · iexact Hr
  isplit
  · iintro Hr
    icases Hcl with ⟨Habort, -⟩
    iapply Habort
    isplitl [Hr]
    · iapply walHistH_walRecs h σ Hs sized
      isplitl [Hr]
      · iexact Hr
      · ipureintro; exact hf
    · ipureintro; exact hok
  · iintro Hr
    icases Hcl with ⟨-, Hcommit⟩
    isimp only [tforall_nil, Std.Tele.app] at Hcommit
    iapply Hcommit
    iapply walHistH_walRecs h (f σ) (Hs ++ [o]) sized
    isplitl [Hr]
    · iexact Hr
    · ipureintro
      have hl : walLive (Hs ++ [o]) = walLive Hs ++ [o] :=
        walLive_append_noDrop Hs (fun hd hm => ho hd (List.mem_singleton.1 hm).symm)
      rw [hl]; exact hstep (walLive Hs) σ hf.1 hf.2 hok

/-- (P5) **`Release`'s read of the history** (`walRecs_releaseAU`'s): layer 1's lock update at the
snapshot record the witness names, the history unchanged. -/
theorem walHistH_releaseAU (h : WalH GF) (i : Nat) (m : SnapshotMetadataM) (Q : IProp GF) :
    walSnapRec h i m ∗
      (AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
        <{ walHistH h Hs s, COMM Q }>) ⊢
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d ∗
          ⌜(∃ al, d.H[i]? = some (WalOpG.snap ⟨m.ConfState', m.Index', m.Term'⟩ al)) ∧ i < i + 1⌝ }>
        @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc
            { d with unl := max d.unl (walReleasePos (d.H.map WalOpG.toM) m.Index') }, COMM Q }> := by
  iintro ⟨#Hw, Hau⟩
  iauintro
  unfold atomic_acc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%Hs, %s, Hr, Hcl⟩
  unfold walHistH
  icases Hr with ⟨%d, Hd, Ha, #Hn, %hf⟩
  iunfold walSnapRec at Hw
  icases Hw with ⟨%H0, #Hl, -, %hi⟩
  ihave %hv := mono_list_auth_lb_valid h.γh 1 d.H H0 $$ Ha Hl
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  iframe Hd
  isplitr
  · ipureintro
    obtain ⟨al, hi⟩ := hi
    exact ⟨⟨al, prefix_getElem? hv.2 hi⟩, Nat.lt_succ_self i⟩
  isplit
  · iintro ⟨Hd, -⟩
    icases Hcl with ⟨Habort, -⟩
    iapply Habort
    iexists d
    iframe Hd Ha Hn
    ipureintro; exact hf
  · iintro Hd
    icases Hcl with ⟨-, Hcommit⟩
    isimp only [tforall_nil, Std.Tele.app] at Hcommit
    iapply Hcommit
    iexists { d with unl := max d.unl (walReleasePos (d.H.map WalOpG.toM) m.Index') }
    iframe Hd Ha Hn
    ipureintro; exact hf

/-- (2026-12-12, ledger: crash-aware `Release`) **`walHistH_releaseAU`, crash-aware** (the generation's `notCrashed`
handed through): what the WAL contract's crash-aware `Release` law (`walRelease_law`) passes on. -/
theorem walHistH_releaseAU_nc (h : WalH GF) (i : Nat) (m : SnapshotMetadataM) (Q : IProp GF) :
    walSnapRec h i m ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
          <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q }>) ⊢
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d ∗
            ⌜(∃ al, d.H[i]? = some (WalOpG.snap ⟨m.ConfState', m.Index', m.Term'⟩ al)) ∧ i < i + 1⌝ }>
          @ WalFs.walAuMask, ∅
          <{ WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc
              { d with unl := max d.unl (walReleasePos (d.H.map WalOpG.toM) m.Index') },
            COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q }>) := by
  iintro ⟨#Hw, Hau⟩ Hnc
  ispecialize Hau $$ Hnc
  iapply (walHistH_releaseAU h i m iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q))
  iframe Hw Hau

/-- (etcd_safe P5s, 2026-11-28; was `walRecsH_closeAU` on `etcd-safe-crash-p5s`, ported to `walHistH`) **An
identity update over the history turned into `Close`'s** (layer 1's update over the WAL's durable state, which
`Close` reads and leaves unchanged): what the crash-aware `Close` (`walCloseK`, the WAL contract) fires inside the
caller's invariant, so that the history stays there. -/
theorem walHistH_closeAUK (h : WalH GF) (Q : IProp GF) :
    (AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
      <{ walHistH h Hs s, COMM Q }>) ⊢
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI (W := h.W) h.dir h.γ.inc d, COMM Q }> := by
  iintro Hau
  iauintro
  unfold atomic_acc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%Hs, %s, Hr, Hcl⟩
  unfold walHistH
  icases Hr with ⟨%d, Hd, Ha, #Hn, %hf⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  iframe Hd
  isplit
  · iintro Hd
    icases Hcl with ⟨Habort, -⟩
    iapply Habort
    iexists d
    iframe Hd Ha Hn
    ipureintro; exact hf
  · iintro Hd
    icases Hcl with ⟨-, Hcommit⟩
    isimp only [tforall_nil, Std.Tele.app] at Hcommit
    iapply Hcommit
    iexists d
    iframe Hd Ha Hn
    ipureintro; exact hf

/-- The server's history has the raw history's length. -/
theorem walSrvHist_length (H : List (WalOpG WalEnt)) : (walSrvHist H).length = H.length := by
  unfold walSrvHist; simp

/-- (P5) **`Save` syncs on the server's history as on the raw one** (`walMustSync` reads only the
hard states and whether the batch is empty; the server's view changes only the entries). -/
theorem walMustSync_srv (H : List (WalOpG WalEnt)) (hs : HardStateM) (cs : List EntryC) :
    walMustSync (walSrvHist H) hs (cs.map EntryC.model) →
      walMustSync (H.map WalOpG.toM) hs (cs.map walEntW) := by
  have hl : walLastHS (walSrvHist H) = walLastHS (H.map WalOpG.toM) := by
    unfold walSrvHist
    rw [walLastHS_eq, walLastHS_eq, List.foldl_map]
    congr 1
    funext p o
    cases o <;> rfl
  unfold walMustSync
  rw [hl]
  rintro (h | h)
  · left; intro he; apply h; simp only [List.map_eq_nil_iff] at he ⊢; exact he
  · right; exact h

end defs

end EtcdGrove
end Perennial
