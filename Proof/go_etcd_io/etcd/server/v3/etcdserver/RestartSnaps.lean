/-
(bootstrap restart, 2026-12-02, #34's plan) **`recoverSnapshot`'s `ValidSnapshotEntries` on a restart's files.**
`recoverSnapshot` (`bootstrap.go:449-478`) calls `wal.ValidSnapshotEntries(lg, cfg.WALDir())` and opens the WAL at
the record of the highest index (`newestSnapshotEntry`). Its proved spec (`wal.ValidSnapshotEntries.spec`) has a
torn disjunct: when a crash tore a record's `Type` byte to 0 (`walTornI`), the list is any list. Here, over the
files a restart holds (`walFilesC`, `srvFilesCH`'s WAL half) and the area's share beside them (`walAreaHeld`), the
same call (`wal.ValidSnapshotEntries.specFiles`, derived from the proved spec: `specFiles_of_spec`), with the
files given back in a form that keeps the call's answer (`walFilesVS`): the snapshot pairs are the files' valid ones
(`walValidSnaps` of their history from their read position), or the files' incarnation is torn.

**The torn disjunct is not excluded, and cannot be from the restart's files.** A crash may tear the `Type` byte of a
frame past the history's records (`TailTorn`, `notes/axiom-review/w1-typebytes-design.md`); `walFilesC` says what the
history reads as, not what lies past it. Then Go's `validSnapshotEntries` reads on past the type-0 record (no
`default` arm) and may take a torn `Save`'s commit, so its list may hold a record above the files' commit: the list
is genuinely not the files' valid pairs. What saves the restart is `ReadAll`: on a torn incarnation it fails
(`WAL.ReadAll.spec`'s premise `⌜newest⌝ ∨ walTornI`, its `default` arm), and `openWALFromSnapshot` then `Fatal`s.
So the bridge carries the torn case to `openWALFromSnapshot` (`walFilesSnapT`: the newest pair, or torn), not away.

**The newest pair and `σ`'s base.** The newest valid pair from the files' read position is `σ`'s base (`σ.b`, its
term) when nothing is purged (`d.cut = 0`, `walFilesFacts_base_cut0`), and always once `ReadAll` succeeded from it
(`walFilesFacts_base_read`, `walReopened_base`); from `walFilesC` alone, with a cut read position, it is not
(the cut may fall after the files' newest record). `newestSnapIdx_pair`: `newestSnapshotEntry`'s position holds the
newest pair. Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartLeaves
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The loop of `newestSnapshotEntry` after `k ≥ 1` positions is at the newest pair of the first `k`. -/
theorem newestSnapIdx_fold_pair (snaps : List (w64 × w64)) : ∀ k, 0 < k → k ≤ snaps.length →
    walNewestPair (snaps.take k) =
      some (snaps.getD ((List.range k).foldl (newestSnapStep snaps) 0) (W64 0, W64 0)) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    have hk' : k < snaps.length := by omega
    rw [newestSnap_fold_succ, List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
    have hgk : snaps.getD k (W64 0, W64 0) = snaps[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [List.take_zero, List.nil_append, List.range_zero, List.foldl_nil]
      rw [show newestSnapStep snaps 0 0 = 0 by unfold newestSnapStep; split <;> rfl, hgk]; rfl
    · rw [walNewestPair_eq, List.foldl_append, ← walNewestPair_eq, ih hpos (by omega)]
      generalize (List.range k).foldl (newestSnapStep snaps) 0 = f
      unfold newestSnapStep
      rw [hgk]
      simp only [List.foldl_cons, List.foldl_nil, walNPStep]
      split
      · rw [hgk]
      · rfl

/-- **`newestSnapshotEntry`'s position holds the newest pair** (`walNewestPair`, what `walFilesSnap` names), for
at least one record. -/
theorem newestSnapIdx_pair (snaps : List (w64 × w64)) (h : snaps ≠ []) :
    walNewestPair snaps = some (snaps.getD (newestSnapIdx snaps) (W64 0, W64 0)) := by
  have hl : 0 < snaps.length := List.length_pos_iff.2 h
  have := newestSnapIdx_fold_pair snaps snaps.length hl (Nat.le_refl _)
  rw [List.take_length] at this
  exact this

/-- The valid pairs do not see the entries. -/
theorem walValidSnaps_map (f : EntryM → EntryM) (I : WalHist) (k : Nat) :
    walValidSnaps (I.map (walOpMapE f)) k = walValidSnaps I k := by
  unfold walValidSnaps
  rw [← List.map_drop, walLive_map, walLastHS_map, List.filterMap_map]
  congr 1
  congr 1
  funext o
  cases o <;> rfl

/-- **With nothing purged, the files' newest valid pair is `σ`'s base** (`walReadCut_base` at `0`). -/
theorem walFilesFacts_base_cut0 {id cid : w64} {σ : StorContents} {Hs : WalHist} {s : w64 × w64} {d : WalDur}
    (hf : walFilesFacts id cid σ Hs s d) (hc : d.cut = 0) : σ.base = entryID.mk s.2 s.1 := by
  obtain ⟨hHs, hrd, -, -, -, -, -, -, hs⟩ := hf
  have hHsI : Hs = (d.H.map WalOpG.toM).map (walOpMapE walEntUnwrap) := by rw [← hHs]; rfl
  rw [hc, ← walValidSnaps_map walEntUnwrap, ← hHsI] at hs
  exact walReadCut_base (by rw [walReadCut_zero]; exact hrd) hs

/-- **Once `ReadAll` succeeded from the files' newest valid pair, it is `σ`'s base** (any read position: as
`walReopenRead_eq`, the read's `walReadCut` is `walRead`'s, `walReadR_eq_openPos`, and its base is the pair,
`walReadCut_base`). -/
theorem walFilesFacts_base_read {id cid : w64} {σ : StorContents} {Hs : WalHist} {s : w64 × w64} {d : WalDur}
    {σr : StorContents} (hf : walFilesFactsC id cid σ Hs d)
    (hr : WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut s σr) : σ.base = entryID.mk s.2 s.1 := by
  obtain ⟨hHs, hrd, hcl, -, hidx, -, -, -⟩ := hf
  have hHsI : Hs = (d.H.map WalOpG.toM).map (walOpMapE walEntUnwrap) := by rw [← hHs]; rfl
  subst hHsI
  generalize d.H.map WalOpG.toM = I at hrd hcl hidx hr
  rw [walRead_map walEntUnwrap walEntUnwrap_index] at hrd
  obtain ⟨σ0, hr0, rfl⟩ := Option.map_eq_some_iff.1 hrd
  have hcl0 : walCommitLe I := walCommitLe_of_mapE walEntUnwrap walEntUnwrap_index hcl
  obtain ⟨k, -, hk, hsk, hat⟩ := hr
  obtain ⟨σk, hcut, -, -⟩ := WalEnc.walReadAt_cut hsk (fun _ => ⟨hcl0, σ0, hr0⟩) hat
  have hk0 : σk = σ0 := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [walReadCut_zero, hr0] at hcut
      exact (Option.some.inj hcut).symm
    · have hmax : ¬ walHasMaxIdx I :=
        walNoMax_of_mapE walEntUnwrap walEntUnwrap_index (B := 2 ^ 61 - 1) (by decide) hidx
      have hmem := walNewestPair_mem hsk.symm
      unfold walValidSnaps at hmem
      simp only [hk0, ↓reduceIte, List.nil_append] at hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨o, ho, hos⟩ := hmem
      cases o with
      | save _ _ => cases hos
      | drop _ => cases hos
      | snap m al =>
        simp only at hos
        split at hos
        · rename_i hle
          cases hos
          obtain ⟨j, hj, hjd⟩ := walLive_getElem?_of_mem ho
          rw [List.getElem?_drop] at hj
          rw [List.drop_drop] at hjd
          exact walReadR_eq_openPos (p := k) hk hmax
            ⟨k + j, m, al, hj, rfl, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hjd⟩
            hle hcl0 hr0 ⟨k, Nat.le_refl _, hcut⟩
        · cases hos
  subst hk0
  have hb := walReadCut_base hcut hsk
  exact hb

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A restart's files, as `ValidSnapshotEntries` returned the pairs `snaps` from them** (exclusive): `walFilesC`'s
parts at the incarnation `i` and durable state `d`, and the pairs are the files' valid ones (from their read position
`d.cut`), or the incarnation is torn (`walTornI`, persistent). -/
def walFilesVS (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (snaps : List (w64 × w64)) :
    IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d⌝ ∗
    (⌜snaps = walValidSnaps (d.H.map WalOpG.toM) d.cut⌝ ∨ WalFs.walTornI a.dir i))

/-- **The pairs' newest is the files' newest, or torn.** -/
theorem walFilesVS_snapT (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (snaps : List (w64 × w64)) (s : w64 × w64) (hs : walNewestPair snaps = some s) :
    walFilesVS a id cid σ Hs snaps ⊢ walFilesSnapT a id cid σ Hs s := by
  unfold walFilesVS walFilesSnapT
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, Hor⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  isplitr
  · ipureintro; exact hf
  icases Hor with (%he | #Ht)
  · ileft; ipureintro; rw [← he, hs]
  · iright; iexact Ht

/-- **At `newestSnapshotEntry`'s position** (`recoverSnapshot`'s `walSnaps[idx]`, for at least one record). -/
theorem walFilesVS_newestIdx (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (snaps : List (w64 × w64)) (h : snaps ≠ []) :
    walFilesVS a id cid σ Hs snaps ⊢
      walFilesSnapT a id cid σ Hs (snaps.getD (newestSnapIdx snaps) (W64 0, W64 0)) :=
  walFilesVS_snapT a id cid σ Hs snaps _ (newestSnapIdx_pair snaps h)

theorem walFilesVS_walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (snaps : List (w64 × w64)) :
    walFilesVS a id cid σ Hs snaps ⊢ walFilesC a id cid σ Hs true := by
  unfold walFilesVS walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, -⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => h8⟩

theorem walFilesSnapT_walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (s : w64 × w64) :
    walFilesSnapT a id cid σ Hs s ⊢ walFilesC a id cid σ Hs true := by
  unfold walFilesSnapT walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, -⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => h8⟩

theorem walFilesTorn_walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesTorn a id cid σ Hs ⊢ walFilesC a id cid σ Hs true := by
  unfold walFilesTorn walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, -⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => h8⟩

/-- (bootstrap restart S4-A, 2026-12-02) **A restart's files, nothing purged and not torn** (exclusive):
`walFilesC`'s parts at the incarnation `i` and durable state `d`, with two premises `walFilesC` does not give, each
pending a decision to add it there (and to the restart contracts), named here so that `recoverSnapshot.spec` takes
them visibly:
* **nothing purged** (`d.cut = 0`): the files are read from the first record, so the newest valid snapshot record
  is `σ`'s base (`walFilesFacts_base_cut0`). True of every deployment: nothing purges a WAL file while
  `MaxWALFiles = 0` (`walFilesC`'s docstring);
* **not torn** (`□ (walTornI a.dir i -∗ False)`): `ValidSnapshotEntries` returns the files' valid pairs. On a torn
  incarnation its list is any list (`wal.ValidSnapshotEntries.spec`'s torn disjunct), whose newest pair may lie
  above the backend's index with no `.snap.db` the caller holds for it, and `recoverSnapshot` would then take
  `RecoverSnapshotBackend`'s recovery branch and `Panic` on its error (before `openWALFromSnapshot`'s `Fatal`,
  which handles the torn case later). Not provable from `walFilesC`: a crash may tear a frame past the history. -/
def walFilesR (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0⌝ ∗ □ (WalFs.walTornI a.dir i -∗ False))

/-- The base pair of the records `σ`, as `(index, term)` (`snapPairOf`'s order). -/
abbrev basePair (σ : StorContents) : w64 × w64 := (σ.base.index', σ.base.term')

/-- **Nothing purged and not torn: the files at `σ`'s base pair** (`walFilesFacts_base_cut0`). -/
theorem walFilesR_walFilesSnap (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesR a id cid σ Hs ⊢ walFilesSnap a id cid σ Hs (basePair σ) := by
  unfold walFilesR walFilesSnap
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, -⟩
  obtain ⟨hfc, hcut⟩ := hf
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  cases hs : walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) with
  | none =>
    exfalso
    rw [walNewestPair_none, hcut] at hs
    simp [walValidSnaps] at hs
  | some s =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfc
    have hb := walFilesFacts_base_cut0 (s := s) ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs.symm⟩ hcut
    have hs' : s = basePair σ := by
      unfold basePair; rw [hb]
    rw [← hs']
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs.symm⟩

theorem walFilesR_walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesR a id cid σ Hs ⊢ walFilesC a id cid σ Hs true := by
  iintro H
  iapply walFilesSnap_walFilesC
  iapply walFilesR_walFilesSnap $$ H

section reopened
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **After `openWALFromSnapshot`, the snapshot pair it opened at is `σ`'s base** (`walFilesFacts_base_read`). -/
theorem walReopened_base (a : WalA GF) (inj : go.BasicIntoValInj) (id cid : w64) (w : Loc) (σ : StorContents)
    (Hs : WalHist) (s : w64 × w64) (σr : StorContents) :
    walReopened a inj id cid w σ Hs s σr ⊢
      walReopened a inj id cid w σ Hs s σr ∗ ⌜σ.base = entryID.mk s.2 s.1⌝ := by
  unfold walReopened
  iintro ⟨%i, %d, %d', H1, H2, H3, H4, H5, H6, H7, H8, %hf, H9⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9]
  · iexists i, d, d'
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9
    ipureintro; exact hf
  · ipureintro
    exact walFilesFacts_base_read hf.1 hf.2.2.2.2.2

end reopened

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`ValidSnapshotEntries(lg, dir)` on a restart's files** (see the file header): in the WAL area `a` (its
directory named `wal` in the area's root), with the files a restart holds (`walFilesC a id cid σ Hs true`) and the
area's share beside them (`walAreaHeld`): the share back, and an error with the files back, or the pairs `snaps`
returned (frozen `*walpb.Snapshot`s, `walSnapsAt`) with the files as the call saw them (`walFilesVS`: the files'
valid pairs, or a torn incarnation). Derived from `wal.ValidSnapshotEntries.spec` (`specFiles_of_spec`). -/
abbrev wal.ValidSnapshotEntries.specFiles : Prop :=
  ∀ [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp),
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      walFilesC a id cid σ Hs true ∗ walAreaHeld a qp }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ walFilesC a id cid σ Hs true) ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
         walFilesVS a id cid σ Hs snaps) }}

/-- **`specFiles` from the proved spec**: its update committed at once on the directory the files hold (`au_own`),
the call permission's halves joined for the call and split back. -/
theorem wal.ValidSnapshotEntries.specFiles_of_spec
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr) :
    wal.ValidSnapshotEntries.specFiles (GF := GF) (hG := hG) := by
  intro _inj lg a id cid σ Hs qp hia hca hpf
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hzap, Hfiles, Harea⟩ HΦ
  iunfold walFilesC at Hfiles
  icases Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  iunfold WalFs.walDiskAtI at Hdisk
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d) (fun x => x) WalFs.walAuMask $$ Hdisk
  wp_apply (hVSE lg a.R a.jr a.r a.dir go!"wal" qp
      (fun o => iprop(⌜o = some d⌝ ∗ WalFs.walDirIsI a.dir i (some d))) i hia hnm hca hpf)
    $$ [Hzap Hpath Hres Hcp Htok Hau] as %sl %err ⟨Hpath, Hres, Hcp, Htok, %o, ⟨%ho, Hdisk⟩, Hr⟩
  · iframe; iframe #
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  ihave Hdisk : WalFs.walDiskAtI a.dir i d $$ [Hdisk]
  · iunfold WalFs.walDiskAtI; iexact Hdisk
  iapply HΦ
  isplitl [Hpath Hres Hcp2]
  · iunfold walAreaHeld
    iframe; iframe #
  icases Hr with (%hne | ⟨%d', %ps, %hd', #Hsl, Hs⟩)
  · ileft
    isplitr
    · ipureintro; exact hne
    iunfold walFilesC
    iexists i, d
    iframe; iframe #
    ipureintro; exact hf
  · rw [ho] at hd'
    cases hd'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
    have hfc : walFilesFactsC id cid σ Hs d := ⟨h1, h2, h3, h4, h5, h6, h7, h8 rfl⟩
    iright
    icases Hs with (Hs | ⟨#Ht, %L, Hs⟩)
    · iexists ps, walValidSnaps (d.H.map WalOpG.toM) d.cut
      isplitr
      · iexact Hsl
      isplitl [Hs]
      · iexact Hs
      iunfold walFilesVS
      iexists i, d
      iframe; iframe #
      isplitr
      · ipureintro; exact hfc
      ileft; ipureintro; rfl
    · iexists ps, L
      isplitr
      · iexact Hsl
      isplitl [Hs]
      · iexact Hs
      iunfold walFilesVS
      iexists i, d
      iframe Hdisk Hn Htok Hcp1
      isplitr
      · ipureintro; exact hfc
      iright; iexact Ht

/-- (bootstrap restart S4-A, 2026-12-02) **`ValidSnapshotEntries(lg, dir)` on a restart's files, nothing purged
and not torn** (`walFilesR`): the share back, the files back unchanged, and an error or the pairs `snaps` returned
(frozen `*walpb.Snapshot`s), the files' valid ones, whose newest is `σ`'s base pair. Derived from
`wal.ValidSnapshotEntries.spec` (`specFilesR_of_spec`). -/
abbrev wal.ValidSnapshotEntries.specFilesR : Prop :=
  ∀ [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp),
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      walFilesR a id cid σ Hs ∗ walAreaHeld a qp }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗ walFilesR a id cid σ Hs ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
         ⌜snaps ≠ [] ∧ walNewestPair snaps = some (basePair σ)⌝) }}

/-- **`specFilesR` from the proved spec** (as `specFiles_of_spec`; the torn disjunct refuted by the files'
`□ (walTornI -∗ False)`). -/
theorem wal.ValidSnapshotEntries.specFilesR_of_spec
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr) :
    wal.ValidSnapshotEntries.specFilesR (GF := GF) (hG := hG) := by
  intro _inj lg a id cid σ Hs qp hia hca hpf
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hzap, Hfiles, Harea⟩ HΦ
  iunfold walFilesR at Hfiles
  icases Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf, #Hnt⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  iunfold WalFs.walDiskAtI at Hdisk
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d) (fun x => x) WalFs.walAuMask $$ Hdisk
  wp_apply (hVSE lg a.R a.jr a.r a.dir go!"wal" qp
      (fun o => iprop(⌜o = some d⌝ ∗ WalFs.walDirIsI a.dir i (some d))) i hia hnm hca hpf)
    $$ [Hzap Hpath Hres Hcp Htok Hau] as %sl %err ⟨Hpath, Hres, Hcp, Htok, %o, ⟨%ho, Hdisk⟩, Hr⟩
  · iframe; iframe #
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  ihave Hdisk : WalFs.walDiskAtI a.dir i d $$ [Hdisk]
  · iunfold WalFs.walDiskAtI; iexact Hdisk
  iapply HΦ
  isplitl [Hpath Hres Hcp2]
  · iunfold walAreaHeld
    iframe; iframe #
  isplitl [Hdisk Htok Hcp1]
  · iunfold walFilesR
    iexists i, d
    iframe; iframe #
    ipureintro; exact hf
  icases Hr with (%hne | ⟨%d', %ps, %hd', #Hsl, Hs⟩)
  · ileft; ipureintro; exact hne
  · rw [ho] at hd'
    cases hd'
    icases Hs with (Hs | ⟨#Ht, -⟩)
    rotate_left
    · iexfalso; iapply Hnt $$ Ht
    iright
    iexists ps, walValidSnaps (d.H.map WalOpG.toM) d.cut
    iframe Hsl Hs
    ipureintro
    -- the newest pair of the files' valid pairs at their read position `0` is `σ`'s base
    obtain ⟨hfc, hcut⟩ := hf
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfc
    cases hsn : walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) with
    | none =>
      exfalso
      rw [walNewestPair_none, hcut] at hsn
      simp [walValidSnaps] at hsn
    | some s =>
      have hb := walFilesFacts_base_cut0 (s := s) ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsn.symm⟩ hcut
      refine ⟨fun he => (by rw [he] at hsn; cases hsn), ?_⟩
      unfold basePair; rw [hb]

end spec

end EtcdGrove
end Perennial
