/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; branch `robust-scaffold-wal/2026-12-09`, not for landing).** The WAL
store's crash law, per representation: from the crash view (`walCrashWal`), the representation `walRep h w` at the old
generation and the new generation's lock token and the WAL directory's call permission's half, the next generation's
closed representation `walRepC` at a `walAbsCrash` successor `w'` of `w`. A fresh WAL stays fresh (`none`, `made md []`),
a pending birth (`made md (c :: H) 0`) is born or not by the crash (`walAbsCrash_pending`), a saved WAL keeps a prefix at
least its synced one (risk (a)), a closed one its whole history (`walFilesK_crash`). A born WAL whose history is lent
(`walLentAt`, decision (c)) is not crashed here: `walRep_crash` hands its lent arm back with the crash view and the
tokens, for `walRepR_born_crash` (`WalBornCrash.lean`), which crashes the history the client returns. The closed files a crash leaves are
`walFilesK` at the new generation's incarnation `0` (synced to their history, nothing purged: `walHistH_crashK`), with
the lock token and the call permission's half (`walFilesH`).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsHBlank
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore") **An unnamed WAL with nothing saved, not known clean**, of
metadata `md`, at some incarnation: `wal.Discard`'s window on area D's torn WAL (after `AU₁`'s rename, the WAL at
`dir.tmp`'s incarnation `i + 1`, `{d with named := false}`, `bootstrap.go:76-101` at etcd `94728676f`). A crash drops it
or keeps it unnamed (`walDiskAt_crash_blank_keep`), which `walRepC .none`'s third disjunct holds (`walUnnTorn_crash`). -/
def walUnnTorn (a : WalA GF) (md : WalMeta) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ ⌜walNoSaveD d ∧ d.metadata = md ∧ d.named = false⌝)

instance walUnnTorn_timeless (a : WalA GF) (md : WalMeta) : Timeless (walUnnTorn a md) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walUnnTorn; infer_instance

/-- **The WAL's closed representation over the area `a`** (a generation's start, after a crash): `none`: no WAL, or
one with nothing saved, clean; `made md [] 0`: a WAL with nothing saved, clean, the metadata `md`, or its closed files
at the empty history in `walFilesK`'s form (named, synced to `0`, nothing purged, `H = []`), **without** `walFilesH`
(area D's amendment, 2026-12-09: code holds it, in `walAreaTornAK`, as the restart's `walClosedC_split` gives it to
code: `Exist`/`Unsaved`/`Discard` need the lock token and the directory's call permission), and **not
clean**: a pending birth whose first `Save` wrote its frames (`wal.go:1489` at etcd `94728676f`) and crashed before the
sync (`:1540`) keeps the empty prefix (`walRepC_ofK` at `Hc = []`) with the frames' bytes in the file, which `ReadAll`
tolerates as `io.ErrUnexpectedEOF` (H7 lead, coordinator-approved 2026-12-09; until then `walFilesC … [] true`);
`made md H m`, `H` non-empty: its closed files (`walFilesC`) at a history `Hs` the abstract one
describes (`walReadsOf`, finding B), at rest: `walFilesK` (at an incarnation `i`, synced to `|Hs|`, nothing purged) and
`walFilesH` (n4b's strengthening of the saved arm, 2026-12-09: the restart's `walClosedC` is this, `walRepC_closed`).
(H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore") `none`'s WAL may also be unnamed and not clean (what a crash of
`Discard`'s window on a torn WAL leaves, `walUnnTorn_crash`), and `made md [] 0` has a third disjunct, that window
itself (`walUnnTorn`: `btfDiscUpd` needs `notCrashed`, so `AU₁` cannot move the abstract state to `none`). -/
def walRepC (a : WalA GF) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i ∨ ⌜∀ d, o = some d → d.named = false⌝))
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ((∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
          ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
        (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗
          ⌜md = walMetaEnc id cid⌝) ∨
        walUnnTorn a md))
  | .made md (c :: H) m =>
      iprop(∃ (i : Nat) (σ : StorContents) (id cid : w64) (Hs : WalHist), walFilesK a id cid i σ Hs false ∗
        walFilesH a ∗ ⌜md = walMetaEnc id cid ∧ m = Hs.length ∧ c :: H = walReadsOf Hs⌝)

/-- (Area D, #92 H7, 2026-12-09; ledger "Area D") **The WAL area `a`, whose WAL directory is `dir`, holding a named
blank WAL that may be torn**, without its crash token: the area's exclusive rows (`walAreaBlankAK`'s body without
`walFilesRK`) and the files' code-held part `walFilesH a` (the lock token and the WAL directory's half call
permission, as `walFilesRK` holds them for a blank WAL). The WAL's files are `walRepC`'s `[]` arm 2 (`walFilesK … []
false`, not clean), in the store. What a pending birth's crash leaves when its first `Save`
wrote its frames and did not sync them (`wal.go:1489` at etcd `94728676f`); Go's next `bootstrap` finds it with `Exist`
`true` and `Unsaved` `true` (a torn last record, `unsaved.go`) and discards it (`bootstrap.go:76-101`). -/
def walAreaTornAK (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ∗
    walFilesH a)

theorem walRead_nil : walRead [] = some EtcdGrove.walFresh := by
  first | rfl | simp [walRead, walLive, walFoldChkFrom]

theorem walImg_nil {E : Type} {I : List (WalOpG E)} (h : walImg ([] : List (WalOpG E)) 0 I) : I = [] := by
  obtain ⟨j, -, hj, hI | ⟨_, _, _, hh, _⟩⟩ := h
  · simp at hj; subst hj; simpa using hI
  · simp at hh

/-- **The history across a crash, at the kept files' form** (`walHistH_crash` at `walFilesK`): `walHistH`'s
`pur = 0` makes the files a crash leaves `walFilesK`'s at the new generation's incarnation `0`, synced to the prefix
(`walFilesK_crash`). -/
theorem walHistH_crashK (h : WalH GF) (W' : WalFs.WalGS GF) (Hs : WalHist) (n : Nat)
    (id cid : w64) (hmd : h.md = walMetaEnc id cid) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc n ⊢
      walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
        ∀ σ' : StorContents, ⌜walRead (Hs.take j) = some σ' ∧ walCommitLe (Hs.take j) ∧
            walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j)⌝ -∗
          walFilesK { h.toWalA with W := W' } id cid 0 σ' (Hs.take j) false := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩, #Hs⟩
  obtain ⟨hm, hsz, hes, hH, hcut⟩ := hf
  icases walFilesK_crash h.toWalA W' h.γ.inc d n id cid (by rw [hm]; exact hmd) hsz (hes rfl) hcut.2 $$
    [Hcs Hd Hs Hn] with ⟨Hd, %j, %hj, Hf⟩
  · iframe Hcs Hd Hs Hn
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

/-- **The store's crash law, per representation** (see the file header). -/
theorem walRep_crash (h : WalH GF) (W' : WalFs.WalGS GF) (w : WalAbs) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walRep h w ∗ WalFs.walUnlockedTok (W := W') ∗
      Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ⊢
      (∃ w', ⌜walAbsCrash w w'⌝ ∗ walRepC { h.toWalA with W := W' } w') ∨
      (∃ (md : WalMeta) (m : Nat), ⌜∃ H, w = .made md H m⌝ ∗ walLentAt h md m ∗
        WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W') ∗
        Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨Hcs, Hr, Hu, Hc⟩
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · -- `none`: the directory's fragment
    unfold walRep
    icases Hr with ⟨%i, %o, Hr⟩
    iunfold walNoSaveF0I at Hr
    icases Hr with ⟨Hd, %hD, Hcl, -⟩
    ileft
    iexists WalAbs.none
    isplitr
    · ipureintro; rfl
    unfold walRepC
    dsimp only
    rcases o with _ | d
    · ihave Hd : WalFs.walAbsentI (W := h.W) h.dir i $$ [Hd]
      · iunfold WalFs.walAbsentI; iexact Hd
      icases WalFs.walAbsent_crash_keep h.W W' h.dir i $$ Hcs Hd with ⟨-, Ha⟩
      iexists 0, none
      isplitl [Ha]
      · iunfold WalFs.walAbsentI at Ha; iexact Ha
      isplitr
      · ipureintro; intro d hd; cases hd
      ileft; ipureintro; rfl
    · icases Hcl with (%he | #Hcl)
      · cases he
      have hd := hD d rfl
      ihave Hd : WalFs.walDiskAtI (W := h.W) h.dir i d $$ [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      icases WalFs.walDiskAt_crash_clean_keep0 h.W W' h.dir i d hd.1 $$ Hcs Hd Hcl with
        ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, %hIk, Hd', #Hcl'⟩)⟩
      · iexists 0, none
        isplitl [Ha]
        · iunfold WalFs.walAbsentI at Ha; iexact Ha
        isplitr
        · ipureintro; intro d hd; cases hd
        ileft; ipureintro; rfl
      · obtain ⟨hI, hk⟩ := hIk
        have hI0 := walImg_nil (hd.1 ▸ hI)
        subst hI0
        iexists 0, some { d with H := [], cut := k, unl := min d.unl 0, pur := min d.pur 0 }
        isplitl [Hd']
        · iunfold WalFs.walDiskAtI at Hd'; iexact Hd'
        isplitr
        · ipureintro
          intro d' hd'
          cases hd'
          obtain ⟨-, -, hm, hs, -⟩ := hd
          have hk0 : k = 0 := Nat.le_zero.mp (Nat.le_trans hk (Nat.min_le_right _ _))
          exact ⟨rfl, hk0, hm, hs, Nat.min_zero _⟩
        iright; ileft; iexact Hcl'
  · -- `made md [] m`: nothing saved
    unfold walRep
    icases Hr with ⟨%hm, Hr⟩
    subst hm
    icases Hr with (Hr | Hr | Hl)
    · -- closed: named and clean
      icases Hr with ⟨%i, %d, Hr, %hmd⟩
      ileft
      iexists WalAbs.made md [] 0
      isplitr
      · ipureintro; exact ⟨0, Nat.le_refl _, Nat.le_refl _, rfl⟩
      unfold walRepC
      dsimp only
      isplitr
      · ipureintro; rfl
      iunfold walNoSaveF0I at Hr
      icases Hr with ⟨Hd, %hD, Hcl, Harm⟩
      icases Hcl with (%he | #Hcl)
      · cases he
      icases Harm with (%h1 | ⟨-, #Hn⟩ | %h3)
      · cases h1.1
      rotate_left
      · cases h3
      have hd := hD d rfl
      ihave Hd : WalFs.walDiskAtI (W := h.W) h.dir i d $$ [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      icases WalFs.walDiskAt_crash_clean_named_keep h.W W' h.dir i d hd.1 $$ Hcs Hd Hn Hcl with
        ⟨-, %I, %k, %hIk, Hd', #Hcl'⟩
      obtain ⟨hI, hk⟩ := hIk
      have hI0 := walImg_nil (hd.1 ▸ hI)
      subst hI0
      ileft
      iexists 0, { d with H := [], cut := k, unl := min d.unl 0, pur := min d.pur 0 }
      iframe Hcl'
      isplitl [Hd']
      · iexact Hd'
      ipureintro
      obtain ⟨-, -, hm, hs, -⟩ := hd
      have hk0 : k = 0 := Nat.le_zero.mp (Nat.le_trans hk (Nat.min_le_right _ _))
      exact ⟨⟨rfl, hk0, hm, hs, Nat.min_zero _⟩, hmd⟩
    · -- open as `h` at the empty history
      icases Hr with ⟨Hr, %hmd⟩
      ileft
      iexists WalAbs.made md [] 0
      isplitr
      · ipureintro; exact ⟨0, Nat.le_refl _, Nat.le_refl _, rfl⟩
      unfold walRepC
      dsimp only
      isplitr
      · ipureintro; rfl
      iunfold walNoSaveF1 at Hr
      icases Hr with ⟨HH, #Hcl, %hb⟩
      icases walHistH_crash_blank_clean h W' $$ [Hcs HH Hcl] with ⟨-, %d', Hd', %hd', -, #Hcl'⟩
      · iframe Hcs HH Hcl
      ileft
      iexists 0, d'
      iframe Hcl'
      isplitl [Hd']
      · iexact Hd'
      ipureintro
      obtain ⟨hH, hcut, hm, hs, hp⟩ := hd'
      obtain ⟨-, id, cid, hid⟩ := hb
      exact ⟨⟨hH, hcut, ⟨id, cid, hm.trans hid⟩, hs, hp⟩, hm.trans hmd⟩
    · -- open, its history lent since `Create`: as the born lent arm
      iright
      iexists md, 0
      isplitr
      · ipureintro; exact ⟨[], rfl⟩
      iframe Hl Hcs Hu Hc
  · -- `made md (c :: H) m`
    unfold walRep
    icases Hr with (Hl | ⟨%i, %σ, %id, %cid, %Hs, HK, %hr⟩)
    · -- lent: the history is the client's; its crash is `walRepR_born_crash`, through the client's crash law
      iright
      iexists md, m
      isplitr
      · ipureintro; exact ⟨c :: H, rfl⟩
      iframe Hl Hcs Hu Hc
    · -- closed: the whole history kept (synced to its end)
      obtain ⟨-, hid, hm, hab⟩ := hr
      iunfold walFilesK at HK
      icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
      obtain ⟨hfc, -, hpur⟩ := hf
      replace hfc : walFilesFactsC id cid σ Hs d := by simpa using hfc
      have hdl : (walSrvHist d.H).length = d.H.length := by simp [walSrvHist]
      icases walFilesK_crash h.toWalA W' i d Hs.length id cid hfc.2.2.2.2.2.1 hfc.2.2.2.2.2.2.1
        hfc.2.2.2.2.2.2.2 hpur $$ [Hcs Hd Hsy Hn] with ⟨-, %j, %hj, Hf⟩
      · iframe Hcs Hd Hsy Hn
      have e : (walSrvHist d.H).take j = Hs := by
        rw [← hfc.1] at hj ⊢
        rw [hdl] at hj
        rw [List.take_of_length_le (by rw [hdl]; omega)]
      have hpre : walRead ((walSrvHist d.H).take j) = some σ ∧ walCommitLe ((walSrvHist d.H).take j) ∧
          walCommitMono ((walSrvHist d.H).take j) ∧ walIdxLe (2 ^ 61 - 1) ((walSrvHist d.H).take j) := by
        rw [e]; exact ⟨hfc.2.1, hfc.2.2.1, hfc.2.2.2.1, hfc.2.2.2.2.1⟩
      ihave Hf := Hf $$ %σ %hpre
      have hlen : (c :: H).length = m := by rw [hab, walReadsOf_length, hm]
      ileft
      iexists WalAbs.made md (c :: H) m
      isplitr
      · ipureintro
        exact ⟨m, Nat.le_refl _, Nat.le_of_eq hlen.symm, by rw [List.take_of_length_le (Nat.le_of_eq hlen)]⟩
      unfold walRepC
      dsimp only
      iexists 0, σ, id, cid, (walSrvHist d.H).take j
      iframe Hf
      isplitl [Hu Hc]
      · unfold walFilesH
        isplitl [Hu]
        · iexact Hu
        · iexact Hc
      ipureintro
      rw [e]
      exact ⟨hid, hm, hab⟩

/-- (Area D) **A torn blank WAL's closed files cross a crash**: the files of `walRepC`'s `[]` arm 2 at the area `a`
(`walFilesK … [] false`) and the crash view give that arm's content at
the new generation's names `{a with W := W'}`, at its first incarnation (`walFilesK_crash` at the synced mark `0`: the
empty history's prefixes are empty). -/
theorem walFilesK_nil_crash (a : WalA GF) (W' : WalFs.WalGS GF) (md : WalMeta) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗ ⌜md = walMetaEnc id cid⌝) ⊢
      ∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK { a with W := W' } id cid i σ [] false ∗
        ⌜md = walMetaEnc id cid⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, ⟨%i, %σ, %id, %cid, Hk, %hmd⟩⟩
  iunfold walFilesK at Hk
  icases Hk with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  obtain ⟨⟨hH, hr, hcl, hmono, hidx, hmd', hsz, hes⟩, -, hpur⟩ := hf
  icases walFilesK_crash a W' i d 0 id cid hmd' hsz hes hpur $$ [Hcs Hd Hsy Hn] with ⟨-, %j, %hj, Hw⟩
  · iframe Hcs Hd Hsy Hn
  simp only [Bool.false_eq_true, ite_false] at hH hr hcl hmono hidx
  have ht : (walSrvHist d.H).take j = [] := by rw [hH]; exact List.take_nil
  rw [ht]
  have hp := And.intro hr (And.intro hcl (And.intro hmono hidx))
  ihave Hk := Hw $$ %σ %hp
  iexists 0, σ, id, cid
  iframe Hk
  ipureintro; exact hmd

/-- (Area D) `walFilesK_nil_crash` as `walRepC`'s `[]` arm at the new generation. -/
theorem walRepC_torn_crash (a : WalA GF) (W' : WalFs.WalGS GF) (md : WalMeta) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗ ⌜md = walMetaEnc id cid⌝) ⊢
      walRepC { a with W := W' } (.made md [] 0) := by
  iintro H
  ihave H := walFilesK_nil_crash a W' md $$ H
  simp only [walRepC]
  isplitr
  · ipureintro; trivial
  iright; ileft
  iexact H

/-- (Area D) **The torn blank WAL's area rows at the new generation** (a fold): the area's exclusive rows a crash
boot gives at the new generation's names `W'`, with the new generation's `walFilesH` (the lock token and the WAL
directory's half call permission the crash boot gives code), are `walAreaTornAK` there. -/
theorem walAreaTornAK_crash (a : WalA GF) (W' : WalFs.WalGS GF) (dir : GoString)
    (hp : a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := W'
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
       Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
       Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ∗ walFilesH { a with W := W' } ⊢
      walAreaTornAK { a with W := W' } dir := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro H
  unfold walAreaTornAK
  isplitr
  · ipureintro; exact hp
  iexact H

/-! ### (H7-tornstore) The crash of `walRepC .none`, and of the unnamed torn WAL -/

/-- No WAL at `i` crosses a crash to `walRepC .none` at the new generation. -/
theorem walAbsent_crash_none (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walCrashWal a.W W' ∗ WalFs.walDirIsI (W := a.W) a.dir i none)) ⊢
      walRepC { a with W := W' } .none := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hd⟩
  ihave Hd : WalFs.walAbsentI (W := a.W) a.dir i $$ [Hd]
  · iunfold WalFs.walAbsentI; iexact Hd
  icases WalFs.walAbsent_crash_keep a.W W' a.dir i $$ Hcs Hd with ⟨-, Ha⟩
  unfold walRepC
  dsimp only
  iexists 0, none
  isplitl [Ha]
  · iunfold WalFs.walAbsentI at Ha; iexact Ha
  isplitr
  · ipureintro; intro d hd; cases hd
  ileft; ipureintro; rfl

/-- A clean WAL with nothing saved at `i` crosses a crash to `walRepC .none` (`walDiskAt_crash_clean_keep0`). -/
theorem walClean_crash_none (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (d : WalDur) (hd : walNoSaveD d) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walCrashWal a.W W' ∗ WalFs.walDirIsI (W := a.W) a.dir i (some d) ∗
       WalFs.walCleanI (W := a.W) a.dir i)) ⊢
      walRepC { a with W := W' } .none := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hd, #Hcl⟩
  ihave Hd : WalFs.walDiskAtI (W := a.W) a.dir i d $$ [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  icases WalFs.walDiskAt_crash_clean_keep0 a.W W' a.dir i d hd.1 $$ Hcs Hd Hcl with
    ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, %hIk, Hd', #Hcl'⟩)⟩
  · unfold walRepC
    dsimp only
    iexists 0, none
    isplitl [Ha]
    · iunfold WalFs.walAbsentI at Ha; iexact Ha
    isplitr
    · ipureintro; intro d hd; cases hd
    ileft; ipureintro; rfl
  · obtain ⟨hI, hk⟩ := hIk
    have hI0 := walImg_nil (hd.1 ▸ hI)
    subst hI0
    unfold walRepC
    dsimp only
    iexists 0, some { d with H := [], cut := k, unl := min d.unl 0, pur := min d.pur 0 }
    isplitl [Hd']
    · iunfold WalFs.walDiskAtI at Hd'; iexact Hd'
    isplitr
    · ipureintro
      intro d' hd'
      cases hd'
      obtain ⟨-, -, hm, hs, -⟩ := hd
      have hk0 : k = 0 := Nat.le_zero.mp (Nat.le_trans hk (Nat.min_le_right _ _))
      exact ⟨rfl, hk0, hm, hs, Nat.min_zero _⟩
    iright; ileft; iexact Hcl'

/-- (Ledger "#92 H7-tornstore", crash lemma (a)) **An unnamed WAL with nothing saved crosses a crash to `walRepC
.none`**: the crash drops it (it is unnamed) or keeps it at the new generation's incarnation `0`, still unnamed (a
crash keeps `named`) with nothing saved (the empty history's images are empty), `walRepC .none`'s third disjunct;
clean or not, nothing asked (`walDiskAt_crash_any_keep0`, `walDiskAt_crash_blank_keep`'s core). -/
theorem walUnn_crash_none (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (d : WalDur) (hd : walNoSaveD d)
    (hn : d.named = false) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walCrashWal a.W W' ∗ WalFs.walDirIsI (W := a.W) a.dir i (some d))) ⊢
      walRepC { a with W := W' } .none := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hd⟩
  ihave Hd : WalFs.walDiskAtI (W := a.W) a.dir i d $$ [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  icases WalFs.walDiskAt_crash_any_keep0 a.W W' a.dir i d $$ Hcs Hd with
    ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, %hIk, Hd'⟩)⟩
  · unfold walRepC
    dsimp only
    iexists 0, none
    isplitl [Ha]
    · iunfold WalFs.walAbsentI at Ha; iexact Ha
    isplitr
    · ipureintro; intro d hd; cases hd
    ileft; ipureintro; rfl
  · obtain ⟨hI, hk⟩ := hIk
    have hI0 := walImg_nil (hd.1 ▸ hI)
    subst hI0
    unfold walRepC
    dsimp only
    iexists 0, some { d with H := [], cut := k, unl := min d.unl 0, pur := min d.pur 0 }
    isplitl [Hd']
    · iunfold WalFs.walDiskAtI at Hd'; iexact Hd'
    isplitr
    · ipureintro
      intro d' hd'
      cases hd'
      obtain ⟨-, -, hm, hs, -⟩ := hd
      have hk0 : k = 0 := Nat.le_zero.mp (Nat.le_trans hk (Nat.min_le_right _ _))
      exact ⟨rfl, hk0, hm, hs, Nat.min_zero _⟩
    iright; iright; ipureintro
    intro d' hd'; cases hd'; exact hn

/-- **`walRepC .none` crosses a crash to itself**, each of its three disjuncts (absent, clean, unnamed). -/
theorem walRepC_none_crash (a : WalA GF) (W' : WalFs.WalGS GF) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walRepC a .none ⊢
      walRepC { a with W := W' } .none := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hr⟩
  iunfold walRepC at Hr
  icases Hr with ⟨%i, %o, Hd, %hD, Hcl⟩
  rcases o with _ | d
  · iapply walAbsent_crash_none a W' i
    isplitl [Hcs]
    · iexact Hcs
    · iexact Hd
  · icases Hcl with (%he | #Hcl | %hn)
    · cases he
    · iapply walClean_crash_none a W' i d (hD d rfl)
      isplitl [Hcs]
      · iexact Hcs
      isplitl [Hd]
      · iexact Hd
      · iexact Hcl
    · iapply walUnn_crash_none a W' i d (hD d rfl) (hn d rfl)
      isplitl [Hcs]
      · iexact Hcs
      · iexact Hd

/-- (Ledger "#92 H7-tornstore") **`walRepC`'s unnamed torn disjunct crosses a crash to `walRepC .none`** (the window of
`Discard` on area D: the WAL at `dir.tmp`'s side of the rename, dropped or kept unnamed). -/
theorem walUnnTorn_crash (a : WalA GF) (W' : WalFs.WalGS GF) (md : WalMeta) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walUnnTorn a md ⊢
      walRepC { a with W := W' } .none := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hu⟩
  iunfold walUnnTorn at Hu
  icases Hu with ⟨%i, %d, Hd, %h⟩
  iapply walUnn_crash_none a W' i d h.1 h.2.2
  isplitl [Hcs]
  · iexact Hcs
  · iunfold WalFs.walDiskAtI at Hd; iexact Hd

end crash

end Robust
end EtcdGrove
end Perennial
