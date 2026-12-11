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

/-- **A pre-crash history with no snapshot record** (#92 D22, P22): what area D's files carry of the pre-crash
history `walPreH` names. Go: `SaveSnapshot` is never called before the first `Save` is synced (fork `94728676f`:
raft's `SaveSnap`, `server/etcdserver/raft.go:269`, needs a `MsgSnap`, which comes only after the member answered after
`Save`, `:276`; the apply thread's snapshot waits on `notifyc`, `server.go:1004`, sent after `Save`, `raft.go:296`,
`:319`), so an unborn WAL's history, synced or not, holds none. -/
def walNoSnapH (H0 : List (WalOpG WalEnt)) : Prop :=
  ∀ o ∈ H0, ∀ m al, o ≠ WalOpG.snap m al

theorem walNoSnapH_nil : walNoSnapH [] := by simp [walNoSnapH]

theorem snapLone_of_noSnap {H : List (WalOpG WalEnt)} (h : walNoSnapH H) : snapLone H := by
  intro k m al hk
  exact absurd rfl (h _ (List.mem_iff_getElem?.2 ⟨k, hk⟩) m al)

/-- `snapLone` of a durable history from its server view's. -/
theorem snapLone_of_srv [GooseExts] {H : List (WalOpG WalEnt)} (hs : snapLone (walSrvHist H)) : snapLone H := by
  intro k m al hk
  have hk' : (walSrvHist H)[k]? = some (WalOpG.snap m al) := by
    simp [walSrvHist, List.getElem?_map, hk, WalOpG.toM, walOpMapE]
  obtain ⟨h1, h2, h3⟩ := hs k m al hk'
  refine ⟨by simpa [walSrvHist] using h1, h2, fun o ho => ?_⟩
  have ho' : walOpMapE walEntUnwrap o.toM ∈ (walSrvHist H).take k := by
    unfold walSrvHist
    rw [← List.map_take, ← List.map_take]
    exact List.mem_map_of_mem (List.mem_map_of_mem ho)
  obtain ⟨h, he, hc⟩ := h3 _ ho'
  cases o with
  | save h' es =>
    simp only [WalOpG.toM, walOpMapE, WalOpG.save.injEq, List.map_eq_nil_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨h', rfl, hc⟩
  | snap m' al' => simp [WalOpG.toM, walOpMapE] at he
  | drop h' => simp [WalOpG.toM, walOpMapE] at he

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (#92 D22 part 3, item 6) **The generation's pre-crash history of the WAL directory holds at most a lone snapshot
record** (persistent): what area D's files carry (`walRepC`'s `[]` arm 2), for `tornLawF.law`'s `walPreH a.dir H0` and
`snapLone H0` premises. A repeated crash of area D carries it (`walFilesK_nil_crash_pre`); a pending birth's crash at the
kept prefix `[]` makes it (`walHistH_preH_crash`). -/
def walPreLone (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ H0, WalFs.walPreH a.dir H0 ∗ ⌜snapLone H0⌝)

instance walPreLone_persistent (a : WalA GF) : Persistent (walPreLone a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreLone; infer_instance

instance walPreLone_timeless (a : WalA GF) : Timeless (walPreLone a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreLone; infer_instance

/-- (#92 D22 part 3, item 6, the `(2, 0)` arm) **`walPreLone`, or the WAL known clean at `i`**: what the unnamed WAL
with nothing saved carries (`walNoneU`, `walUnnAt`). The torn probe refutes the clean side (`walCleanI_not_torn`), and
a clean WAL crosses a crash clean (`walDiskAt_crash_clean_keep0`), which asks nothing of the pre-crash history. -/
def walPreLoneC (a : WalA GF) (i : Nat) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(walPreLone a ∨ WalFs.walCleanI a.dir i)

instance walPreLoneC_persistent (a : WalA GF) (i : Nat) : Persistent (walPreLoneC a i) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreLoneC; infer_instance

instance walPreLoneC_timeless (a : WalA GF) (i : Nat) : Timeless (walPreLoneC a i) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreLoneC; infer_instance

/-- (H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore") **An unnamed WAL with nothing saved, not known clean**, of
metadata `md`, at the incarnation `i`: `wal.Discard`'s window on area D's torn WAL (after `AU₁`'s rename, the WAL at
`dir.tmp`'s incarnation `i + 1`, `{d with named := false}`, `bootstrap.go:76-101` at etcd `94728676f`). A crash drops it
or keeps it unnamed (`walDiskAt_crash_blank_keep`): `walNoneT`, not `walRepC .none` (`walUnnTornAt_crash`). -/
def walUnnTornAt (a : WalA GF) (i : Nat) (md : WalMeta) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ ⌜walNoSaveD d ∧ d.metadata = md ∧ d.named = false⌝ ∗
    walPreLone a)

instance walUnnTornAt_timeless (a : WalA GF) (i : Nat) (md : WalMeta) : Timeless (walUnnTornAt a i md) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walUnnTornAt; infer_instance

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
(H7-tornstore, 2026-12-09) Neither arm holds an unnamed WAL that is not clean: `Discard`'s window on a torn WAL is the
fresh store's window phase (`walUnnTornAt`), whose crash is `walNoneT`, not this (open: ledger "#92 H7-tornstore"). -/
def walRepC (a : WalA GF) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i))
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ((∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
          ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
        (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗
          ⌜md = walMetaEnc id cid⌝ ∗ walPreLone a)))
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
        iright; iexact Hcl'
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

/-- (Area D, #92 D22 part 3 (2)) **A torn blank WAL's files cross a crash with a snapshot-free pre-crash history**:
`walFilesK_nil_crash` and the new generation's `walPreH` of the WAL directory (`WalFs.walPreH_crash`, before the
files' crash consumes the crash view), at a history with no snapshot record: the old durable history, which is
empty here (`walSrvHist d.H = []`), the empty history, or the old generation's element, which the premise says has none.
For area D's representation to carry `walPreLone` across crashes (`walRepC_torn_crash`). -/
theorem walFilesK_nil_crash_pre (a : WalA GF) (W' : WalFs.WalGS GF) (md : WalMeta) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗ ⌜md = walMetaEnc id cid⌝ ∗
        walPreLone a) ⊢
      ∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK { a with W := W' } id cid i σ [] false ∗
        ⌜md = walMetaEnc id cid⌝ ∗ walPreLone { a with W := W' } := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, ⟨%i, %σ, %id, %cid, Hk, %hmd, Hpl⟩⟩
  unfold walPreLone
  icases Hpl with ⟨%H0, #Hp0, %hH0⟩
  iunfold walFilesK at Hk
  icases Hk with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  have hdH : d.H = [] := by
    have h1 := hf.1.1
    simp only [Bool.false_eq_true, ite_false] at h1
    unfold walSrvHist at h1
    simpa using h1
  icases WalFs.walPreH_crash a.W W' a.dir i d $$ Hcs Hd Hn with ⟨Hcs, Hd, %H1, #Hp1, Ho⟩
  ihave Hpre : ⌜snapLone H1⌝ $$ [Ho]
  · icases Ho with (%he | #Hold)
    · ipureintro
      rcases he with rfl | rfl
      · rw [hdH]; exact snapLone_nil
      · exact snapLone_nil
    · icases WalFs.walPreH_agree (W := a.W) a.dir H1 H0 $$ Hold Hp0 with %e
      ipureintro; rw [e]; exact hH0
  icases Hpre with %hH1
  icases walFilesK_nil_crash a W' md $$ [Hcs Hd] with ⟨%i', %σ', %id', %cid', Hk', %hmd'⟩
  · iframe Hcs
    iexists i, σ, id, cid
    isplitl
    · iunfold walFilesK
      iexists d
      iframe Hd Hn Hsy
      ipureintro; exact hf
    ipureintro; exact hmd
  iexists i', σ', id', cid'
  iframe Hk'
  isplitr
  · ipureintro; exact hmd'
  iexists H1
  iframe Hp1
  ipureintro; exact hH1

/-- A durable history whose server view holds no snapshot record holds none. -/
theorem walNoSnapH_of_srv [GooseExts] {H : List (WalOpG WalEnt)}
    (h : ∀ o ∈ walSrvHist H, ∀ m al, o ≠ WalOpG.snap m al) : walNoSnapH H := by
  intro o ho m al he
  subst he
  exact h (WalOpG.snap m al) (by
    unfold walSrvHist
    exact List.mem_map_of_mem (f := walOpMapE walEntUnwrap) (List.mem_map_of_mem (f := WalOpG.toM) ho)) m al rfl

/-- (Area D, #92 D22 part 3 (2)) **The new generation's pre-crash history of a lent WAL**: across the crash view, the
history `walHistH` holds keeps, and the new generation's `walPreH` of its directory is snapshot-free when raft's history
`Hs` is, or is the old generation's element (`WalFs.walPreH_crash`). With raft's crash fact (part 3 (1), pending E: no
snapshot in `Hs` while nothing is synced) and the old element's, this is what `walRepR_born_crash` would give area D at
the kept prefix `[]`. -/
theorem walHistH_preH_crash (h : WalH GF) (W' : WalFs.WalGS GF) (Hs : WalHist) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ⊢
      WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ∗
        ∃ H1, WalFs.walPreH (W := W') h.dir H1 ∗
          (⌜snapLone Hs → snapLone H1⌝ ∨
            (WalFs.walPreH (W := h.W) h.dir H1 ∗ WalFs.walPreStartIn (W := h.W) h.dir H1)) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩⟩
  icases WalFs.walPreH_crashS h.W W' h.dir h.γ.inc d $$ Hcs Hd Hn with ⟨Hcs, Hd, %H1, #Hp1, Ho⟩
  iframe Hcs
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact hf
  iexists H1
  iframe Hp1
  icases Ho with (%he | #Hold)
  · ileft; ipureintro
    intro hs
    rcases he with rfl | rfl
    · exact snapLone_of_srv (by rw [hf.2.2.2.1]; exact hs)
    · exact snapLone_nil
  · iright; iexact Hold

/-- (#92 D22 part 3, item 6, A1) **The fresh store's fact of the generation's pre-crash history**: the element for the
WAL directory is a lone snapshot at most (`walPreLone`), or no WAL was there at the generation's start
(`walPreNew`, so every element is `[]`). Either way an old generation's start entry for the directory is a lone
snapshot at most (`walPreOk_old`), what a crash of a WAL born this generation needs (`walRepR_born_crash`). -/
def walPreOk (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(walPreLone a ∨ WalFs.walPreNew a.dir)

instance walPreOk_persistent (a : WalA GF) : Persistent (walPreOk a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreOk; infer_instance

instance walPreOk_timeless (a : WalA GF) : Timeless (walPreOk a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreOk; infer_instance

theorem walPreOk_old (a : WalA GF) (H1 : List (WalOpG WalEnt)) :
    walPreOk a ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walPreStartIn a.dir H1 -∗ WalFs.walPreH a.dir H1 -∗ ⌜snapLone H1⌝)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreOk walPreLone
  iintro (⟨%H0, #Hp0, %hH0⟩ | #Hnew) #Hst #Hp1
  · icases WalFs.walPreH_agree a.dir H1 H0 $$ Hp1 Hp0 with %e
    ipureintro; rw [e]; exact hH0
  · iexfalso; iapply WalFs.walPreNew_startIn a.dir H1 $$ Hnew Hst

/-- (Area D) `walFilesK_nil_crash` as `walRepC`'s `[]` arm at the new generation. -/
theorem walRepC_torn_crash (a : WalA GF) (W' : WalFs.WalGS GF) (md : WalMeta) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗ ⌜md = walMetaEnc id cid⌝ ∗
        walPreLone a) ⊢
      walRepC { a with W := W' } (.made md [] 0) := by
  iintro H
  ihave H := walFilesK_nil_crash_pre a W' md $$ H
  simp only [walRepC]
  isplitr
  · ipureintro; trivial
  iright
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

/-! ### (H7-tornstore) The crash of the unnamed torn WAL -/

/-- (H7-tornstore, 2026-12-09; ledger "#92 H7-tornstore") **What a crash of an unnamed WAL with nothing saved leaves**:
`walRepC .none`'s body with a third disjunct, the WAL present, unnamed and not known clean. **Not** `walRepC .none`
(which stays the store's: making it this would make this state a restart's `none`, and the next boot's `Discard` of it a
dirty one at `w = .none`); (#92 tornwin, 2026-12-10, ledger "#92 tornwin") it is the fresh disk's WAL row at `.none`,
`walRepCF … .none`, whose boot over the third disjunct (`walNoneU`) is `I_comp_boot_fresh`'s (stage 2). -/
def walNoneT (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
    (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i ∨ (⌜∀ d, o = some d → d.named = false⌝ ∗ walPreLone a)))

/-- (Ledger "#92 H7-tornstore", crash lemma (a)) **An unnamed WAL with nothing saved crosses a crash to `walNoneT`**:
the crash drops it (it is unnamed) or keeps it at the new generation's incarnation `0`, still unnamed (a crash keeps
`named`) with nothing saved (the empty history's images are empty); clean or not, nothing asked
(`walDiskAt_crash_any_keep0`). -/
theorem walUnn_crash_none (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (d : WalDur) (hd : walNoSaveD d)
    (hn : d.named = false) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walCrashWal a.W W' ∗ WalFs.walDirIsI (W := a.W) a.dir i (some d))) ∗ walPreLone a ⊢
      walNoneT { a with W := W' } := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨⟨Hcs, Hd⟩, Hpl⟩
  unfold walPreLone
  icases Hpl with ⟨%H0, #Hp0, %hH0⟩
  ihave Hd : WalFs.walDiskAtI (W := a.W) a.dir i d $$ [Hd]
  · iunfold WalFs.walDiskAtI; iexact Hd
  icases WalFs.walDiskAt_crash_any_keep0_pre a.W W' a.dir i d $$ Hcs Hd with
    ⟨-, (⟨Ha, -, -⟩ | ⟨%I, %k, %hIk, Hd', %H1, #Hp1, Ho⟩)⟩
  · unfold walNoneT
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
    unfold walNoneT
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
    ihave %hH1 : ⌜snapLone H1⌝ $$ [Ho]
    · icases Ho with (%he | ⟨#Hold, -⟩)
      · ipureintro
        rcases he with rfl | rfl
        · rw [hd.1]; exact snapLone_nil
        · exact snapLone_nil
      · icases WalFs.walPreH_agree (W := a.W) a.dir H1 H0 $$ Hold Hp0 with %e
        ipureintro; rw [e]; exact hH0
    iright; iright
    isplitr
    · ipureintro
      intro d' hd'; cases hd'; exact hn
    iunfold walPreLone
    iexists H1
    iframe Hp1
    ipureintro; exact hH1

/-- (Ledger "#92 H7-tornstore") **The unnamed torn WAL crosses a crash to `walNoneT`** (`Discard`'s window on area D:
the WAL dropped, or kept unnamed). -/
theorem walUnnTornAt_crash (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (md : WalMeta) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walUnnTornAt a i md ⊢
      walNoneT { a with W := W' } := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hu⟩
  iunfold walUnnTornAt at Hu
  icases Hu with ⟨%d, Hd, %h, #Hpl⟩
  iapply walUnn_crash_none a W' i d h.1 h.2.2
  iframe Hpl
  isplitl [Hcs]
  · iexact Hcs
  · iunfold WalFs.walDiskAtI at Hd; iexact Hd


/-- (#92 tornwin, 2026-12-10) **`walNoneT`'s third disjunct alone**: the WAL absent or present unnamed, nothing saved
(not known clean). What `Discard`'s window on a torn WAL is (`walUnnTornAt_U`), and what `walNoneT` adds to
`walRepC .none` (`walNoneT_split`). -/
def walNoneU (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗
    ⌜∀ d, o = some d → walNoSaveD d ∧ d.named = false⌝ ∗ walPreLoneC a i)

instance walNoneU_timeless (a : WalA GF) : Timeless (walNoneU a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walNoneU; infer_instance

/-- `walRepC .none` is `walNoneT`'s first two disjuncts. -/
theorem walRepC_noneT (a : WalA GF) : walRepC a .none ⊢ walNoneT a := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRepC]
  unfold walNoneT
  iintro ⟨%i, %o, Hd, %ho, (%hn | #Hcl)⟩
  · iexists i, o; iframe Hd; isplitr; · ipureintro; exact ho
    ileft; ipureintro; exact hn
  · iexists i, o; iframe Hd; isplitr; · ipureintro; exact ho
    iright; ileft; iexact Hcl

/-- **`walNoneT` is `walRepC .none` or `walNoneU`.** -/
theorem walNoneT_split (a : WalA GF) : walNoneT a ⊢ walRepC a .none ∨ walNoneU a := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walNoneT
  iintro ⟨%i, %o, Hd, %ho, (%hn | #Hcl | ⟨%hu, #Hpl⟩)⟩
  · ileft; simp only [walRepC]; iexists i, o; iframe Hd; isplitr; · ipureintro; exact ho
    ileft; ipureintro; exact hn
  · ileft; simp only [walRepC]; iexists i, o; iframe Hd; isplitr; · ipureintro; exact ho
    iright; iexact Hcl
  · iright; unfold walNoneU walPreLoneC; iexists i, o; iframe Hd
    isplitr
    · ipureintro; intro d hd; exact ⟨ho d hd, hu d hd⟩
    ileft; iexact Hpl

/-- `Discard`'s window on a torn WAL is a `walNoneU`. -/
theorem walUnnTornAt_U (a : WalA GF) (i : Nat) (md : WalMeta) : walUnnTornAt a i md ⊢ walNoneU a := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walUnnTornAt walNoneU
  iintro ⟨%d, Hd, %h, #Hpl⟩
  iexists i, some d
  isplitl [Hd]
  · iunfold WalFs.walDiskAtI at Hd; iexact Hd
  isplitr
  · ipureintro; intro d' hd'; cases hd'; exact ⟨h.1, h.2.2⟩
  unfold walPreLoneC; ileft; iexact Hpl

/-- (#92 tornwin) **`walNoneU` crosses a crash to `walNoneT`**: absent stays absent (`walAbsent_crash_keep`); an unnamed
WAL with nothing saved is dropped or kept unnamed (`walUnn_crash_none`). -/
theorem walNoneU_crash (a : WalA GF) (W' : WalFs.WalGS GF) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walNoneU a ⊢
      walNoneT { a with W := W' } := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hu⟩
  unfold walNoneU
  icases Hu with ⟨%i, %o, Hd, %ho, #Hpl⟩
  cases o with
  | none =>
    have e1 : WalFs.walDirIsI (W := a.W) a.dir i none = WalFs.walAbsentI (W := a.W) a.dir i := rfl
    irevert Hd; rw [e1]; iintro Hd
    icases WalFs.walAbsent_crash_keep a.W W' a.dir i $$ Hcs Hd with ⟨-, Ha⟩
    unfold walNoneT
    dsimp only
    iexists 0, none
    isplitl [Ha]
    · iunfold WalFs.walAbsentI at Ha; iexact Ha
    isplitr
    · ipureintro; intro d hd; cases hd
    ileft; ipureintro; rfl
  | some d =>
    obtain ⟨hd, hn⟩ := ho d rfl
    unfold walPreLoneC
    icases Hpl with (#Hpl | #Hcl)
    · iapply walUnn_crash_none a W' i d hd hn
      iframe Hcs Hd Hpl
    ihave Hd : WalFs.walDiskAtI (W := a.W) a.dir i d $$ [Hd]
    · iunfold WalFs.walDiskAtI; iexact Hd
    icases WalFs.walDiskAt_crash_clean_keep0 a.W W' a.dir i d hd.1 $$ Hcs Hd Hcl with
      ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, %hIk, Hd', #Hcl'⟩)⟩
    · unfold walNoneT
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
      unfold walNoneT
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

end crash

end Robust
end EtcdGrove
end Perennial
