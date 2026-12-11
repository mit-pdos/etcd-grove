/- Lean-first (no Rocq counterpart).

**The components at rest across a crash** (H7-restcrash, `I_comp_restCrash`, 2026-12-09): the disk `compDisk` of a
generation that never booted (the member's slot crashed holding it) gives the disk at the next generation, with the one
credit the rest crash has spent on the slot's later and nothing else: the WAL's closed files cross by the area's crash
(`walInv_crash`, through `compCrash_treeClosed`), the data directory by `dataIdle_crash_born` (the snapshot directory
raw at rest, `snapCrash.snapDirRaw_crash`, credit-free: option 1 of the restcrash credit finding), the image's
non-area rows by `compRestD_crash` (a fresh registry) and the WAL's crash image unchanged.

* `walRepC_born_rest`: a born WAL at rest is at rest (`m = |H|`), so its crash changes nothing (`walAbsCrash_of_rest`).
* `dataIdle_born_spine`: the born idle's durable spine `member/snap`, what the tree's crash reads.
* `compRestCrash_rowsI`: the image's area and data rows across the crash.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepC walRepCD walAbsCrash WalAbs WalMeta DataAbs dataIdle dataCarry)

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **A born WAL at rest is at rest**: `walRepC`'s saved arm has its mark at the history's length. -/
theorem walRepC_born_rest (L : GooseLocalGS GF) (a : WalA GF) (md : WalMeta) (c0 : StorContents)
    (H : List StorContents) (m : Nat) :
    walRepC (hG := ⟨G, atCtx L⟩) a (.made md (c0 :: H) m) ⊢
      walRepC (hG := ⟨G, atCtx L⟩) a (.made md (c0 :: H) m) ∗ ⌜m = (c0 :: H).length⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRepC]
  iintro ⟨%i, %σ, %id, %cid, %Hs, HK, Hh, %hp⟩
  isplitl [HK Hh]
  · iexists i, σ, id, cid, Hs
    iframe HK Hh
    ipureintro; exact hp
  ipureintro
  obtain ⟨-, hm, hH⟩ := hp
  rw [hH, Perennial.EtcdGrove.Robust.walReadsOf_length]; exact hm

/-- **The born idle's durable spine** (kept): the data directory's root `jd` and `member/snap`'s directory `J`. -/
theorem dataIdle_born_spine (L : GooseLocalGS GF) (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl GF) (d : DataAbs) :
    dataIdle L c cl true d ⊢ dataIdle L c cl true d ∗
      ∃ jd J : Fs.Ino, ⌜(c.dd, jd) ∈ c.R⌝ ∗ osSpineDur (hG := ⟨G, atCtx L⟩) jd [go!"member", go!"snap"] J := by
  unfold dataIdle Perennial.EtcdGrove.Robust.dataIdleBorn
  simp only [↓reduceIte]
  iintro ⟨%hp, %jd, %J, %i0, %D, %hj, #Hsp, Hdn, Hcall, Hbk, Hraw⟩
  isplitl [Hdn Hcall Hbk Hraw]
  · isplitr; · ipureintro; exact hp
    iexists jd, J, i0, D
    isplitr; · ipureintro; exact hj
    iframe Hsp Hdn Hcall Hbk Hraw
  iexists jd, J
  isplitr; · ipureintro; exact hj.1
  iexact Hsp

/-- **The area's shared invariant at the section's instances** (`a.ext = Sf`; the other two are subsingletons). -/
theorem walAreaInv_shared (L : GooseLocalGS GF) (a : WalA GF) (hext : a.ext = Sf) :
    Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a ⊢ Fs.osSharedInv (L := atCtx L) a.R := by
  obtain ⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ := a
  simp only at hext ⊢
  subst hext
  obtain rfl : semOk = Of := Subsingleton.elim _ _
  obtain rfl : has = Hf := Subsingleton.elim _ _
  unfold Perennial.EtcdGrove.Robust.walAreaInv
  iintro ⟨-, #H, -⟩
  iexact H

/-- (#92 n4b) **A born WAL at rest with its row is the restart's closed arm at its history** (`walRepC_born_rest`,
`walRepC_closed` and `walClosedC_split` at once, keeping the row `Pd Hs` at the closed arm's `Hs`; the files' code-held
part dropped). -/
theorem walRepCD_closedK (L : GooseLocalGS GF) (a : WalA GF) (Pd : WalHist → IProp GF) (md : WalMeta)
    (c0 : StorContents) (H : List StorContents) (m : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    walRepCD a Pd (.made md (c0 :: H) m) ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) ⊢
      ∃ (iw : Nat) (Hs : WalHist) (ic : w64 × w64),
        Perennial.EtcdGrove.Robust.walClosedK a iw Hs false ic (.made md (c0 :: H) m) ∗ Pd Hs ∗
        ⌜m = (c0 :: H).length⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walRepCD, Perennial.EtcdGrove.Robust.walClosedK]
  iintro ⟨⟨%i, %σ, %id, %cid, %Hs, HK, -, HP, %hp⟩, Ht⟩
  iunfold walFilesK at HK
  icases HK with ⟨%d, Hd, Hn, Hsy, %hf⟩
  iexists i, Hs, (id, cid)
  iframe HP
  isplitl [Hd Hn Hsy Ht]
  · iexists d, σ
    iframe Hd Hn Hsy Ht
    ipureintro
    obtain ⟨hmd, hm, hH⟩ := hp
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
    exact ⟨hf.1, hf.2.1, hf.2.2, hmd, hm, hH⟩
  ipureintro
  obtain ⟨-, hm, hH⟩ := hp
  rw [hH, Perennial.EtcdGrove.Robust.walReadsOf_length]; exact hm

/-- **The image's area and data rows across a crash at rest** (see the file header): from the area's invariants, the
crash, the born WAL at rest and the area's crash token, the next generation's `osInv`, the crash rest, and the data
directory at rest with its carry: at a new generation `W'` of the WAL's names, the same born WAL at rest, the token and
the area's invariants, and the data directory at rest at the same state, with its carry. No credit. -/
theorem compRestCrash_rowsI (L L' : GooseLocalGS GF) (a : WalA GF) (hext : a.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (cl : Perennial.EtcdGrove.Robust.DataCl GF) (d : DataAbs)
    (hcR : c.R = a.R) (hne : c.dd ≠ a.r) (hr : (a.r, a.jr) ∈ a.R) (hia : WalFs.InArea a.r a.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, Fs.PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (md : WalMeta) (c0 : StorContents) (H : List StorContents) (m : Nat) (Pd : WalHist → IProp GF) :
    ⊢ Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗
      walRepCD (hG := ⟨G, atCtx L⟩) a Pd (.made md (c0 :: H) m) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      dataIdle L c cl true d -∗ dataCarry L c cl true d ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (D2 : List Fs.Ino), ⌜W'.roots = a.R⌝ ∗
        walRepCD (hG := ⟨G, atCtx L'⟩) { a with W := W' } Pd (.made md (c0 :: H) m) ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := W')) ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L'⟩) { a with W := W' } ∗
        dataIdle L' c cl true d ∗ dataCarry L' c cl true d ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D2 true V' := by
  iintro #Hai #Hcr Hw Ht #Hos Hrest Hidle Hcar
  icases walRepCD_closedK L a Pd md c0 H m $$ [Hw Ht] with ⟨%iw, %Hs, %ic, Hk, HP, %hm⟩
  · isplitl [Hw]
    · iexact Hw
    · iexact Ht
  icases dataIdle_born_spine L c cl d $$ Hidle with ⟨Hidle, %jd, %J, %hd, #Hsp⟩
  have hsh := walAreaInv_shared L a hext
  rw [← hcR] at hsh
  ihave #HshL := hsh $$ Hai
  rw [hcR] at hd
  imod compCrash_treeClosed L L' a hext Q hQ V' c jd J hcR hd hne hr hia hsd hfs hrb henc iw Hs false ic
      (.made md (c0 :: H) m) $$ Hai Hcr Hk Hos Hrest Hsp
    with ⟨%W', %w', %D', %Js, %hW, Hrep, Hct, Hai', -, #Hsh', HJs, Hkept, Hsn, %hp, Hrest⟩
  obtain ⟨hV2, hwf, hcov, hlk, hD⟩ := hp
  have hw' : w' = .made md (c0 :: H) m := Perennial.EtcdGrove.Robust.walAbsCrash_of_rest hm hW.2
  subst hw'
  -- (#92 n4b) the kept history is the closed one (`dr = false`): the row goes back at it
  ihave Hrep := Perennial.EtcdGrove.Robust.walRepCD_mono (hG := ⟨G, atCtx L'⟩) { a with W := W' } _
    (fun Hc => iprop(⌜Hc = Hs⌝))
    (fun Hc => pure_mono (Perennial.EtcdGrove.Robust.walClosedKept_false (Hs := Hs) (Hc := Hc))) _ $$ Hrep
  ihave Hrep := Perennial.EtcdGrove.Robust.walRepCD_tag (hG := ⟨G, atCtx L'⟩) { a with W := W' } Pd Hs _ $$ [Hrep HP]
  · iframe Hrep HP
  imod Perennial.EtcdGrove.Robust.dataIdle_crash_born Q L L' (D' ++ []) true V' Js c cl d hfs hV2 hwf hcov hlk
      hsd hfit hD $$ Hrest HshL Hsh' HJs Hkept Hsn Hidle Hcar
    with ⟨%D2, Hidle, Hcar, Hrest⟩
  imodintro
  iexists W', D2 ++ (D' ++ [])
  isplitr; · ipureintro; exact hW.1
  iframe Hrep Hct Hai' Hidle Hcar Hrest

/-- **An unsaved or absent WAL at rest crosses a crash to the WAL directory's leftovers** (`memberWal_crashLeftR`'s `hRw`,
H7-restcrash 2026-12-09, for `I_comp_restCrash`'s `.fresh`): the area root's durability, the WAL directory at its
incarnation `i` in state `o` (nothing saved, `walNoSaveD`), clean when present, and the blank flag's evidence: at
`blank = false` nothing, at `blank = true` the name durable (`walNamed`, `walRepCF`'s left disjunct; `o` present);
(#92 D22 part 3, item 6, A1) and the start fact `walPreOk`, which crosses to the new generation (`walPreOk_crash`). As
`memberFirst_walCrash`'s unlent arms, but without the view's `d.named` (which a crashed generation cannot raise,
`walDirIsI_raiseNamed` needing `notCrashed`): the crash keeps on `walNamed` alone (`walDiskAt_crash_clean_named_keep`). -/
theorem walRestRow_crash (Lx : GooseLocalGS GF) (h : WalH GF) (blank : Bool) (i : Nat) (o : Option WalDur)
    (ho : ∀ d, o = some d → walNoSaveD d) (hbo : blank = true → o.isSome = true) (W' : WalFs.WalGS GF) (E : CoPset) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗
      iprop(WalFs.dirDurable (W := h.W) h.r ∗ WalFs.walDirIsI (W := h.W) h.dir i o ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗
        (⌜blank = false⌝ ∨ (⌜blank = true⌝ ∗ WalFs.walNamed (W := h.W) h.dir i)) ∗
        Perennial.EtcdGrove.Robust.walPreOk h.toWalA) ={E}=∗
      WalFs.dirDurable (W := W') h.r ∗ walRowLeft h W' blank ∗ iprop(True) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcs ⟨#Hd0, Hd, Hcl, Hb, #Hpo⟩
  icases WalFs.dirDurable_crash_keep h.W W' h.r $$ Hcs Hd0 with ⟨Hcs, #Hdur⟩
  icases Perennial.EtcdGrove.Robust.walPreOk_crash (hG := ⟨G, Lx⟩) h.toWalA W' i o
      (fun d hd => by rw [(ho d hd).1]; exact snapLone_nil) $$ [Hcs Hd] with ⟨⟨Hcs, Hd⟩, #Hpo'⟩
  · iframe Hpo Hcs Hd
  imodintro
  iframe Hdur
  isplitl
  rotate_left
  · ipureintro; trivial
  iunfold walRowLeft
  iframe Hpo'
  cases o with
  | none =>
    have e1 : WalFs.walDirIsI (W := h.W) h.dir i none = WalFs.walAbsentI (W := h.W) h.dir i := rfl
    irevert Hd; rw [e1]; iintro Hd
    icases Hb with (%hb | ⟨%hb, -⟩)
    · icases WalFs.walAbsent_crash_keep h.W W' h.dir i $$ Hcs Hd with ⟨-, Ha⟩
      ileft; iframe Ha; ipureintro; exact hb
    · exact absurd (hbo hb) (by simp)
  | some d =>
    have hd := ho d rfl
    have e1 : WalFs.walDirIsI (W := h.W) h.dir i (some d) = WalFs.walDiskAtI (W := h.W) h.dir i d := rfl
    irevert Hd; rw [e1]; iintro Hd
    icases Hcl with (%hn | #Hcl)
    · cases hn
    have himg : ∀ I (k : Nat), walImg d.H 0 I → k ≤ min d.pur I.length →
        walNoSaveD { d with H := I, cut := k, unl := min d.unl I.length, pur := min d.pur I.length } := by
      intro I k hI hk
      have hI0 : I = [] := by
        have hl := walImg_length_le hI
        rw [hd.1] at hl
        exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
      subst hI0
      refine ⟨rfl, ?_, hd.2.2.1, hd.2.2.2.1, by simp⟩
      simpa using hk
    icases Hb with (%hb | ⟨%hb, #Hn⟩)
    · icases WalFs.walDiskAt_crash_clean_keep0 h.W W' h.dir i d hd.1 $$ Hcs Hd Hcl with
        ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, ⟨%hI, %hk⟩, Hd', #Hcl'⟩)⟩
      · ileft; iframe Ha; ipureintro; exact hb
      · iright
        iexists _
        iframe Hd' Hcl'
        isplitr
        · ipureintro; exact himg I k hI hk
        iright; ipureintro; exact hb
    · icases WalFs.walNamed_crash_keep h.W W' h.dir i d $$ Hcs Hd Hn with ⟨Hcs, Hd, #Hn'⟩
      icases WalFs.walDiskAt_crash_clean_named_keep h.W W' h.dir i d hd.1 $$ Hcs Hd Hn Hcl with
        ⟨-, %I, %k, %hIk, Hd', #Hcl'⟩
      iright
      iexists _
      iframe Hd' Hcl'
      isplitr
      · ipureintro; exact himg I k hIk.1 hIk.2
      ileft
      isplitr
      · ipureintro; exact hb
      iexact Hn'

/-- A blank WAL's files' facts are `walNoSaveD`'s, at the files' metadata. -/
theorem walNoSaveD_of_facts {d : WalDur} {id cid : w64} {σ : StorContents}
    (hf : walFilesFactsC id cid σ [] d) (hc : d.cut = 0) (hp : d.pur = 0) :
    walNoSaveD d ∧ d.metadata = walMetaEnc id cid :=
  ⟨⟨by simpa [walSrvHist] using hf.1, hc, ⟨id, cid, hf.2.2.2.2.2.1⟩, hf.2.2.2.2.2.2.1, hp⟩, hf.2.2.2.2.2.1⟩

/-- **A crash-left blank named WAL area is the WAL at rest at an unsaved WAL** (case (B), for `compDiskF` at a disk a
crash made, H7-restcrash 2026-12-09): `walRepCF`'s closed arm at the WAL's metadata, named (its left disjunct), the
area's invariants, its exclusive rows (`walAreaBlankAK`, `compLeftRows`'s) and its crash token. -/
theorem compWalBlank_of_blankA (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF)
    (b : Perennial.EtcdGrove.Robust.DbFresh) (L : GooseLocalGS GF) (a : WalA GF) (dir : GoString) :
    walAreaBlankA (hG := ⟨G, L⟩) a dir ∗ walKBU C KBn KBs b ⊢
      ∃ md : WalMeta, walRepCF (hG := ⟨G, L⟩) C KBn KBs b a (.made md [] 0) ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, L⟩) a ∗ walAreaBlankAK (hG := ⟨G, L⟩) a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨Ha, HKb⟩
  iunfold walAreaBlankA at Ha
  icases Ha with ⟨%hp, ⟨#Hok, #Hdd, Hpath, Hres, Hcp, Ht⟩, ⟨%id, %cid, Hf⟩, #Hpo⟩
  icases walFilesRC_splitK a id cid walFresh [] $$ Hf with ⟨HK, %i, %d, Hd, #Hn, #Hcl, %hf⟩
  obtain ⟨hnd, -⟩ := walNoSaveD_of_facts hf.1 hf.2.1 hf.2.2
  iexists d.metadata
  isplitl [Hd HKb]
  · simp only [walRepCF]
    isplitr; · ipureintro; simp
    isplitr; · iexact Hpo
    ileft; iexists i, d
    isplitl [Hd]; · iexact Hd
    isplitr; · iexact Hcl
    isplitr; · ipureintro; exact ⟨hnd, rfl⟩
    ileft; iframe Hn HKb
  isplitr [Ht HK Hpath Hres Hcp]
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh, -⟩
    iframe Hwi Hsh Hdd
  isplitr [Ht]
  · iunfold walAreaBlankAK
    isplitr; · ipureintro; exact hp
    isplitl [Hpath Hres Hcp]; · iframe Hok Hdd Hpath Hres Hcp
    iexists id, cid; iexact HK
  iexact Ht

/-- **A crash-left blank unnamed WAL area is the WAL at rest at `.none`** (case (C)): `walRepC`'s `.none` arm at the
present WAL (nothing saved, clean), the area's invariants, its exclusive rows (`walAreaUnnamedAK`) and its crash token. -/
theorem compWalNone_of_unnamedA (L : GooseLocalGS GF) (a : WalA GF) (dir : GoString) :
    walAreaUnnamedA (hG := ⟨G, L⟩) a dir ⊢
      walRepC (hG := ⟨G, L⟩) a .none ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, L⟩) a ∗ walAreaUnnamedAK (hG := ⟨G, L⟩) a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) ∗
        Perennial.EtcdGrove.Robust.walPreOk a := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  iunfold walAreaUnnamedA at Ha
  icases Ha with ⟨%hp, ⟨#Hok, #Hdd, Hpath, Hres, Hcp, Ht⟩, ⟨%id, %cid, %i, %d, Hd, Hu, Hc, %hf, #Hcl⟩, #Hpo⟩
  obtain ⟨hnd, -⟩ := walNoSaveD_of_facts hf.1 hf.2.1 hf.2.2
  iframe Hpo
  isplitl [Hd]
  · simp only [walRepC]
    iexists i, some d
    iunfold WalFs.walDiskAtI at Hd
    isplitl [Hd]; · iexact Hd
    isplitr
    · ipureintro; intro d' hd'; cases hd'; exact hnd
    iright; iexact Hcl
  isplitr [Ht Hu Hc Hpath Hres Hcp]
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh, -⟩
    iframe Hwi Hsh Hdd
  isplitr [Ht]
  · iunfold walAreaUnnamedAK
    isplitr; · ipureintro; exact hp
    isplitl [Hpath Hres Hcp]; · iframe Hok Hdd Hpath Hres Hcp
    iexists id, cid, i, d
    iframe Hu Hc Hcl
    ipureintro; exact hf
  iexact Ht

/-- (Area D at rest, H7-restcrash 2026-12-09) **`memberWal_crashLeftR`'s torn case**: a fresh disk's WAL whose first
`Save` wrote its frames without syncing them (`walRepCF`'s `[]` files arm, `walFilesK … [] false`: not clean, so no
`walRowLeft`) crosses the crash to the same arm at the new generation's names (`walRepCF_torn_crash`) with the area's
rows in `walAreaTornAK` (`walAreaTornAK_crash`: the root's call permission split, half to the WAL directory's
`walFilesH`), the area's invariants and crash token, and the rest of `memberWal_crashBoot`'s post as
`memberWal_crashLeftR` gives it. -/
theorem memberWal_crashTorn (L L' : GooseLocalGS GF) (h : WalH GF) (dir : GoString) (C : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp GF) (b' : Perennial.EtcdGrove.Robust.DbFresh)
    (md : WalMeta)
    (hp : h.dir = dir ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now h.jr i) (hr : (h.r, h.jr) ∈ h.R)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, atCtx L⟩) h -∗ WalFs.dirDurable (W := h.W) h.r -∗
      (∃ (i : Nat) (σ : StorContents) (id cid : w64),
        walFilesK h.toWalA id cid i σ [] false ∗ ⌜md = walMetaEnc id cid⌝ ∗ Perennial.EtcdGrove.Robust.walPreLone h.toWalA) -∗
      walKBU C KBn KBs b' -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D false V' ={E}=∗
      ∃ (W' : WalFs.WalGS GF) (D' : List Fs.Ino),
        walRepCF (hG := ⟨G, atCtx L'⟩) C KBn KBs b' { h.toWalA with W := W' } (.made md [] 0) ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L'⟩) { h.toWalA with W := W' } ∗
        Perennial.EtcdGrove.Robust.walAreaTornAK (hG := ⟨G, atCtx L'⟩) { h.toWalA with W := W' } dir ∗
        WalFs.walCrashTok (W := W') ∗
        Fs.osNames (L := atCtx L') h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))
          (DFrac.own 1) (Fs.namesOf V' h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))) ∗
        ([∗list] j ∈ WalFs.bootRest V'.now h.jr,
          Fs.osNames (L := atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
        Fs.osSharedInv (L := atCtx L') h.R ∗ Fs.osAboveInv (L := atCtx L') ∗
        ([∗map] r' ↦ _u ∈ GMap.delete h.r (GMap.delete [] (Fs.permMap h.R)),
          Fs.osCallPerm (L := atCtx L') r' 1) ∗
        ⌜W'.roots = h.R ∧ Fs.TreeWf h.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D', WalFs.InAreaDir V'.now h.jr i⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) (D' ++ D) true V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk #Hd0 Hf HKb Hcr #Hos Hrest
  imod memberCrash.memberWal_crashBoot (G := G) L L' h Q hQ V' D hD hr hrb henc E hE hE' $$ Hk Hcr Hos Hrest
    with ⟨%W', %D', Hcw, Hu, Hct, #Hok, Hres, Hjr, Hall, #Hsh, #Hab, Hperms, %hfs, Hrest⟩
  imod Fs.osSharedInv_rootsOk (L := atCtx L') h.R (E := E) hE' $$ Hsh with %hRok
  imod Fs.osPathS_root (L := atCtx L') h.R h.r h.jr (DFrac.own 1) hr hE' $$ Hsh with Hp
  icases Fs.osCallPerms_root (L := atCtx L') h.R h.r h.jr hRok hr $$ Hperms with ⟨Hcp, Hperms⟩
  have hkey := memberCrash.walDir_callKey h.R h.r h.dir h.jr hRok hr hp.2.1
  have hsplit : Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 ⊢
      Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) (1 : Qp).half ∗
        Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.dir) (1 : Qp).half := by
    rw [hkey]
    have h2 := (Fs.osCallPerm_split (L := atCtx L') (Fs.callKey h.R h.r) (1 : Qp).half (1 : Qp).half).1
    rwa [Qp.half_add_half] at h2
  icases hsplit $$ Hcp with ⟨Hcr1, Hcd⟩
  icases WalFs.dirDurable_crash_keep h.W W' h.r $$ Hcw Hd0 with ⟨Hcw, #Hdur⟩
  ihave Hrep := walRepCF_torn_crash (hG := ⟨G, atCtx L'⟩) C KBn KBs b' h.toWalA W' md $$ [Hcw Hf HKb]
  · iframe Hcw Hf HKb
  ihave Hfh : walFilesH (hG := ⟨G, atCtx L'⟩) { h.toWalA with W := W' } $$ [Hu Hcd]
  · iunfold walFilesH
    isplitl [Hu]; · iexact Hu
    iexact Hcd
  ihave Hak := Perennial.EtcdGrove.Robust.walAreaTornAK_crash (hG := ⟨G, atCtx L'⟩) h.toWalA W' dir hp
    $$ [Hres Hp Hcr1 Hfh]
  · isplitr [Hfh]
    · iframe Hok Hdur Hp Hres Hcr1
    iexact Hfh
  imodintro
  iexists W', D'
  iframe Hrep Hak Hct Hjr Hall Hsh Hab Hperms Hrest
  isplitr
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh2, -⟩
    iframe Hwi Hsh2 Hdur
  ipureintro; exact hfs


/-- (#92 tornwin, 2026-12-10; ledger "#92 tornwin") **`memberWal_crashLeftR`'s unnamed case**: a fresh disk's WAL at
`.none` that is absent or present unnamed with nothing saved, not known clean (`walNoneU`, `walRepCF … .none`'s third
disjunct: what a crash in `wal.Discard`'s window leaves) crosses the crash to `walRepCF … .none` at the new generation's
names (`walNoneU_crash`), with the area's rows in `walAreaTornAK` (the area's rows and `walFilesH`, whatever the WAL), as
`memberWal_crashTorn`. -/
theorem memberWal_crashUnnT (L L' : GooseLocalGS GF) (h : WalH GF) (dir : GoString) (C : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp GF) (b' : Perennial.EtcdGrove.Robust.DbFresh)
    (hp : h.dir = dir ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now h.jr i) (hr : (h.r, h.jr) ∈ h.R)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (E : CoPset) (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, atCtx L⟩) h -∗ WalFs.dirDurable (W := h.W) h.r -∗
      Perennial.EtcdGrove.Robust.walNoneU h.toWalA -∗ KBn -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D false V' ={E}=∗
      ∃ (W' : WalFs.WalGS GF) (D' : List Fs.Ino),
        walRepCF (hG := ⟨G, atCtx L'⟩) C KBn KBs b' { h.toWalA with W := W' } .none ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L'⟩) { h.toWalA with W := W' } ∗
        Perennial.EtcdGrove.Robust.walAreaTornAK (hG := ⟨G, atCtx L'⟩) { h.toWalA with W := W' } dir ∗
        WalFs.walCrashTok (W := W') ∗
        Fs.osNames (L := atCtx L') h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))
          (DFrac.own 1) (Fs.namesOf V' h.jr ((Fs.NameSet.except []).inter (WalFs.bootOthers V'.now h.jr))) ∗
        ([∗list] j ∈ WalFs.bootRest V'.now h.jr,
          Fs.osNames (L := atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
        Fs.osSharedInv (L := atCtx L') h.R ∗ Fs.osAboveInv (L := atCtx L') ∗
        ([∗map] r' ↦ _u ∈ GMap.delete h.r (GMap.delete [] (Fs.permMap h.R)),
          Fs.osCallPerm (L := atCtx L') r' 1) ∗
        ⌜W'.roots = h.R ∧ Fs.TreeWf h.R V'.now ∧ V'.2 = [] ∧ ∀ i ∈ D', WalFs.InAreaDir V'.now h.jr i⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) (D' ++ D) true V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk #Hd0 Hf HKb Hcr #Hos Hrest
  imod memberCrash.memberWal_crashBoot (G := G) L L' h Q hQ V' D hD hr hrb henc E hE hE' $$ Hk Hcr Hos Hrest
    with ⟨%W', %D', Hcw, Hu, Hct, #Hok, Hres, Hjr, Hall, #Hsh, #Hab, Hperms, %hfs, Hrest⟩
  imod Fs.osSharedInv_rootsOk (L := atCtx L') h.R (E := E) hE' $$ Hsh with %hRok
  imod Fs.osPathS_root (L := atCtx L') h.R h.r h.jr (DFrac.own 1) hr hE' $$ Hsh with Hp
  icases Fs.osCallPerms_root (L := atCtx L') h.R h.r h.jr hRok hr $$ Hperms with ⟨Hcp, Hperms⟩
  have hkey := memberCrash.walDir_callKey h.R h.r h.dir h.jr hRok hr hp.2.1
  have hsplit : Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 ⊢
      Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) (1 : Qp).half ∗
        Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.dir) (1 : Qp).half := by
    rw [hkey]
    have h2 := (Fs.osCallPerm_split (L := atCtx L') (Fs.callKey h.R h.r) (1 : Qp).half (1 : Qp).half).1
    rwa [Qp.half_add_half] at h2
  icases hsplit $$ Hcp with ⟨Hcr1, Hcd⟩
  icases WalFs.dirDurable_crash_keep h.W W' h.r $$ Hcw Hd0 with ⟨Hcw, #Hdur⟩
  ihave Hrep : walRepCF (hG := ⟨G, atCtx L'⟩) C KBn KBs b' { h.toWalA with W := W' } .none $$ [Hcw Hf HKb]
  · simp only [walRepCF]
    iframe HKb
    icases Perennial.EtcdGrove.Robust.walNoneU_crash (hG := ⟨G, atCtx L'⟩) h.toWalA W' $$ [Hcw Hf] with ⟨Hnt, #Hpo'⟩
    · iframe Hcw Hf
    iframe Hnt Hpo'
  ihave Hfh : walFilesH (hG := ⟨G, atCtx L'⟩) { h.toWalA with W := W' } $$ [Hu Hcd]
  · iunfold walFilesH
    isplitl [Hu]; · iexact Hu
    iexact Hcd
  ihave Hak := Perennial.EtcdGrove.Robust.walAreaTornAK_crash (hG := ⟨G, atCtx L'⟩) h.toWalA W' dir hp
    $$ [Hres Hp Hcr1 Hfh]
  · isplitr [Hfh]
    · iframe Hok Hdur Hp Hres Hcr1
    iexact Hfh
  imodintro
  iexists W', D'
  iframe Hrep Hak Hct Hjr Hall Hsh Hab Hperms Hrest
  isplitr
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh2, -⟩
    iframe Hwi Hsh2 Hdur
  ipureintro; exact hfs

end rest

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
