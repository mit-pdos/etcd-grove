/- Lean-first (no Rocq counterpart).

# F0's WAL half: the WAL directory of a first start's keep slot across a crash (B4 S15, 2026-12-04)

`notes/etcd-crash-b4.md` §8 (the row "`wal.bootResLeftD cfg`, WAL half"): a crash of a first start before
`newRaftNode` (`memberFirstCrashF0.law`) finds the slot's WAL row `walNoSaveF h blank` (`SrvKeep.lean`). Across the
crash (`walCrashWal`, from `walInv_crash` at the slot's `srvWalKeep h`), the new generation's WAL directory `h.dir`,
at incarnation `0`, holds no WAL, or (only at `blank = true`) a blank WAL: any crash image of a blank one
(`walDiskAt_crash_blank_keep`, the row's left arm), or, from the opened WAL at `Create`'s history (the row's right
arm, `walHistH_crash_blank`), the WAL with the empty history, nothing purged, `h`'s metadata, sized.

What is still missing for `wal.bootResLeftD`'s WAL area (`walAreaFreshA`/`walAreaBlankA` at the new generation):
the area's invariant and resources at `W'` (`walBootCrash` over `crashRest_treeS'`'s claims), and for the blank
case `walFilesR`'s facts: the left arm says nothing of the WAL's metadata, sizing or history beyond `walBlank`, and
`walFilesR`'s not-torn wand `□ (walTornI h.dir 0 -∗ False)` has no source at a new generation (the torn
incarnations' authority is inside `walInv`, and nothing persistent excludes a later `walTornRes_insert`); see
`notes/etcd-crash-b4.md`, START HERE (S15).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsHBlank
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section walCrash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **F0's WAL half** (B4 S15; B4 S16: one blank case, `walNoSaveD`): from the crash view to the new generation's
WAL names `W'` and the slot's WAL row `walNoSaveF h blank`, the new generation's WAL directory `h.dir` at
incarnation `0`: no WAL; or a WAL `Create` wrote with nothing saved to it (the empty history, nothing purged, a
server's metadata, sized), from either arm of the row, and (B4 S17, WN-1 Q4) either `blank = true` with the old
generation's `walNamed` of the WAL (case (B)'s source: `walCrash` keeps `named`), or `blank = false` (the row's unnamed
arm: case (C)). (B4 S19) The `walNamed` is the new generation's, at incarnation `0` (`walNamed_crash_keep`). (B4 S20, the pairing gap) No WAL only at `blank = false`: the row's
no-WAL arm says so, and a named WAL survives the crash (`walDiskAt_crash_named_keep`). -/
theorem memberFirst_walCrash (h : WalH GF) (W' : WalFs.WalGS GF) (blank : Bool) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walNoSaveF h blank ⊢
      (WalFs.walAbsentI (W := W') h.dir 0 ∗ ⌜blank = false⌝) ∨
      (∃ d' : WalDur, WalFs.walDiskAtI (W := W') h.dir 0 d' ∗ ⌜walNoSaveD d'⌝ ∗
        ((⌜blank = true⌝ ∗ WalFs.walNamed (W := W') h.dir 0) ∨ ⌜blank = false⌝)) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walNoSaveF
  iintro ⟨Hcs, -, (⟨%i, %o, Hd, %ho, Hb⟩ | ⟨Hh, %hb⟩)⟩
  · cases o with
    | none =>
      have e1 : WalFs.walDirIsI (W := h.W) h.dir i none = WalFs.walAbsentI (W := h.W) h.dir i := rfl
      irevert Hd; rw [e1]; iintro Hd
      ihave %hbf : ⌜blank = false⌝ $$ [Hb]
      · icases Hb with (%hn | ⟨%hb, -⟩ | %hb)
        · ipureintro; exact hn.2
        · exact absurd hb.1 (by simp)
        · ipureintro; exact hb
      icases WalFs.walAbsent_crash_keep h.W W' h.dir i $$ Hcs Hd with ⟨-, Ha⟩
      ileft; iframe Ha; ipureintro; exact hbf
    | some d =>
      have hd := ho d rfl
      have e1 : WalFs.walDirIsI (W := h.W) h.dir i (some d) = WalFs.walDiskAtI (W := h.W) h.dir i d := rfl
      irevert Hd; rw [e1]; iintro Hd
      have hbl : WalFs.walBlank (d.H.map WalOpG.toM) := by
        rw [hd.1]; intro o ho; cases ho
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
      icases Hb with (%hn | ⟨%hb, #Hn⟩ | %hb)
      · cases hn.1
      · icases WalFs.walDiskAt_crash_named_keep h.W W' h.dir i d $$ Hcs Hd Hn with
          ⟨-, %I, %k, %hIk, Hd', #Hn'⟩
        iright
        iexists _
        iframe Hd'
        isplitr
        · ipureintro; exact himg I k hIk.1 hIk.2
        ileft
        isplitr
        · ipureintro; exact hb.2
        iexact Hn'
      · icases WalFs.walDiskAt_crash_blank_keep h.W W' h.dir i d hbl $$ Hcs Hd with
          ⟨-, (⟨Ha, -⟩ | ⟨%I, %k, ⟨%hI, -, %hk⟩, Hd'⟩)⟩
        · ileft; iframe Ha; ipureintro; exact hb
        · iright
          iexists _
          iframe Hd'
          isplitr
          · ipureintro; exact himg I k hI hk
          iright; ipureintro; exact hb
  · obtain ⟨hb, hmd⟩ := hb
    icases walHistH_crash_blank h W' $$ [Hcs Hh] with ⟨-, ⟨%d', Hd, %hd, #Hn⟩⟩
    · iframe Hcs Hh
    iright
    iexists d'
    iframe Hd
    isplitr
    · ipureintro
      obtain ⟨id, cid, hm⟩ := hmd
      exact ⟨hd.1, hd.2.1, ⟨id, cid, hd.2.2.1.trans hm⟩, hd.2.2.2.1, hd.2.2.2.2⟩
    ileft
    isplitr
    · ipureintro; exact hb
    iexact Hn

end walCrash


/-! ## Gap 1's last step: the WAL area at the new generation from its pieces (B4 S16)

What `walBootCrash` (the area's invariant and resources at `W'`) and `memberFirst_walCrash` (the WAL directory) give,
assembled into `wal.bootResLeftD`'s WAL-area disjuncts. Two inputs have no source yet (`notes/etcd-crash-b4.md`,
START HERE S16): `walNamed (W := W') dir 0` (a WAL `Create` renamed into place, not yet fsynced into its parent, may
survive a kill with `named = false`, `GooseLang/Ext/AbsDisk/Impl.lean`'s `walCrash`), and the never-torn wand at
the new generation (gap 3, `walNotTornBoot`, to be discharged by WT-1's clean-incarnation ghost). -/

section pureNoSave
variable [GooseExts]

/-- **A WAL `Create` wrote, nothing saved, meets a restart's facts at `walFresh` and the empty history**
(`walFilesR`'s pure part, at the metadata's ids). -/
theorem walFilesFactsC_noSave {d : WalDur} (hd : walNoSaveD d) :
    ∃ id cid : w64, walFilesFactsC id cid walFresh [] d ∧ d.cut = 0 ∧ d.pur = 0 := by
  obtain ⟨hH, hc, ⟨id, cid, hm⟩, hsz, hp⟩ := hd
  refine ⟨id, cid, ⟨?_, ?_, ?_, ?_, ?_, hm, hsz, ?_⟩, hc, hp⟩
  · rw [hH]; rfl
  · simp [walRead, walLive, walFoldChkFrom]
  · intro n τ' h
    simp [walLive, walFoldChkFrom] at h
    subst h
    simp [walFresh, StorContents.last, StorContents.commit, StorContents.b]
  · intro j hj; simp at hj
  · unfold walIdxLe; exact ⟨fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  · rw [hH]; intro hs es h; simp at h

end pureNoSave

section areaIntro
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The never-torn wand at a new generation** (gap 3, B4 S16; the coordinator's decision 2026-12-04: a named
hypothesis of F0, an internal obligation, not trust): at a crash of a first start before any `Save` (the crash view
and the slot's row `walNoSaveF h blank`, both given back; to be used before `memberFirst_walCrash`, which consumes
them), incarnation `0` of `h.dir` is never recorded torn at the new generation's WAL names `W'`. Not provable today:
nothing produces such a wand (WT-1, `/shared/tmp/coord-03/wt1-nottorn.md`); to be proved by WT-1's route (1), a
"clean incarnation" ghost minted at the crash boot for a WAL with nothing written past `Create`'s frames, after the
WAL stuck-handle unit. Route (1) also strengthens the row with the clean ghost, so this statement's premises may grow
then. Stated over the slot's row, not over any blank WAL at a new generation: a WAL whose durable history is empty
may still be torn (WT-1's attack: unsynced `Save`s cut by a crash). (B4 S17, 2026-12-04, WN-1 Q4) Over the row's
three arms (no WAL; a named blank WAL at `blank = true`; a blank WAL, named or not, at `blank = false`), so its
statement covers case (C)'s unnamed WAL as well: the wand is about the incarnation, not about its name. -/
abbrev walNotTornBoot.law : Prop :=
  ∀ (h : WalH GF) (W' : WalFs.WalGS GF) (blank : Bool),
    letI := h.ext; letI := h.semOk; letI := h.has
    iprop(WalFs.walCrashWal h.W W' ∗ walNoSaveF h blank) ⊢
      iprop(WalFs.walCrashWal h.W W' ∗ walNoSaveF h blank ∗ □ (WalFs.walTornI (W := W') h.dir 0 -∗ False))

/-- **`dir`, at incarnation `i`, names no WAL: `dir` names no WAL.** -/
theorem walAbsentI_walAbsent (a : WalA GF) (dir : GoString) (i : Nat) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walAbsentI (W := a.W) dir i ⊢ WalFs.walAbsent (W := a.W) dir := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold WalFs.walAbsentI WalFs.walDirIsI WalFs.walAbsent WalFs.walDirIs
  iintro ⟨%M, %I, HM, HI, %h1, -⟩
  iexists M, I
  iframe HM HI
  ipureintro; exact h1

/-- **The fresh WAL area from its pieces** (case (A) at the new generation). -/
theorem walAreaFreshA_intro (a : WalA GF) (dir : GoString)
    (hp : a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok ∗ WalFs.walCrashTok ∗
      WalFs.walAbsentI a.dir 0 ⊢
    walAreaFreshA a dir := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨Hok, Hdur, Hp, Hres, Hcp, Hut, Hct, Hab⟩
  ihave Hab := walAbsentI_walAbsent a a.dir 0 $$ Hab
  iunfold walAreaFreshA
  isplitr [Hok Hdur Hp Hres Hcp Hut Hct Hab]
  · ipureintro; exact hp
  iframe Hok Hdur Hp Hres Hcp Hut Hct Hab

/-- **The WAL area holding a blank WAL from its pieces** (case (B) at the new generation): the area's resources, the
WAL directory's (`memberFirst_walCrash`'s blank case), its `walNamed`, lock token and call permission's half, and
the never-torn wand. -/
theorem walAreaBlankA_intro (a : WalA GF) (dir : GoString) (d : WalDur)
    (hp : a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir)
    (hd : walNoSaveD d) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok ∗
      WalFs.walDiskAtI a.dir 0 d ∗ WalFs.walNamed a.dir 0 ∗ WalFs.walUnlockedTok ∗
      Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗ □ (WalFs.walTornI a.dir 0 -∗ False)) ⊢
    walAreaBlankA a dir := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  obtain ⟨id, cid, hf, hc⟩ := walFilesFactsC_noSave hd
  iintro ⟨Hok, Hdur, Hp, Hres, Hcp, Hct, Hd, Hn, Hu, Hc, #Ht⟩
  iunfold walAreaBlankA
  isplitr [Hok Hdur Hp Hres Hcp Hct Hd Hn Hu Hc]
  · ipureintro; exact hp
  isplitl [Hok Hdur Hp Hres Hcp Hct]
  · iframe Hok Hdur Hp Hres Hcp Hct
  iexists id, cid
  iunfold walFilesR
  iexists 0, d
  iframe Hd Hn Hu Hc Ht
  ipureintro; exact ⟨hf, hc⟩

/-- (B4 S17, 2026-12-04) **The WAL area holding a blank WAL whose name may not be durable, from its pieces** (case
(C) at the new generation): `walAreaBlankA_intro` without `walNamed`. -/
theorem walAreaUnnamedA_intro (a : WalA GF) (dir : GoString) (d : WalDur)
    (hp : a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir)
    (hd : walNoSaveD d) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok ∗
      WalFs.walDiskAtI a.dir 0 d ∗ WalFs.walUnlockedTok ∗
      Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗ □ (WalFs.walTornI a.dir 0 -∗ False)) ⊢
    walAreaUnnamedA a dir := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  obtain ⟨id, cid, hf, hc⟩ := walFilesFactsC_noSave hd
  iintro ⟨Hok, Hdur, Hp, Hres, Hcp, Hct, Hd, Hu, Hc, #Ht⟩
  iunfold walAreaUnnamedA
  isplitr [Hok Hdur Hp Hres Hcp Hct Hd Hu Hc]
  · ipureintro; exact hp
  isplitl [Hok Hdur Hp Hres Hcp Hct]
  · iframe Hok Hdur Hp Hres Hcp Hct
  iexists id, cid, 0, d
  iframe Hd Hu Hc Ht
  ipureintro; exact ⟨hf, hc⟩

/-- (B4 S20, 2026-12-04) **The slot's row holds the area root's durability** (persistent). -/
theorem walNoSaveF_dirDurable (h : WalH GF) (blank : Bool) :
    letI := h.ext; letI := h.semOk; letI := h.has
    walNoSaveF h blank ⊢ walNoSaveF h blank ∗ WalFs.dirDurable (W := h.W) h.r := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walNoSaveF
  iintro ⟨#Hd, Hr⟩
  isplitl [Hr]
  · iframe Hd Hr
  · iexact Hd

/-- (B4 S19, 2026-12-04) **The new generation's WAL area in `wal.bootResLeftD`'s three-case form**, from the crash view,
the slot's WAL row `walNoSaveF h blank` and the area's pieces at the new generation's WAL names `W'` (what
`walBootCrash` and the tree's crash give: the area's invariant and resources (B4 S20: the root's `dirDurable` from
the row, across the crash), the root's spine and whole call
permission, the lock and crash tokens): (A) at `blank = false` (B4 S20) the area fresh (no WAL), (B) at `blank = true` the area holding a blank
named WAL, or (C) at `blank = false` the area holding a blank WAL whose name may not be durable. The never-torn wand
is the named hypothesis `walNotTornBoot.law`; the call permission's halves are the area's and the WAL directory's
(`hkey`: the directory's key is the root's). -/
theorem memberWalArea_left [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (hNT : walNotTornBoot.law (GF := GF)) (h : WalH GF) (W' : WalFs.WalGS GF) (blank : Bool)
    (dir : GoString) (hp : h.dir = dir ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (hkey : Fs.callKey h.R h.dir = Fs.callKey h.R h.r) :
    letI := h.ext; letI := h.semOk; letI := h.has
    iprop(WalFs.walCrashWal h.W W' ∗ walNoSaveF h blank ∗
      WalFs.walAreaOk (W := W') walCodec walSrvMr h.R h.jr h.r ∗
      Fs.osPathS h.R h.r (DFrac.own 1) h.jr ∗ WalFs.walAreaRes (W := W') h.jr ∗
      Fs.osCallPerm (Fs.callKey h.R h.r) 1 ∗ WalFs.walUnlockedTok (W := W') ∗ WalFs.walCrashTok (W := W')) ⊢
    (⌜blank = false⌝ ∗ walAreaFreshA { h.toWalA with W := W' } dir) ∨
      (⌜blank = true⌝ ∗ walAreaBlankA { h.toWalA with W := W' } dir) ∨
      (⌜blank = false⌝ ∗ walAreaUnnamedA { h.toWalA with W := W' } dir) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  have hsplit' : Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey h.R h.r) 1 ⊢
      Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey h.R h.r) (1 : Qp).half ∗
        Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey h.R h.dir) (1 : Qp).half := by
    rw [hkey]
    have h2 := (Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey h.R h.r) (1 : Qp).half (1 : Qp).half).1
    rwa [Qp.half_add_half] at h2
  iintro ⟨Hcs, Hrow, Hok, Hp, Hres, Hcp, Hu, Hct⟩
  icases walNoSaveF_dirDurable h blank $$ Hrow with ⟨Hrow, #Hd0⟩
  icases WalFs.dirDurable_crash_keep h.W W' h.r $$ Hcs Hd0 with ⟨Hcs, #Hdur⟩
  icases hNT h W' blank $$ [Hcs Hrow] with ⟨Hcs, Hrow, #Ht⟩
  · iframe Hcs Hrow
  icases memberFirst_walCrash h W' blank $$ [Hcs Hrow] with (⟨Ha, %hb⟩ | ⟨%d', Hd, %hd, (⟨%hb, #Hn⟩ | %hb)⟩)
  · iframe Hcs Hrow
  · ileft
    isplitr
    · ipureintro; exact hb
    iapply walAreaFreshA_intro { h.toWalA with W := W' } dir hp
    iframe Hok Hdur Hp Hres Hcp Hu Hct Ha
  · iright; ileft
    isplitr
    · ipureintro; exact hb
    icases hsplit' $$ Hcp with ⟨Hcp, Hcd⟩
    iapply walAreaBlankA_intro { h.toWalA with W := W' } dir d' hp hd
    iframe Hok Hdur Hp Hres Hcp Hct Hd Hn Hu Hcd Ht
  · iright; iright
    isplitr
    · ipureintro; exact hb
    icases hsplit' $$ Hcp with ⟨Hcp, Hcd⟩
    iapply walAreaUnnamedA_intro { h.toWalA with W := W' } dir d' hp hd
    iframe Hok Hdur Hp Hres Hcp Hct Hd Hu Hcd Ht

end areaIntro

end EtcdGrove
end Perennial

end
