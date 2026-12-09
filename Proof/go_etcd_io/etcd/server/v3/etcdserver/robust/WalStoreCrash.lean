/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; branch `robust-scaffold-wal/2026-12-09`, not for landing).** The WAL
store's crash law, per representation: from the crash view (`walCrashWal`), the representation `walRep h w` at the old
generation and the new generation's lock token and the WAL directory's call permission's half, the next generation's
closed representation `walRepC` at a `walAbsCrash` successor `w'` of `w`. A fresh WAL stays fresh (`none`, `made md []`),
a pending birth (`made md (c :: H) 0`) is born or not by the crash (`walAbsCrash_pending`), a saved WAL keeps a prefix at
least its synced one (risk (a)).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsHBlank
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash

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

/-- **The WAL's closed representation over the area `a`** (a generation's start, after a crash): `none`: no WAL, or
one with nothing saved, clean; `made md [] 0`: a WAL with nothing saved, clean, the metadata `md` (or its closed files
at the empty history); `made md H m`, `H` non-empty: its closed files (`walFilesC`) at a history `Hs` the abstract one
describes, all synced. -/
def walRepC (a : WalA GF) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i))
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ((∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
          ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
        (∃ (σ : StorContents) (id cid : w64), walFilesC a id cid σ [] true ∗ ⌜md = walMetaEnc id cid⌝)))
  | .made md (c :: H) m =>
      iprop(∃ (Hs : WalHist) (σ : StorContents) (id cid : w64), walFilesC a id cid σ Hs true ∗
        ⌜md = walMetaEnc id cid ∧ walHistAbs Hs (c :: H) ∧ m = Hs.length⌝)

theorem walRead_nil : walRead [] = some EtcdGrove.walFresh := by
  first | rfl | simp [walRead, walLive, walFoldChkFrom]

theorem walImg_nil {E : Type} {I : List (WalOpG E)} (h : walImg ([] : List (WalOpG E)) 0 I) : I = [] := by
  obtain ⟨j, -, hj, hI | ⟨_, _, _, hh, _⟩⟩ := h
  · simp at hj; subst hj; simpa using hI
  · simp at hh

/-- **The store's crash law, per representation** (see the file header). -/
theorem walRep_crash (h : WalH GF) (W' : WalFs.WalGS GF) (w : WalAbs) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walRep h w ∗ WalFs.walUnlockedTok (W := W') ∗
      Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ⊢
      ∃ w', ⌜walAbsCrash w w'⌝ ∗ walRepC { h.toWalA with W := W' } w' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨Hcs, Hr, Hu, Hc⟩
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · -- `none`: the directory's fragment
    unfold walRep
    icases Hr with ⟨%i, %o, Hr⟩
    iunfold walNoSaveF0I at Hr
    icases Hr with ⟨Hd, %hD, Hcl, -⟩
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
    iexists WalAbs.made md [] 0
    isplitr
    · ipureintro; exact ⟨0, Nat.le_refl _, Nat.le_refl _, rfl⟩
    unfold walRepC
    dsimp only
    isplitr
    · ipureintro; rfl
    icases Hr with (⟨%i, %d, Hr, %hmd⟩ | ⟨Hr, %hmd⟩)
    · -- closed: named and clean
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
  · -- `made md (c :: H) m`: the history, a prefix of it kept
    unfold walRep
    icases Hr with ⟨%Hs, HH, #Hsy, %hr⟩
    obtain ⟨hmd, ⟨id, cid, hid⟩, hmHs, hab, hok⟩ := hr
    icases walHistH_crash h W' Hs m id cid (hmd.trans hid) $$ [Hcs HH Hsy Hu Hc] with ⟨-, %j, %hj, Hf⟩
    · iframe Hcs HH Hsy Hu Hc
    obtain ⟨hmj, hjl⟩ := hj
    have hkk := hok j hjl
    rcases j with _ | j'
    · -- nothing past the empty prefix kept: not born
      have hpre : walRead (Hs.take 0) = some EtcdGrove.walFresh ∧ _ := ⟨walRead_nil, hkk⟩
      ihave Hf := Hf $$ %EtcdGrove.walFresh %hpre
      iexists WalAbs.made md [] 0
      isplitr
      · ipureintro; exact ⟨0, hmj, Nat.zero_le _, rfl⟩
      unfold walRepC
      dsimp only
      isplitr
      · ipureintro; rfl
      iright
      iexists EtcdGrove.walFresh, id, cid
      isplitl [Hf]
      · simp only [List.take_zero]
        iexact Hf
      ipureintro; exact hid
    · -- the prefix `j' + 1` kept: born, at it
      have hlen := hab.1
      have hj1 : j' < (c :: H).length := by rw [hlen]; omega
      have hrd := hab.2 (j' + 1) (by omega) hjl
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hj1] at hrd
      have hpre := And.intro hrd hkk
      ihave Hf := Hf $$ %_ %hpre
      iexists WalAbs.made md (c :: H.take j') (j' + 1)
      isplitr
      · ipureintro; exact ⟨j' + 1, hmj, by rw [hlen]; exact hjl, rfl⟩
      unfold walRepC
      dsimp only
      iexists Hs.take (j' + 1), (c :: H)[j'], id, cid
      isplitl [Hf]
      · iexact Hf
      ipureintro
      refine ⟨hid, walHistAbs_take hab (j' + 1), ?_⟩
      simp only [List.length_take]; omega

end crash

end Robust
end EtcdGrove
end Perennial
