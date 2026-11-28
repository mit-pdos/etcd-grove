/-
(hraft_robust R6) **`rserver.ServerR`'s ghost steps** on the generation's invariant `rgInv` (BootDefs.lean), which
the main goroutine moves through its phases:
* `rg_readN0_au`: `readN0`'s atomic update; its commit moves `pre` to `unm` (no marker) or, on a marker of size `n`,
  boots the disk at `dir/raft`'s image and moves `pre` to `rstd n g v`;
* `claim_pkg_E`: `claim_pkg` inside a mask holding the draw's invariant (`rgInv` open).
In an update without `notCrashed` the phase may be on its crashed side (`rgCr`): the main goroutine then gets
`crashed`, which it refutes at its next step (`wp_ncfupd`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Stores
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.BootLemmas
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open github_com.hashicorp.raft.examples.hraftnet.service EtcdGrove

set_option maxRecDepth 100000 in
/-- The generation's invariant is open inside `durable`'s atomic updates. -/
theorem rgN_sub_durAu : (↑rgN : CoPset) ⊆ DurFs.durAuMask := by
  intro x hx
  unfold rgN at hx
  have h1 := mask_ndot_ne' nroot "hraftrgen" "osfs" (by decide) x hx
  have h2 := mask_ndot_ne' nroot "hraftrgen" "osfsShared" (by decide) x hx
  have h3 := mask_ndot_ne' nroot "hraftrgen" "durable" (by decide) x hx
  rw [Std.LawfulSet.mem_diff] at h1 h2 h3
  unfold DurFs.durAuMask Fs.osAuMask
  rw [Std.LawfulSet.mem_diff, Std.LawfulSet.mem_diff, Std.LawfulSet.mem_diff]
  exact ⟨⟨⟨CoPset.mem_full, h1.2⟩, h2.2⟩, h3.2⟩

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `crashed`, at the generation's crash names. -/
abbrev rgCrashed : IProp GF := crashed (hC := hG.goose_localGS.goose_crashGS)

/-- **What the main goroutine has after `readN0`**, at its result `o` (`n0Of` of the marker): on a first start
the phase `unm` and its boot resources; on a restart `n`, the phase `rstd n g v` (the disk booted at the image
`I`, its record's half for `disk.Open`), the package's persistent part. -/
def rdPost (K : HK GF) (j : Nat) (rg : RG) : Option Nat → IProp GF
  | none => iprop(rgPh rg .unm ∗ dghostVar rg.γb (DFrac.own 1) (0 : Nat) ∗ token rg.γF ∗ token rg.γFs)
  | some n => iprop(∃ (g : DiskGen) (I : DiskImg) (v : Option GoString), rgPh rg (.rstd n g v) ∗
      ⌜N0Ok n ∧ g.γd = rg.dr ∧ g.f = fRaft rg.J ∧ g.R = rg.R ∧ I.Ok ∧ ∃ S : SnapImg, S.Ok ∧ v = some (encSnap S)⌝ ∗
      chosen K.γc n ∗ srvPkgP K n j ∗
      diskInv g (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) ∗
      ghostVar g.γw (1 : Qp).half ((I, W64 0, DiskWin.idle) : DiskRec))

/-- **`readN0`'s atomic update** (see the file header). -/
theorem rg_readN0_au (K : HK GF) (j : Nat) (rg : RG) (Ψ : Option Nat → IProp GF) :
    ⊢ rgInv K j rg -∗ rgPh rg .pre -∗ £ 2 -∗ dghostVar rg.γb (DFrac.own 1) (0 : Nat) -∗ token rg.γF -∗
      token rg.γFs -∗ (∀ o, (rdPost K j rg o ∨ rgCrashed) -∗ Ψ o) -∗
      AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) rg.dn0 s }> @ DurFs.durAuMask, ∅
        <{ DurFs.durSt (GF := GF) rg.dn0 s, COMM Ψ (n0Of s.cur) }> := by
  iintro #Hinv Hph ⟨Hlc1, Hlc2⟩ Hb HF HFs HK
  iauintro
  unfold atomic_acc
  iunfold rgInv at Hinv
  imod inv_acc (E := DurFs.durAuMask) rgN_sub_durAu $$ Hinv with ⟨Hi, Hclose⟩
  imod later_exists_except0 $$ Hi with ⟨%sn, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%ph, Hi⟩
  icases Hi with ⟨Hdn, Hph0, Hres⟩
  imod Hdn
  imod Hph0
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑rgN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists sn
  iframe Hdn
  isplit
  · -- abort
    iintro Hdn
    imod Hclose2 with -
    imod Hclose $$ [Hdn Hph0 Hres] with -
    · inext; iexists sn, RPh.pre; iframe
    imodintro
    iframe
  -- the read
  iintro Hdn
  imod Hclose2 with -
  imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
  unfold phRes
  icases Hres with ⟨%sr, %ss, Hdr, Hds, %Halt, Hcase⟩
  icases Hcase with ((⟨%Hu, HU⟩ | ⟨%n, %Hm, HM⟩) | Hcr)
  · -- no marker: `pre` → `unm`
    imod ghostVar_update_halves RPh.unm rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
    imod Hclose $$ [Hdn Hph0 Hdr Hds HU] with -
    · inext; iexists sn, RPh.unm
      iframe Hdn Hph0
      dsimp only
      iexists sr, ss
      iframe Hdr Hds
      isplitr; · ipureintro; exact Halt
      ileft; iframe HU; ipureintro; exact Hu
    imodintro
    rw [Hu.1]
    iapply HK
    ileft
    simp only [rdPost, rgPh]
    iframe
  · -- the marker of size `n`: the disk's boot at `dir/raft`'s image, `pre` → `rstd n g v`
    unfold rsrvM
    icases HM with ⟨%HN0, #Hc, #Hpp, %rc, %X, %svs, Hdc, #Hls, %Hrc⟩
    obtain ⟨hsnapP, ⟨I, hI, hsr, hm, hci, hS⟩, hsn⟩ := Hrc
    obtain ⟨sr1, sr2⟩ := sr
    obtain ⟨ss1, ss2⟩ := ss
    simp only at Halt hsr hsn ⊢
    obtain ⟨rfl, rfl⟩ := Halt
    subst hsr
    imod (disk_boot rg.dr (fRaft rg.J) rg.R (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) I hI _) $$ Hdr
      with ⟨%g, %Hg, #Hdi, Htk, Hl, Hs, Hrec⟩
    imod ghostVar_update_halves (RPh.rstd n g ss1) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
    imod (dghostVar_update (1 : Nat) rg.γb (0 : Nat)) $$ Hb with Hb
    imod Hclose $$ [Hdn Hph0 Hds Hlc2 Hdc Hl Hs Hb HF HFs Htk] with -
    · inext; iexists sn, RPh.rstd n g ss1
      iframe Hdn Hph0
      dsimp only
      iframe Hds
      ileft
      iframe Hlc2 Hb HF HFs
      isplitr; · ipureintro; exact Hm
      isplitl [Htk]
      · unfold rgDisk; iframe Hdi Htk; ipureintro; exact Hg
      isplitr; · ipureintro; exact HN0
      iframe Hc Hpp
      iexists rc, X, svs, I.absL (W64 0), I.absS
      iframe Hdc Hls Hl Hs
      ipureintro
      exact ⟨hsn, hsnapP, hm, hci, rfl, hS, I, hI, rfl⟩
    imodintro
    rw [Hm.1]
    iapply HK
    ileft
    simp only [rdPost, rgPh]
    iexists g, I, ss1
    iframe Hph Hc Hpp Hdi Hrec
    ipureintro
    obtain ⟨S, hS, hv, -⟩ := hsn
    exact ⟨HN0, Hg.1, Hg.2.1, Hg.2.2, hI, S, hS, hv⟩
  · -- crashed: the phase as it was
    iunfold rgCr at Hcr
    icases Hcr with ⟨#Hc, Htk⟩
    imod Hclose $$ [Hdn Hph0 Hdr Hds Htk] with -
    · inext; iexists sn, RPh.pre
      iframe Hdn Hph0
      dsimp only
      iexists sr, ss
      iframe Hdr Hds
      isplitr; · ipureintro; exact Halt
      iright; unfold rgCr; iframe Htk; iexact Hc
    imodintro
    iapply HK
    iright
    iexact Hc

/-- **`claim_pkg` with the generation's invariant open** (any mask holding the draw's). -/
theorem claim_pkg_E (K : HK GF) (n j : Nat) (hj : 1 ≤ j ∧ j ≤ 6) {E : CoPset} (hE : ↑drawN ⊆ E) :
    £ 1 ∗ drawInv K ∗ chosen K.γc n ∗ shareTok K j ⊢ |={E}=> srvPkg K n j := by
  iintro ⟨Hlc, #Hinv, #Hc, Htok⟩
  unfold drawInv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with ⟨%m, Ha, Hcase⟩
  unfold chosen
  ihave %Hl := ghost_map_lookup $$ Ha Hc
  icases Hcase with (%Hm | ⟨%n', %Hm, Hd, #Hfi, Hlist⟩)
  · subst Hm
    exfalso
    simp at Hl
  subst Hm
  have hn : n' = n := by
    have := Hl
    rw [show ((∅ : GMap Nat Nat).insert 0 n').lookup 0 = some n' from lookup_insert _ _ _] at this
    exact Option.some.inj this
  subst hn
  ihave ⟨Hj, Hrest⟩ := (BigSepL.bigSepL_lookup_acc (range6_get j hj)).1 $$ Hlist
  icases Hj with (Hp | Ht)
  · imod Hclose $$ [Ha Hd Hrest Htok] with -
    · inext
      iexists _
      iframe Ha
      iright
      iexists n'
      iframe Hd Hfi
      isplitr; · ipureintro; rfl
      ihave H := Hrest $$ %j [Htok]
      · iright; iexact Htok
      rw [range6_set j hj]
      iexact H
    imodintro
    iexact Hp
  · unfold shareTok
    ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Ht Htok
    exfalso
    have := DFrac.valid_op_own hv.1
    simp at this

theorem drawN_sub_rgN : (↑drawN : CoPset) ⊆ ⊤ \ ↑rgN := by
  unfold drawN rgN; exact mask_ndot_ne' nroot "hraft.draw" "hraftrgen" (by decide)

/-- The persistent part of a package. -/
theorem srvPkg_P (K : HK GF) (n j : Nat) : srvPkg K n j ⊢ srvPkgP K n j ∗ srvPkg K n j := by
  iintro H
  unfold srvPkg
  icases H with ⟨#Hi, Hb, #Hf, #Hl⟩
  unfold srvBundle
  icases Hb with ⟨#Hs, Hb⟩
  unfold srvPkgP sidJ
  iframe Hi Hf Hl Hs Hb

/-- **What the main goroutine has after the first start's boot step** (`unm` → `fresh n g gs`): the stores'
invariants, their records' halves for `Fresh`/`FreshSnaps`, the empty stores' views. -/
def freshPost (K : HK GF) (j : Nat) (rg : RG) (n : Nat) : IProp GF :=
  iprop(∃ (g : DiskGen) (gs : SnapGen), rgPh rg (.fresh n g gs) ∗
    ⌜g.γd = rg.dr ∧ g.f = fRaft rg.J ∧ g.R = rg.R ∧ gs.γd = rg.ds ∧ gs.f = fSnap rg.J ∧ gs.R = rg.R⌝ ∗
    srvPkgP K n j ∗ diskInv g (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) ∗
    ghostVar g.γw (1 : Qp).half ((emptyImg, W64 0, DiskWin.fresh false) : DiskRec) ∗
    diskOwnL g LogAbs.empty ∗ diskOwnS g ⟨∅, ∅⟩ ∗ snapsInv gs (rgQc K j n rg) (token rg.γFs) ∗
    ghostVar gs.γw (1 : Qp).half ((none, none, SnapWin.fresh false) : SnapRec) ∗ snapsOwn gs none)

/-- **The first start's boot step** (`unm` → `fresh n g gs`): the package claimed (or found claimed), the
stores booted empty over the generation's families. -/
theorem rg_unm_fresh (K : HK GF) (j : Nat) (rg : RG) (n : Nat) (hj : 1 ≤ j ∧ j ≤ 6) (hn : N0Ok n) :
    ⊢ rgInv K j rg -∗ rgPh rg .unm -∗ £ 1 -∗ £ 1 -∗ £ 2 -∗ drawInv K -∗ chosen K.γc n -∗ token rg.γF -∗ token rg.γFs -∗
      |NC={⊤}=> freshPost K j rg n := by
  iintro #Hinv Hph Hlc1 Hlc2 Hlc3 #Hdraw #Hc HF HFs Hnc
  iunfold rgInv at Hinv
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc1 Hi with ⟨%sn, %ph, Hdn, Hph0, Hres⟩
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  unfold phRes
  icases Hres with ⟨%sr, %ss, Hdr, Hds, %Halt, (⟨%Hu, HU⟩ | Hcr)⟩
  rotate_left
  · iunfold rgCr at Hcr
    icases Hcr with ⟨Hcr, -⟩
    iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr
  -- the package, claimed now or by an earlier generation of this first start
  ihave Hpkg : iprop(|={⊤ \ ↑rgN}=> srvPkg K n j) $$ [HU Hlc2]
  · unfold rsrvU
    icases HU with (Htok | ⟨%n', %-, #Hc', Hp⟩)
    · iapply claim_pkg_E K n j hj drawN_sub_rgN $$ [Hlc2 Htok]
      iframe Hlc2 Htok Hdraw Hc
    · ihave %He := chosen_agree K.γc n n' $$ [Hc Hc']
      · iframe Hc Hc'
      subst n'
      imodintro; iexact Hp
  imod Hpkg with Hpkg
  ihave ⟨#Hpp, Hpkg⟩ := srvPkg_P K n j $$ Hpkg
  imod (disk_boot_fresh rg.dr (fRaft rg.J) rg.R (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) sr _) $$ Hdr HF
    with ⟨%g, %Hg, #Hdi, Htk, Hl, Hs, Hrec⟩
  imod (snap_boot_fresh rg.ds (fSnap rg.J) rg.R (rgQc K j n rg) (token rg.γFs) ss _) $$ Hds HFs
    with ⟨%gs, %Hgs, #Hsi, Htks, Hso, Hrecs⟩
  imod ghostVar_update_halves (RPh.fresh n g gs) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
  imod Hclose $$ [Hdn Hph0 Hpkg Htk Htks Hlc3] with -
  · inext; iexists sn, RPh.fresh n g gs
    iframe Hdn Hph0
    dsimp only
    ileft
    iframe Hpkg Hc Hlc3
    isplitr; · ipureintro; exact ⟨Hu, hn⟩
    isplitl [Htk]
    · unfold rgDisk; iframe Hdi Htk; ipureintro; exact Hg
    · unfold rgSnaps; iframe Hsi Htks; ipureintro; exact Hgs
  imodintro
  iframe Hnc
  unfold freshPost rgPh
  iexists g, gs
  iframe Hph Hpp Hdi Hrec Hl Hs Hsi Hrecs Hso
  ipureintro
  exact ⟨Hg.1, Hg.2.1, Hg.2.2, Hgs.1, Hgs.2.1, Hgs.2.2⟩

/-- **The marker's write** (`durable.Write(n0File(dir), [n])`'s two atomic updates): the rename moves `fresh` to
`mark` (the bootstrapped stores' views, the boot phase `1` and the stores' `Wf` tokens deposited), the sync moves
`mark` to `marked`. -/
theorem rg_mark_au (K : HK GF) (j : Nat) (rg : RG) (n : Nat) (g : DiskGen) (gs : SnapGen) (sst : StableAbs)
    (hsst : bootSst K n j sst) (hn6 : 1 ≤ n ∧ n ≤ 6) (Ψ : IProp GF) :
    ⊢ rgInv K j rg -∗ rgPh rg (.fresh n g gs) -∗ £ 2 -∗
      diskOwnL g (freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst).A -∗ diskOwnS g sst -∗ snapsOwn gs none -∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) -∗ token rg.γF -∗ token rg.γFs -∗ (rgPh rg (.marked n g gs) -∗ Ψ) -∗
      AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) rg.dn0 s }> @ DurFs.durAuMask, ∅
        <{ DurFs.durSt (GF := GF) rg.dn0 ⟨some [W8 n], some s.cur⟩, COMM DurFs.durWriteSync (GF := GF) rg.dn0 Ψ }> := by
  have hn0 : n0Of (some [W8 n]) = some n := by
    unfold n0Of
    have : uint.nat (W8 (n : Int)) = n := by word
    simp only [this]
    rw [if_pos hn6]
  iintro #Hinv Hph ⟨Hlc1, Hlc2⟩ Hl Hs Hso Hb HF HFs HK
  iauintro
  unfold atomic_acc
  iunfold rgInv at Hinv
  imod inv_acc (E := DurFs.durAuMask) rgN_sub_durAu $$ Hinv with ⟨Hi, Hclose⟩
  imod later_exists_except0 $$ Hi with ⟨%sn, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%ph, Hi⟩
  icases Hi with ⟨Hdn, Hph0, Hres⟩
  imod Hdn
  imod Hph0
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑rgN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists sn
  iframe Hdn
  isplit
  · -- abort
    iintro Hdn
    imod Hclose2 with -
    imod Hclose $$ [Hdn Hph0 Hres] with -
    · inext; iexists sn, RPh.fresh n g gs; iframe
    imodintro
    iframe
  -- the rename
  iintro Hdn
  imod Hclose2 with -
  imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
  dsimp only [phRes]
  icases Hres with (⟨%Hf, Hrest⟩ | Hcr)
  · imod ghostVar_update_halves (RPh.mark n g gs) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
    imod Hclose $$ [Hdn Hph0 Hrest Hl Hs Hso Hb HF HFs] with -
    · inext; iexists ⟨some [W8 n], some sn.cur⟩, RPh.mark n g gs
      iframe Hdn Hph0
      dsimp only
      ileft
      icases Hrest with ⟨#Hc, Hpkg, Hd, Hsn, Hlc⟩
      iframe Hc Hpkg Hd Hsn Hlc Hso Hb HF HFs
      isplitr
      · ipureintro
        refine ⟨⟨hn0, ?_⟩, Hf.2⟩
        intro v hv
        simp only [Option.some.injEq] at hv
        subst hv
        exact Hf.1.1
      iexists sst
      iframe Hl Hs
      ipureintro; exact hsst
    imodintro
    -- the sync
    iintro Hnc
    iauintro
    unfold atomic_acc
    imod inv_acc (E := DurFs.durAuMask) rgN_sub_durAu $$ Hinv with ⟨Hi, Hclose⟩
    imod later_exists_except0 $$ Hi with ⟨%sn1, Hi⟩
    imod later_exists_except0 $$ Hi with ⟨%ph1, Hi⟩
    icases Hi with ⟨Hdn, Hph0, Hres⟩
    imod Hdn
    imod Hph0
    ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
    subst Hag
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑rgN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists sn1
    iframe Hdn
    isplit
    · iintro Hdn
      imod Hclose2 with -
      imod Hclose $$ [Hdn Hph0 Hres] with -
      · inext; iexists sn1, RPh.mark n g gs; iframe
      imodintro
      iframe
    iintro Hdn
    imod Hclose2 with -
    imod lc_fupd_elim_later $$ Hlc2 Hres with Hres
    dsimp only [phRes]
    icases Hres with (⟨%Hm, Hrest⟩ | Hcr)
    · imod ghostVar_update_halves (RPh.marked n g gs) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
      imod Hclose $$ [Hdn Hph0 Hrest] with -
      · inext; iexists ⟨sn1.cur, none⟩, RPh.marked n g gs
        iframe Hdn Hph0
        dsimp only
        ileft
        iframe Hrest
        ipureintro
        exact ⟨⟨Hm.1.1, rfl⟩, Hm.2⟩
      imodintro
      iframe Hnc
      iapply HK
      iexact Hph
    · iunfold rgCr at Hcr
      icases Hcr with ⟨Hcr, -⟩
      iexfalso
      iapply notCrashed_crashed $$ Hnc Hcr
  · -- crashed: the phase as it was; the sync refutes it
    iunfold rgCr at Hcr
    icases Hcr with ⟨#Hcr, Htk⟩
    imod Hclose $$ [Hdn Hph0 Htk] with -
    · inext; iexists ⟨some [W8 n], some sn.cur⟩, RPh.fresh n g gs
      iframe Hdn Hph0
      dsimp only
      iright; unfold rgCr; iframe Htk; iexact Hcr
    imodintro
    iintro Hnc
    iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr

end lemmas

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
