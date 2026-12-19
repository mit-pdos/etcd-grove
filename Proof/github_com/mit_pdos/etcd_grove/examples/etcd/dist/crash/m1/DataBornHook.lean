/- The defrag thread's atomic updates on the running member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHookMember
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragHook
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentInstall

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

private theorem defrag_inode_mask_base : (↑inoMN : CoPset) ⊆ osAuMask ∖ ↑dataBN := by
  have h1 : (↑Fs.osN : CoPset) ## ↑inoMN := by
    unfold Fs.osN inoMN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h2 : (↑Fs.osShN : CoPset) ## ↑inoMN := by
    unfold Fs.osShN inoMN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h3 : (↑dataBN : CoPset) ## ↑inoMN := by
    unfold dataBN inoMN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hn, hq⟩⟩, fun hn => h2 q ⟨hn, hq⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩

private theorem defrag_registry_mask_base : (↑dataHNB : CoPset) ⊆ osAuMask ∖ ↑dataBN := by
  have h1 : (↑Fs.osN : CoPset) ## ↑dataHNB := by
    unfold Fs.osN dataHNB; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑Fs.osShN : CoPset) ## ↑dataHNB := by
    unfold Fs.osShN dataHNB; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hn, hq⟩⟩, fun hn => h2 q ⟨hn, hq⟩⟩, fun hn => dataBN_dataHNB q ⟨hn, hq⟩⟩

/-- During rename the backend already holds the temporary name's row. -/
private theorem defrag_member_mask : (↑dataBN : CoPset) ⊆ osAuMask ∖ ↑backend.tmpN := by
  have h : (↑dataBN : CoPset) ## ↑backend.tmpN := by
    unfold dataBN backend.tmpN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨dataBN_sub_osAu q hq, fun hm => h q ⟨hq, hm⟩⟩

private theorem defrag_reserve_tmp (N : Namespace) (h : (↑N : CoPset) ⊆ osAuMask ∖ ↑dataBN)
    (hd : (↑N : CoPset) ## ↑backend.tmpN) :
    (↑N : CoPset) ⊆ osAuMask ∖ ↑backend.tmpN ∖ ↑dataBN := by
  intro q hq
  obtain ⟨ha, hb⟩ := LawfulSet.mem_diff.1 (h q hq)
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨ha, fun hm => hd q ⟨hq, hm⟩⟩, hb⟩

private theorem defrag_inode_mask : (↑inoMN : CoPset) ⊆ osAuMask ∖ ↑backend.tmpN ∖ ↑dataBN := by
  apply defrag_reserve_tmp _ defrag_inode_mask_base
  unfold inoMN bN backend.tmpN
  exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))

private theorem defrag_registry_mask : (↑dataHNB : CoPset) ⊆ osAuMask ∖ ↑backend.tmpN ∖ ↑dataBN := by
  apply defrag_reserve_tmp _ defrag_registry_mask_base
  unfold dataHNB backend.tmpN
  exact ndot_ne_disjoint nroot (by decide)

private theorem defrag_open_mask (B : BNames) (path : GoString) (h : B.db.ns = dbNs path) :
    (↑dataBN : CoPset) ⊆ dfOpenMask B := by
  have hc : (↑dataBN : CoPset) ## ↑cmtN := by
    unfold dataBN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  unfold dfOpenMask
  rw [h]
  intro q hq
  have hdb : (↑dataBN : CoPset) ## ↑(dbNs path) := by
    unfold dataBN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  obtain ⟨h1, hsh⟩ := LawfulSet.mem_diff.1 (dataBN_sub_osAu q hq)
  obtain ⟨_, hos⟩ := LawfulSet.mem_diff.1 h1
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
    ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hdb q ⟨hq, hn⟩⟩, hos⟩, hsh⟩, fun hn => hc q ⟨hq, hn⟩⟩

section hook
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF) (eqD : Data → Data → Prop)
    (L : GooseLocalGS GF) (g : DataGB) (γd γf key : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (B : BNames) (J : Ino)

private theorem defrag_commit_mask : (↑cmtN : CoPset) ⊆ osAuMask ∖ ↑backend.tmpN ∖ ↑dataBN := by
  apply defrag_reserve_tmp _ writer_install_mask
  unfold cmtN bN backend.tmpN
  exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))

def runCellLoanB (γf key : GName) (r : GName × Ino × Option Nat × GName) (ρ : GName)
    (B : BNames) (J cur : Ino) (D : Data) (gd : Gen) (qo : Qp) : IProp GF :=
  iprop(runCellKeyB key r ρ ∗
    runReceiptB γf (runLoanIdB B J cur D gd qo (1 : Qp).half.half (1 : Qp).half.half))

/-- Reopen borrows the name but leaves its history unchanged. Both
the abort and commit paths release the exact permit they acquired. -/
theorem bornDefrag_open (hns : B.db.ns = dbNs (config.backendPathOf c.dd)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗ □ runCellDirB c L g J ∗
      runCellFreeB γf key r ρ ⊢
      dfOpenStep B (config.backendPathOf c.dd) J (runCellFreeB γf key r ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold dfOpenStep
  iintro ⟨#Hs, #Hdir, Hu⟩ %d %b %h %l %hp Hn Hnc
  have hb := (snapCrash.child_inj (show NameOk go!"db" by decide) hp.2 hp.1).2
  subst b
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -⟩
  imodintro; iframe Hnc
  iunfold dfOpenAU
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own l) h ∗ runCellFreeB γf key r ρ)
    (dfOpenMask B) $$ [] [$Hn $Hu]
  iintro !> ⟨Hn, Hu⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc (defrag_open_mask B _ hns) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases dataRepB_lend c eqD L g γd γf key WLb r ρ J h l $$ [$Hdir $Hu $Hrep $Hn]
    with ⟨Hnames, Hk, Hp, %R, %old, %nl, -, -, Hf, Ht, Hback⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ dfOpenMask B ∖ ↑dataBN from LawfulSet.empty_subset)) with Hmask
  imodintro; iframe Hnames Hnc
  isplit
  · iintro Hnames
    imod Hmask with -
    icases dataRepB_restore c eqD L g γd γf key WLb r ρ J R old h l
      $$ [$Hnames $Hk $Hp $Hf $Ht $Hback] with ⟨Hn, Hu, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro; isplitl [Hn]; · iExactEq Hn; rfl
    iExactEq Hu; rfl
  iintro %u Hnames
  imod Hmask with -
  icases dataRepB_restore c eqD L g γd γf key WLb r ρ J R old h l
    $$ [$Hnames $Hk $Hp $Hf $Ht $Hback] with ⟨Hn, Hu, Hrep⟩
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro; isplitl [Hn]; · iExactEq Hn; rfl
  iExactEq Hu; rfl

/-- At sync the old file is no longer a possible crash result. Recover
the three shares for code and retain the cell permission until reopen. -/
theorem bornDefrag_sync (hns : B.db.ns = dbNs (config.backendPathOf c.dd)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗ □ runCellDirB c L g J ⊢
      dfSyncStep B (config.backendPathOf c.dd) J (runCellFreeB γf key r ρ) (runCellLoanB γf key r ρ B J) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold dfSyncStep
  iintro ⟨#Hs, #Hdir⟩ %i %D %gd %qo Hr Hname Hnc
  ihave #Hstore := Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -⟩
  iinv Hinv with Hi Hclose
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold runCellLoanB at Hr
  icases Hr with ⟨Hk, Hr⟩
  imod dataRepB_sync c eqD L g γd γf key WLb r ρ J B i D gd qo
    $$ [$Hdir $Hk $Hr $Hrep $Hname] with ⟨Hrep, Hu, Hname, Ho, Hg, Hs⟩
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro; iframe Hnc Hname Ho Hg Hs
  iapply bornDefrag_open c img eqD L g γd γf key WLb r ρ B J hns $$ [$Hstore $Hdir $Hu]

/-- Finish a successful rename inside the member update. The backend
overwrites the in-memory current inode at this point. The member keeps
the old file and the loan until the caller's directory sync. -/
theorem bornDefrag_move (R : Roots) (old cur : Ino) (b : GoString) (hs hd : NamesH) (x s nl : Nat)
    (l q : Qp) (D : Data) (gd : Gen) (qo : Qp) (Fm Qm : Ino → IProp GF)
    (hfs : ∃ cf, theFs GF = some cf) (hc : CrashLeaves hd J go!"db" (durNamed old) nl) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dataHandB c img L γf WLb g ∗ runWriterB c L γf g.γb r B (some ρ) ∗ runMoveCellB L r.1 r.2.1 B ∗
      dfMoveLaw B D gd qo Fm Qm ∗
      runCellKeyB key r ρ ∗ runPermitB γf ∗ commitLbOr L nl ∗
      runFileB g r.2.1 r.1 old r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) ∗
      (runDbWindowB c L γf g R WLb J old hd none none none r (some ρ) -∗
          dataRepB c eqD L g γd γf WLb (defrag := some key)) ∗ Fm cur ∗
      renFileOut J J cur (.only [b]) (.only [go!"db"]) b go!"db" hs hd
        (.own l) (.own (q + (1 : Qp).half)) (some (x, s)) ⊢
    |={osAuMask ∖ ↑backend.tmpN ∖ ↑dataBN}=> dataRepB c eqD L g γd γf WLb (defrag := some key) ∗
      renFileOut J J cur (.only [b]) (.only [go!"db"]) b go!"db" hs hd (.own l) (.own q) (some (x, s)) ∗
      Qm cur ∗ runCellLoanB γf key r ρ B J cur D gd qo := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runMoveCellB dfMoveLaw
  iintro ⟨#Hhand, #Hwriter, ⟨#Hswap, #Hpark⟩, #Hmove, Hk, Hp, #Hlb, Hf, Ht, Hback, HF, Hout⟩
  imod osCommitLb_zero (L := atCtxD L) with #Hz
  ihave #Hdb : nameCrash hd J go!"db" (durNamed old) $$ []
  · iunfold nameCrash
    iexists nl
    isplitr
    · iunfold commitLbOr at Hlb
      icases Hlb with (%hn | Hn)
      · subst nl; iexact Hz
      iexact Hn
    ipureintro; exact hc
  icases runDefragB_rename L J old cur b hs hd x s l q hfs $$ [$Hdb $Hout] with ⟨Hout, Hren⟩
  imod runFileB_select c L γf g r B ρ old img WLb _ defrag_inode_mask defrag_registry_mask
    $$ [$Hhand $Hwriter $Hswap $Hpark $Hf $Ht] with Hpin
  icases runMovedPinB_for_commit L g r ρ B old _ defrag_inode_mask $$ [$Hpin $Hpark]
    with ⟨Ht, Hhold, Hrestore⟩
  iunfold runWriterB at Hwriter
  icases Hwriter with ⟨%P, %W, %Pk, %Pkh, %A, %Pr, %IC, %Hk, %gic, %gout, -, #Hinv⟩
  imod Hmove $$ %r.2.1 %(gqOf r.1) %r.1 %P %W %Pk %Pkh %Pr
    %(fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ kbStageB c r.2.2.2 g.γb r.2.2.1 Dl Dn)) %IC
    %(fun D => iprop(srvRetired ρ ∨ monoNatLbOwn r.2.2.2 (uint.nat (metaIdx D)))) %gic %gout %Hk Hinv
    %cur %old %(osAuMask ∖ ↑backend.tmpN ∖ ↑dataBN) [] HF Hhold Ht with ⟨Ht, Hhold, Hold, Ho, Hg, Hs, HQ⟩
  · ipureintro; exact ⟨defrag_commit_mask, defrag_inode_mask⟩
  imod Hrestore $$ %cur Ht Hhold with Hpin
  imod runDbWindowB_rename c L γf g R WLb J old hd none none r B ρ cur x (renFileEnt J b J go!"db" cur hd s)
    D gd qo (1 : Qp).half.half (1 : Qp).half.half
    $$ [$Hp $Hren Hpin Ho Hg Hs Hold] with ⟨Hw, Hr⟩
  · iunfold runDefragB; iframe Hswap Hpin Ho Hg Hs Hold
  imodintro
  iunfold runCellLoanB
  iframe Hout HQ Hk Hr
  iapply Hback $$ Hw

/-- The source belongs entirely to the backend. On abort restore the
member's half and try again with the same permission. On success let
the commit token authorize the move and replace the permit by a receipt. -/
theorem bornDefrag_rename (src : GoString) (D : Data) (gd : Gen) (qo : Qp) (Fm Qm : Ino → IProp GF) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗ □ runCellDirB c L g J ∗
      runWriterB c L γf g.γb r B (some ρ) ∗ runMoveCellB L r.1 r.2.1 B ∗
      dfMoveLaw B D gd qo Fm Qm ∗ runCellFreeB γf key r ρ ⊢
      renStep src (config.backendPathOf c.dd) B.db none (some (1 : Qp).half) J Fm
        (fun i => iprop(Qm i ∗ runCellLoanB γf key r ρ B J i D gd qo)) (M := osAuMask ∖ ↑backend.tmpN) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hs, #Hdir, #Hwriter, #Hcell, #Hmove, Hu⟩
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hpure, #Hhand, -⟩
  obtain ⟨cf, hfs⟩ := hpure.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = Sf := cf.has.sem_eq.symm.trans Hf.sem_eq
    have hh := cf.ne
    rw [hS] at hh
    exact hh
  iunfold renStep
  iright
  isimp only [onFs_eq, fracPlus]
  iintro %R0 %d %b %bt %cur %i0 %hs %hd %l %q %hp Hsrc Hdst HF
  have hb := (snapCrash.child_inj (show NameOk go!"db" by decide) hp.2.2.2.1 hp.2.1).2
  subst bt
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [b]) (.own l) hs ∗
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own q) hd ∗
    runCellFreeB γf key r ρ ∗ Fm cur) (osAuMask ∖ ↑backend.tmpN) $$ [] [Hsrc Hdst Hu HF]
  rotate_left
  · iframe Hu HF
    isplitl [Hsrc]; · iExactEq Hsrc; rfl
    iExactEq Hdst; rfl
  iintro !> ⟨Hsrc, Hdst, Hu, HF⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc defrag_member_mask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases dataRepB_lend c eqD L g γd γf key WLb r ρ J hd q $$ [$Hdir $Hu $Hrep $Hdst]
    with ⟨Hnames, Hk, Hp, %R, %old, %nl, %hc, #Hlb, Hf, Ht, Hback⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ osAuMask ∖ ↑backend.tmpN ∖ ↑dataBN from LawfulSet.empty_subset)) with Hmask
  imodintro
  iframe Hnc
  isplitl [Hsrc Hnames]
  · isplitl [Hsrc]; · iExactEq Hsrc; rfl
    iExactEq Hnames; rfl
  isplit
  · iintro ⟨Hsrc, Hnames⟩
    imod Hmask with -
    icases dataRepB_restore c eqD L g γd γf key WLb r ρ J R old hd q
      $$ [$Hnames $Hk $Hp $Hf $Ht $Hback] with ⟨Hdst, Hu, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    isplitl [Hsrc]; · iExactEq Hsrc; rfl
    isplitl [Hdst]; · iExactEq Hdst; rfl
    iframe Hu HF
  iintro %o Hout
  imod Hmask with -
  rcases o with _ | ⟨x, s⟩
  · isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hout
    icases Hout with ⟨-, Hsrc, Hnames⟩
    icases dataRepB_restore c eqD L g γd γf key WLb r ρ J R old hd q
      $$ [$Hnames $Hk $Hp $Hf $Ht $Hback] with ⟨Hdst, -, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    isplitl [Hsrc Hdst]
    · isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      iframe Hsrc Hdst
    iintro %ho; cases ho
  imod bornDefrag_move c img eqD L g γd γf key WLb r ρ B J R old cur b hs hd x s nl l q D gd qo Fm Qm
    hpure.2.1 hc.1 $$ [$Hhand $Hwriter $Hcell $Hmove $Hk $Hp $Hlb $Hf $Ht $Hback $HF $Hout]
    with ⟨Hrep, Hout, HQ, Hr⟩
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  isplitl [Hout]; · iExactEq Hout; rfl
  iintro -
  iframe HQ Hr

/-- Pin the directory before lending the path claim. The mask still
contains the shared filesystem invariant while the server cell is open. -/
theorem bornDefrag_directory (E : CoPset) (hE : (↑osShN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗
      bPathQ B.db (config.backendPathOf c.dd) (1 : Qp).half J ={E}=∗
      bPathQ B.db (config.backendPathOf c.dd) (1 : Qp).half J ∗ □ runCellDirB c L g J := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hs, Hpath⟩
  iunfold dataStoreB at Hs
  icases Hs with ⟨-, %hpure, #Hhand, -⟩
  obtain ⟨cf, hfs⟩ := hpure.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = Sf := cf.has.sem_eq.symm.trans Hf.sem_eq
    have hh := cf.ne
    rw [hS] at hh
    exact hh
  iunfold dataHandB at Hhand
  icases Hhand with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨-, -, -, %R, %M0, #HpR, -, #Hsh, -⟩
  isimp only [bPathQ, onFs_eq, nameAtFQJ] at Hpath
  icases Hpath with ⟨%i, Hi, %R', %d, %b, %dq, %qc, %h, %hp, #Hos, #Hsh', Hpd, Hcp, Hnm⟩
  have he : child (config.snapDirOf c.dd) go!"db" = child d b := hp.1
  obtain ⟨rfl, rfl⟩ := snapCrash.child_inj hp.2.1 (by decide) he.symm
  imod osPathS_persist (L := atCtxD L) R' (config.snapDirOf c.dd) dq J $$ Hpd with #Hp
  imod osSharedInv_roots (L := atCtxD L) R E hE $$ Hsh with #HR
  imod osSharedInv_roots (L := atCtxD L) R' E hE $$ Hsh' with #HR'
  icases osRoots_agree (L := atCtxD L) R R' $$ HR HR' with %heR
  subst R'
  imod osSharedInv_rootsOk (L := atCtxD L) (E := E) R hE $$ Hsh with %hok
  imodintro
  isplitl [Hcp Hnm Hi]
  · isimp only [bPathQ, onFs_eq, nameAtFQJ]
    iexists i
    iframe Hi
    iexists R, config.snapDirOf c.dd, go!"db", DFrac.discard, qc, h
    iframe Hos Hsh Hp Hcp Hnm
    ipureintro; exact hp
  iintro !>
  iunfold runCellDirB
  iexists R
  iframe HpR HR Hp
  ipureintro; exact hok

/-- The defrag hook for a selected, installed writer. Each invocation
gets the member's current inode when the rename actually takes place. -/
theorem bornDefrag_hook (hns : B.db.ns = dbNs (config.backendPathOf c.dd))
    (E : CoPset) (hE : (↑osShN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗
      runWriterB c L γf g.γb r B (some ρ) ∗ runMoveCellB L r.1 r.2.1 B ∗
      bPathQ B.db (config.backendPathOf c.dd) (1 : Qp).half J ={E}=∗
      bPathQ B.db (config.backendPathOf c.dd) (1 : Qp).half J ∗
      dfHookK B (config.backendPathOf c.dd) J (runCellFreeB γf key r ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hs, #Hwriter, #Hcell, Hpath⟩
  imod bornDefrag_directory c img eqD L g γd γf key WLb B J E hE $$ [$Hs $Hpath] with ⟨Hpath, #Hdir⟩
  imodintro; iframe Hpath
  iunfold dfHookK
  iexists (runCellLoanB γf key r ρ B J)
  isplitl
  · iintro %src %D %gd %qo %Fm %Qm #Hmove Hu
    iapply bornDefrag_rename c img eqD L g γd γf key WLb r ρ B J src D gd qo Fm Qm
      $$ [$Hs $Hdir $Hwriter $Hcell $Hmove $Hu]
  iapply bornDefrag_sync c img eqD L g γd γf key WLb r ρ B J hns $$ [$Hs $Hdir]

/-- Server-cell conversion of the path and permit at the lend mask.
The temporary-file ticket is independent and remains with the caller. -/
theorem bornDefrag_pathC
    (hns : B.db.ns = dbNs (config.backendPathOf c.dd))
    (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    let md : BMode .hasLC GF := .crash r.2.1 KB IC Out gic gout r.1 (gqOf r.1) rfl hKBt
    dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗
      runWriterB c L γf g.γb r B (some ρ) ∗ runMoveCellB L r.1 r.2.1 B ∗
      runCellFreeB γf key r ρ ∗ bPathQ B.db (config.backendPathOf c.dd) (1 : Qp).half J ={⊤ ∖ ↑srvDfN}=∗
      dfPathC B md (config.backendPathOf c.dd) J (runCellFreeB γf key r ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro md
  have hm : (↑osShN : CoPset) ⊆ ⊤ ∖ ↑srvDfN := by
    have hd : (↑osShN : CoPset) ## ↑srvDfN := by
      unfold osShN srvDfN; exact ndot_ne_disjoint nroot (by decide)
    intro q hq
    exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hd q ⟨hq, hn⟩⟩
  iintro ⟨#Hs, #Hwriter, #Hcell, Hu, Hpath⟩
  imod bornDefrag_hook c img eqD L g γd γf key WLb r ρ B J hns _ hm
    $$ [$Hs $Hwriter $Hcell $Hpath] with ⟨Hpath, Hhook⟩
  iunfold dataStoreB at Hs
  icases Hs with ⟨-, %hpure, -⟩
  obtain ⟨cf, hfs⟩ := hpure.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = Sf := cf.has.sem_eq.symm.trans Hf.sem_eq
    have hh := cf.ne
    rw [hS] at hh
    exact hh
  imodintro
  isimp only [md, dfPathC, onFs_eq]
  iframe Hpath Hu Hhook

end hook
end Perennial.EtcdGrove.etcd_dist.Skel
