/- Lean-first. I-B, I-S. The running backend ticket bounds the store ceiling
by the applied index. A later saved snapshot is therefore still available.
The store records the take and retains its half of the durable name. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.LendRoots
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMBStore

@[expose] public section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section take
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors}
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
open Perennial.EtcdGrove.Robust (atCtxD)

private theorem floorExcludesTake [hG : HeapGS .hasLC GF] (γf γc : GName) (WLb : Nat → IProp GF) (u : Nat) (j : w64) (hj : u < uint.nat j) :
    floorCeilB (GF := GF) γf γc u ∗ rmLiveB γf WLb j ⊢ False := by
  unfold floorCeilB rmLiveB
  iintro ⟨⟨%f, Ha, -, %hf⟩, -, Hlb⟩
  icases floorAuth_lb_valid γf f (uint.nat j) $$ Ha Hlb with %hv
  exfalso; omega

/-- I-S. The ceiling bound rules out an old removal or take. Record this
take in the existing map and issue the snapshot directory its receipt. -/
private theorem markTaken [hG : HeapGS .hasLC GF] (g : DataGB) (γf γc : GName) (WLb : Nat → IProp GF) (u : Nat) (j : w64)
    (hg : gnAtB g γf) (hj : u < uint.nat j) (D : Data) :
    takeRowB (GF := GF) g γf WLb none ∗ floorCeilB γf γc u ⊢ |==>
      (takeRowB g γf WLb (some j) ∗ floorCeilB γf γc u ∗ ghostMapElem g.γT j DFrac.discard D ∗ □ rmTB γf WLb j) := by
  unfold takeRowB
  iintro ⟨⟨%T, Ha, #Hrow⟩, Hfr⟩
  cases hl : T.lookup j with
  | some v =>
    have hj' : T !! j ≠ none := by simp [hl]
    icases Hrow $$ %j %hj' with (%h | Hrm)
    · cases h
    iexfalso
    iapply floorExcludesTake γf γc WLb u j hj $$ [$Hfr $Hrm]
  | none =>
    imod ghost_map_insert_persist j D hl $$ Ha with ⟨Ha, #Hj⟩
    imodintro
    iframe Hfr Hj
    isplitl [Ha]
    · iexists T.insert j D
      iframe Ha
      iintro !> %k %hk
      by_cases he : k = j
      · subst he; ileft; ipureintro; rfl
      have hk' : T !! k ≠ none := by
        have h : (T.insert j D).lookup k = T.lookup k := GMap.lookup_insert_ne T D (Ne.symm he)
        show T.lookup k ≠ none
        rw [← h]; exact hk
      icases Hrow $$ %k %hk' with (%h | Hrm)
      · cases h
      iright; iexact Hrm
    · iintro !>
      iunfold rmTB; iright
      iexists g
      isplitr; · ipureintro; exact hg
      iunfold takenB; iexists D; iexact Hj

private theorem handlesMask : (↑dataHNB : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataBN_dataHNB q ⟨hn, hq⟩⟩

private theorem dirMask : (↑snapDirN : CoPset) ⊆ ((⊤ : CoPset) \ ↑dataBN) \ ↑dataHNB := by
  have h : (↑dataBN : CoPset) ## ↑snapDirN := by
    unfold dataBN snapDirN; exact ndot_ne_disjoint nroot (by decide)
  have h' : (↑dataHNB : CoPset) ## ↑snapDirN := by
    unfold dataHNB snapDirN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h q ⟨hn, hq⟩⟩, fun hn => h' q ⟨hn, hq⟩⟩
variable [G : GooseGlobalGS HasLC.hasLC GF]

private theorem fsNoErrOfL {cf : FsCtx GF} (_hcf : theFs GF = some cf) : FsNoErrAll := by
  have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
    cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
  have h1 := cf.ne
  rw [hS] at h1
  exact h1
private theorem shMask : (↑osShN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  have h2 : (↑dataBN : CoPset) ## ↑Fs.osShN := by unfold dataBN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h2 q ⟨hn, hq⟩⟩
/-- I-S, I-B. Take above the running ceiling, leaving the existing pin
and one half of the file name with the store's crash reader. -/
theorem bornTakeAtCeiling (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    [∀ j, Timeless (WLb j)] (g : DataGB) (u : Nat) (r : GName × Ino × Option Nat × GName)
    (j : w64) (hj : u < uint.nat j) (owner : Option GName := none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ £ 1 -∗ £ 1 -∗ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner) -∗ snapSaved c.γsd j -∗
      |NC={⊤}=> ∃ (D : Data) (js isrc : Ino),
        ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r false owner) ∗ imgPinB g j D ∗ ghostMapElem g.γT j DFrac.discard D ∗ □ img L j D ∗
        storage.snapHeldQ (snap.snapDBPath (config.snapDirOf c.dd) j) (1 : Qp).half js
          (fun i' => iprop(⌜i' = isrc⌝)) iprop(True) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hlc Hlc2 #Hs Hv #Hsv Hnc
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hsto, #Hhand, -⟩
  obtain ⟨hg, ⟨cx, hfs⟩, -⟩ := hsto
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hrep, Hclose⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [BornPh.inst] at Htr
  isimp only [dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  iunfold dataHandB at Hhand
  icases Hhand with ⟨#Hrest, #Hhi⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨-, -, -, %R0, %M0, #HpR0, -, #Hsh, -⟩
  ihave %eR := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst eR
  imod inv_acc handlesMask $$ Hhi with ⟨Hrb, HcloseH⟩
  imod lc_fupd_elim_later $$ Hlc Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨HrI, HrO, HrK, HrS⟩
  ihave ⟨HrS, #Hdir⟩ := Robust.dataReg_lookup g.γS (dirHB c img L γf WLb) (γk, γl, γh) $$ [HrS]
  · iframe HrS Hps
  imod snapDir_takeQ_mask _ dirMask (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) j
      iprop(takeRowB g γf WLb none ∗ floorCeilB γf γc u) iprop(True)
      (fun D => iprop(takeRowB g γf WLb (some j) ∗ floorCeilB γf γc u ∗ ghostMapElem g.γT j DFrac.discard D))
      $$ Hlc2 [] Hsv [Htr Hfr] [] [] Hnc with ⟨Hnc, %Dj, ⟨Htr, Hfr, #Hlit⟩, Hheld, #Himg⟩
  · iunfold snapDirInvB; iexists γk, γl, γh; iunfold dirHB at Hdir; iexact Hdir
  · iframe Htr Hfr
  · iintro ⟨Htr, Hfr⟩ Hrm
    icases takeRowB_none_live g γf WLb j hg $$ Htr Hrm with ⟨-, Hrm⟩
    iapply floorExcludesTake γf γc WLb u j hj $$ [$Hfr $Hrm]
  · iintro %D H -
    imod markTaken g γf γc WLb u j hg hj D $$ H with ⟨Htr, Hfr, #Hlit, #Hrm⟩
    imodintro; iframe Htr Hfr Hlit Hrm
  imod Robust.dataReg_add g.γI (imgHB img L) (j, Dj) $$ [HrI] with ⟨HrI, #Hpin⟩
  · iframe HrI; iunfold imgHB; iexact Himg
  imod HcloseH $$ [HrI HrO HrK HrS] with -
  · inext; iunfold dataHBB; iframe HrI HrO HrK HrS
  ihave #Hip : imgPinB (GF := GF) g j Dj $$ []
  · iunfold imgPinB; iright; iexact Hpin
  imod storage.snapHeld_lend _ _ _ $$ Hheld with ⟨%js', %isrc, Hcode, Hrec⟩
  haveI hne : FsNoErrAll := fsNoErrOfL hfs
  isimp only [onFs_eq] at Hrec
  icases Hrec with ⟨%Rs, %dr, %b, %h, %hp, #Hsi, #Hp, Hnm, #Hnc0, Hfile⟩
  obtain ⟨hpd, hb, hhb⟩ := hp
  rw [bootSnap.snapDBPath_child] at hpd
  obtain ⟨rfl, rfl⟩ := snapCrash.child_inj hb (snap.snapDBName_nameOk j) hpd.symm
  imod osSharedInv_roots (L := atCtxD L) Rs _ shMask $$ Hsi with #HRs
  imod osSharedInv_roots (L := atCtxD L) R _ shMask $$ Hsh with #HR
  icases osRoots_agree (L := atCtxD L) Rs R $$ HRs HR with %hR
  subst Rs
  ihave Hl : lendBB c L g R (some j) $$ [Hnm Hfile]
  · simp only [lendBB]
    iexists Dj, js', isrc, h
    iframe Hp Hnm Hnc0 Hfile Hip Hlit
    ipureintro; exact hhb
  imod ghostVar_update_halves (BornPh.running (some j) none u r false owner) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv' Hd Hl1 Hl2 Hpv Hrow Hn Hpf Htr Hcd Htd Hcm Hmr Hsc Hdbn Hpk Htok Htk Hc1 Hc2 Hc3 Hl Hfr Hroot] with -
  · inext
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.running (some j) none u r false owner)
    iframe Hv'
    isimp only [BornPh.inst, dataBodyB]
    iframe Htr Hsn Hfl
    isplitr
    · ipureintro; exact ⟨hpr.1, .inl hpr.2.1, (fun k h => by cases h; exact hj), hpr.2.2.2⟩
    iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
    have hren : d.ren = none := hpr.2.1
    isimp only [hren, runDbB, runLendB]
    isimp only [runDbB] at Hdbn
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hl Hfr Hroot
    ipureintro; exact hf
  imodintro
  iframe Hnc
  iexists Dj, js', isrc
  iframe Hv Hip Hlit Himg Hcode

/-- The stable directory identity for a live snapshot. No claim on the
database name or current file survives in this fact. -/
def bornSnapDir (L : GooseLocalGS GF) (dd : GoString) (J : Ino) : IProp GF :=
  iprop(∃ R : Roots, osSharedInv (L := atCtxD L) R ∗
    osPathS (L := atCtxD L) R (config.snapDirOf dd) DFrac.discard J)

/-- Extract the directory before handing the database path to the defrag cell. -/
theorem bornSnapDir_of_path (L : GooseLocalGS GF) (dd : GoString) (γB : BNames) (J : Ino) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    bPathQ γB.db (config.backendPathOf dd) srvRowShare J ={⊤}=∗
      bPathQ γB.db (config.backendPathOf dd) srvRowShare J ∗ □ bornSnapDir L dd J := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro Hpath
  cases hcf : theFs GF with
  | none =>
    isimp only [bPathQ, onFs_none hcf] at Hpath
    iexfalso; iexact Hpath
  | some cf =>
    haveI : FsNoErrAll := fsNoErrOfL hcf
    isimp only [bPathQ, onFs_eq, nameAtFQJ] at Hpath
    icases Hpath with ⟨%i, Hi, %R, %d, %b, %dq, %qc, %h, %hp, #Hos, #Hsh, Hpd, Hcp, Hnm⟩
    have he : child (config.snapDirOf dd) go!"db" = child d b := hp.1
    obtain ⟨rfl, rfl⟩ := snapCrash.child_inj hp.2.1 (by decide) he.symm
    imod osPathS_persist (L := atCtxD L) R (config.snapDirOf dd) dq J $$ Hpd with #Hp
    imodintro
    isplitl [Hcp Hnm Hi]
    · isimp only [bPathQ, onFs_eq, nameAtFQJ]
      iexists i
      iframe Hi
      iexists R, config.snapDirOf dd, go!"db", DFrac.discard, qc, h
      iframe Hos Hsh Hp Hcp Hnm
      ipureintro; exact hp
    iunfold bornSnapDir
    iintro !>
    iexists R
    iframe Hsh Hp

/-- At take, match the directory to the roots pinned by this member. -/
theorem bornTake_roots (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (g : DataGB) (J : Ino) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dataStoreB c img eqD L g γd γf WLb ∗
      □ bornSnapDir L c.dd J ={⊤}=∗
      ∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hs, #Hdir⟩
  iunfold dataStoreB at Hs
  icases Hs with ⟨-, %hsto, #Hhand, -⟩
  obtain ⟨-, ⟨cx, hfs⟩, -⟩ := hsto
  have hS : cx.S = (inferInstance : ExtSemantics fsExt) :=
    cx.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
  haveI hne : FsNoErrAll := by have hh := cx.ne; rw [hS] at hh; exact hh
  iunfold dataHandB at Hhand
  icases Hhand with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨-, -, -, %R, %M0, #HpR, -, #Hsh, -⟩
  iunfold bornSnapDir at Hdir
  icases Hdir with ⟨%R', #Hsh', #Hp⟩
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsh with #HR
  imod osSharedInv_roots (L := atCtxD L) R' ⊤ (by simp) $$ Hsh' with #HR'
  icases osRoots_agree (L := atCtxD L) R R' $$ HR HR' with %heR
  subst R'
  imod osSharedInv_rootsOk (L := atCtxD L) (E := ⊤) R (by simp) $$ Hsh with %hok
  imodintro
  iexists R
  iframe HpR HR Hp
  ipureintro; exact hok

/-- I-F. The existing backend path pins the actual directory. Return the
call permission and file claim intact for OpenSnapshotBackend. -/
theorem bornTake_directory (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (g : DataGB) (γB : BNames) (J : Ino) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    dataStoreB c img eqD L g γd γf WLb ∗
      bPathQ γB.db (config.backendPathOf c.dd) srvRowShare J ={⊤}=∗
      bPathQ γB.db (config.backendPathOf c.dd) srvRowShare J ∗
      ∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hs, Hpath⟩
  imod bornSnapDir_of_path L c.dd γB J $$ Hpath with ⟨Hpath, #Hdir⟩
  iframe Hpath
  iapply bornTake_roots c img eqD L γd γf WLb g J
  iframe Hs Hdir

/-- I-F. Both sides of a live rename are in the running member's durable
snapshot directory. Compare the pinned paths without opening any invariant. -/
theorem bornInstall_directory (c : DataNU) (L : GooseLocalGS GF) (R : Roots)
    (jd js J src : Ino) (hok : RootsOk R) (hd : (c.dd, jd) ∈ R) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    osRoots (L := atCtxD L) R ∗ osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J ∗
      osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard src ∗
      osSpineDur jd [go!"member", go!"snap"] js ⊢ ⌜J = js ∧ src = J⌝ := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#HR, #Hp, #Hs, #Hsp⟩
  ihave %he := osPathS_agree (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard DFrac.discard src J $$ Hs Hp
  have hcs : ∀ x ∈ [go!"member", go!"snap"], NameOk x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  ihave #Hpp : iprop(osPathS (L := atCtxD L) R (joinPath c.dd [go!"member", go!"snap"]) DFrac.discard J) $$ []
  · rw [← Robust.snapDirOf_joinPath_root hok hd]; iexact Hp
  ihave %hj := Robust.lendRoots_js_eq R R c.dd [go!"member", go!"snap"] DFrac.discard jd J js hok hd hcs
    $$ HR Hpp HR Hsp
  ipureintro; exact ⟨hj, he⟩

/-- I-S, I-B. The in-flight ticket keeps the old backend's handle and run pin,
the member receipt, the image and its pin, the directory path and the matching half of the store's new phase. -/
def bornTakenAt (logged : Bool) (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (i J : Ino) (j : w64) (D : Data) (owner : Option GName := none)
    (writer : GName → (GName × Ino × Option Nat × GName) → BNames → IProp GF :=
      fun γb r γB => runWriterB c L γf γb r γB owner) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (g : DataGB) (u : Nat) (r : GName × Ino × Option Nat × GName) (γB : BNames),
    ⌜gnAtB g γf ∧ r.2.1 = i ∧ u < uint.nat j⌝ ∗ dataStoreB c img eqD L g γd γf WLb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r logged owner) ∗
    bornMember c L γd ∗ writer g.γb r γB ∗ imgPinB g j D ∗ ghostMapElem g.γT j DFrac.discard D ∗ □ img L j D ∗ snapSaved c.γsd j ∗
    ∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
      osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J)

/-- I-S. At take the source is still present. The rename changes this same view. -/
abbrev bornTaken (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF) :=
  fun i J j D => iprop(∃ owner : Option GName, bornTakenAt false c img eqD L γd γf WLb i J j D owner)

/-- Live take before the server acquires its write lock. The open
backend's ticket identifies the run. Only the directory is pinned. -/
abbrev takePinned (L : GooseLocalGS GF) (S : SrvStore GF) (c0 : Nat) : Prop :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  ∀ (γB : BNames) (i J : Ino) (ai j : w64), uint.nat ai < uint.nat j → c0 < uint.nat j →
    ⊢ £ 1 -∗ £ 1 -∗ S.Tk γB i J ai -∗ snapSaved S.γsd j -∗ □ bornSnapDir L S.dd J -∗
      |NC={⊤}=> ∃ (Dj : Data) (js isrc : Ino), S.Tkn i J j Dj ∗ □ S.img j Dj ∗
        storage.snapHeldQ (snap.snapDBPath (config.snapDirOf S.dd) j) (1 : Qp).half js
          (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)

/-- Compatibility for callers still carrying the path. -/
theorem take_of_pinned (L : GooseLocalGS GF) (S : SrvStore GF) (c0 : Nat) (ht : takePinned L S c0) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    SrvStore.take.law S c0 := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro γB i J ai j haj hc
  iintro Hlc Hlc2 Htk #Hsv Hpath Hnc
  imod bornSnapDir_of_path L S.dd γB J $$ Hpath with ⟨Hpath, #Hdir⟩
  imod ht γB i J ai j haj hc $$ Hlc Hlc2 Htk Hsv Hdir Hnc with ⟨Hnc, Hpost⟩
  imodintro
  iframe Hnc Hpath Hpost

/-- I-S, I-B. Taking a later image changes the directory view, but does
not inspect the current writer. Pass its evidence through with the same
pin and owner, whether or not the worker has selected a timer. -/
theorem bornSrvStore_takeWith (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) [∀ j, Timeless (WLb L γf j)]
    (ic : Cluster → Prop) (c0 : Nat) {ι : Type} (owner : ι → Option GName)
    (writer : ι → GName → (GName × Ino × Option Nat × GName) → BNames → IProp GF) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    let taken := fun i J j D => iprop(∃ x : ι,
      bornTakenAt false c img eqD L γd γf (WLb L γf) i J j D (owner x) (writer x))
    takePinned L { bornSrvStore c img eqD WLb L γd γf (img L) taken ic with
      Tk := fun γB i _ a => iprop((∃ (x : ι) (g : DataGB) (u : Nat) (r : GName × Ino × Option Nat × GName),
        ⌜gnAtB g γf ∧ r.2.1 = i ∧ u ≤ uint.nat a⌝ ∗ dataStoreB c img eqD L g γd γf (WLb L γf) ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false (owner x)) ∗
        writer x g.γb r γB) ∗ bornMember c L γd) } c0 := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro taken γB i J ai j haj _
  simp only [bornSrvStore, taken]
  iintro Hlc Hlc2 Htk #Hsv #Hpin Hnc
  icases Htk with ⟨⟨%x, Htk⟩, #Hmem⟩
  icases Htk with ⟨%g, %u, %r, %hx, #Hs, Hv, Hrun⟩
  have hj := Nat.lt_of_le_of_lt hx.2.2 haj
  imod bornTake_roots c img eqD L γd γf (WLb L γf) g J $$ [$Hs $Hpin] with Hdir
  imod bornTakeAtCeiling c img eqD L γd γf (WLb L γf) g u r j hj (owner x) $$ Hlc Hlc2 Hs Hv Hsv Hnc
    with ⟨Hnc, %D, %js, %isrc, Hv, #Hip, #Hlit, #Himg, Hsrc⟩
  imodintro
  iframe Hnc
  iexists D, js, isrc
  iframe Himg Hsrc
  iexists x
  iunfold bornTakenAt
  iexists g, u, r, γB
  iframe Hs Hv Hmem Hrun Hip Hlit Himg Hsv Hdir
  ipureintro; exact ⟨hx.1, hx.2.1, hj⟩

/-- I-S, I-B. The live take at the store used by the running server. -/
theorem bornSrvStore_take (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) [∀ j, Timeless (WLb L γf j)]
    (ic : Cluster → Prop) (c0 : Nat) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    SrvStore.take.law (bornSrvStore c img eqD WLb L γd γf (img L)
      (bornTaken c img eqD L γd γf (WLb L γf)) ic) c0 :=
  take_of_pinned L _ c0 (bornSrvStore_takeWith c img eqD WLb L γd γf ic c0 (id : Option GName → Option GName)
    (fun owner γb r γB => runWriterB c L γf γb r γB owner))

end take
end Skel
end etcd_dist
end EtcdGrove
end Perennial
