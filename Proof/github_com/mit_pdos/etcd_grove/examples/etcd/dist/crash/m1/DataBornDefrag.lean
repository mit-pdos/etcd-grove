/- Defragmentation between the database rename and the parent directory sync. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornExchange

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

section mode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open Perennial.EtcdGrove.Robust (atCtxD)

/-- The linear part of the member row between rename and sync. Keep the
directory history and the writer handle separate. In particular no
non-timeless commit invariant is placed in this row. -/
def runDefragB (L : GooseLocalGS GF) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(runSwapIdB r.1 (runNamesB γB) ∗ runMovedPinB g r ρ γB.db.ino cur ∗ dghostVar γB.opn (DFrac.own qo) false ∗
    genCur γB.db qg none ∗ swpGen γB.db qs Dc gd true ∗ dbFileDurCI old Dc)

instance runDefragB_timeless (L : GooseLocalGS GF) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    Timeless (runDefragB L g r γB ρ old cur Dc gd qo qg qs) := by
  unfold runDefragB genCur
  infer_instance

/-- After reading the registry, keep the exact writer together with its
shares. This is consumed outside the registry invariant, as runCrashB is
for the settled file. -/
def runDefragCrashB (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) : IProp GF :=
  iprop(∃ B : BNames, runWriterB c L γf g.γb r B (some ρ) ∗ runDefragB L g r B ρ old cur Dc gd qo qg qs)

/-- Read the writer registered when the opener first lent its share.
The registry uses the opening ticket and the retirement name. Agreement
on all four names transports the linear shares to that writer, without
assuming that two backend records with one common field are equal. -/
theorem runDefragB_lookup (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ runDefragB L g r γB ρ old cur Dc gd qo qg qs ⊢
      Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗
      runDefragCrashB c L γf g r ρ old cur Dc gd qo qg qs := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDefragCrashB runDefragB runMovedPinB
  iintro ⟨Hk, #Hid, ⟨#Hp, Hi, Hl, Ht⟩, Ho, Hg, Hs, Hold⟩
  ihave ⟨Hk, #Hrun⟩ := Robust.dataReg_lookup g.γK (runSlotB c L γf g.γb) (r, some (ρ, γB.db.ino))
    $$ [$Hk $Hp]
  isimp only [runSlotB] at Hrun
  icases Hrun with ⟨%B, %hi, #Hid', -, #Hw⟩
  ihave %ha := runSwapIdB_agree r.1 (runNamesB γB) (runNamesB B) $$ [$Hid $Hid']
  simp only [runNamesB, Prod.mk.injEq] at ha
  iframe Hk
  iexists B
  iframe Hw Hid' Hl Ht Hold
  unfold genCur swpGen
  rw [← hi, ← ha.2.1, ← ha.2.2.1, ← ha.2.2.2]
  iframe Hp Hi Ho Hg Hs

/-- The registry read uses the same credit as the settled path. Close
dataHNB before spending the separate commit credit in runDefragB_file. -/
theorem runDefragB_read (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp)
    (img : GooseLocalGS GF → w64 → Data → IProp GF) (WLb : Nat → IProp GF) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    £ 1 ∗ dataHandB c img L γf WLb g ∗ runDefragB L g r γB ρ old cur Dc gd qo qg qs ⊢
      |={⊤}=> runDefragCrashB c L γf g r ρ old cur Dc gd qo qg qs := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold dataHandB
  iintro ⟨Hlc, ⟨-, #Hinv⟩, Hrow⟩
  iinv Hinv with Hreg Hclose
  imod lc_fupd_elim_later $$ Hlc Hreg with Hreg
  iunfold dataHBB at Hreg
  icases Hreg with ⟨HI, HO, Hk, HS⟩
  icases runDefragB_lookup c L γf g r γB ρ old cur Dc gd qo qg qs $$ [$Hk $Hrow]
    with ⟨Hk, Hread⟩
  imod Hclose $$ [HI HO Hk HS] with -
  · inext; iunfold dataHBB; iframe HI HO Hk HS
  imodintro; iexact Hread

/-- On a crash during the rename, the writer still belongs to the same
closed swap. The live generation and stopped cases are ruled out by
separate shares. Only the closed swap supplies the new file at exactly
the old file's data. The caller keeps the old file until directory sync. -/
theorem runDefragB_crash (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    £ 1 ∗ crashed (hC := (atCtxD L).goose_crashGS) ∗
      runWriterB c L γf g.γb r γB (some ρ) ∗ runMovedPinB g r ρ γB.db.ino cur ∗
      dghostVar γB.opn (DFrac.own qo) false ∗ genCur γB.db qg none ∗ swpGen γB.db qs Dc gd true ⊢
      |={⊤}=> ∃ Dl : Data, kbStageB c r.2.2.2 g.γb r.2.2.1 Dl Dc ∗ dbFileDurCI cur Dc := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  simp only [runWriterB, runMovedPinB]
  iintro ⟨Hlc, #Hcr, ⟨%P, %W, %Pk, %Pkh, %A, %Pr, %IC, %Hk, %gic, %gout, -, #Hinv⟩,
    ⟨-, Hi, Hl, Htok⟩, Hopn, Hgen, Hsw⟩
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose
  imod lc_fupd_elim_later $$ Hlc Hb with Hb
  icases Hb with (Hb | ⟨-, Ht⟩)
  rotate_left
  · iexfalso
    iapply token_exclusive r.1 $$ Htok Ht
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%D, %Dl, %i, -, Hk, -⟩ | Hswap | ⟨#Hstp, -⟩)
  · icases dbCrashKeep_split γB.db i Dl D $$ Hk with ⟨%gd', Hgen', -⟩
    ihave %he := genCur_agree γB.db _ _ _ _ $$ [$Hgen $Hgen']
    exact absurd he (by simp)
  rotate_right
  · unfold bStopped
    icombine Hopn Hstp gives %h
    exact absurd h.2 (by decide)
  iunfold cmtSwapL at Hswap
  icases Hswap with ⟨-, -, %D, %Dl, %i, %gd', Hi', Hrec, HK, -⟩
  iunfold inoCur at Hi'
  ihave %he := ghostVar_agree γB.db.ino _ _ _ _ $$ Hi Hi'
  subst i
  iunfold swpGen at Hsw
  icases Hrec with (⟨Hs, -⟩ | ⟨Hs, Hfile⟩)
  · iunfold swpGen at Hs
    ihave %he := ghostVar_agree γB.db.swp _ _ _ _ $$ Hsw Hs
    exact absurd he (by simp)
  iunfold swpGen at Hs
  ihave %hd := ghostVar_agree γB.db.swp _ _ _ _ $$ Hsw Hs
  have he : Dc = D := congrArg Prod.fst hd
  subst D
  icases HK with (#Hr | ⟨-, HK⟩)
  · iunfold srvLive at Hl
    iunfold srvRetired at Hr
    ihave %he := dghostVar_agree ρ false _ true _ $$ Hl Hr
    exact absurd he (by decide)
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  imodintro
  iexists Dl
  iframe HK Hfile

/-- Keep the exact copied image available on both sides of the rename.
Only the new file needs the commit invariant, after the registry closes. -/
theorem runDefragB_closed (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName)
    (old cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    runDefragCrashB c L γf g r ρ old cur Dc gd qo qg qs ⊢
      dbFileDurCI old Dc ∗
        (£ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
          ∃ Dl : Data, kbStageB c r.2.2.2 g.γb r.2.2.1 Dl Dc ∗ dbFileDurCI cur Dc) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runDefragCrashB
  iintro ⟨%B, #Hw, Hrow⟩
  iunfold runDefragB at Hrow
  icases Hrow with ⟨-, Hpin, Ho, Hg, Hs, Hold⟩
  iframe Hold
  iintro Hlc #Hcr
  iapply runDefragB_crash c L γf g r B ρ cur Dc gd qo qg qs $$ [$Hlc $Hcr $Hw $Hpin $Ho $Hg $Hs]

/-- The inputs to dataRunB for a defrag in flight. Return the registry
immediately and leave the choice of inode to runB_crash's joint cut. -/
theorem runDefragB_crashRow (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (J old cur : Ino) (x : Nat) (e : Fs.LogEntry) (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ Robust.dataRenName J old cur x e ∗
      runDefragB L g r γB ρ old cur Dc gd qo qg qs ⊢
      Robust.dataReg g.γK (runSlotB c L γf g.γb) ∗ ∃ (hs : NamesH) (nl : Nat),
        ⌜CrashLeaves hs J go!"db" (durOldNew old cur) nl ∧ hs.cur !! go!"db" = some (.file cur)⌝ ∗
        osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        commitLbOr L nl ∗ runFilesB L old cur (kbStageB c r.2.2.2 g.γb r.2.2.1) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold Robust.dataRenName
  iintro ⟨Hk, ⟨-, %h, Hn, #Hboth, %h0, %cd, %hc, -⟩, Hrow⟩
  icases runDefragB_lookup c L γf g r γB ρ old cur Dc gd qo qg qs $$ [$Hk $Hrow] with ⟨Hk, Hread⟩
  iunfold nameCrash at Hboth
  icases Hboth with ⟨%nl, #Hlb, %hleaves⟩
  iframe Hk
  iexists h, nl
  iframe Hn
  isplitr
  · ipureintro; exact ⟨hleaves, by rw [hc.1]; exact hc.2.1⟩
  isplitr
  · iunfold commitLbOr; iright; iexact Hlb
  iunfold runFilesB
  iright
  iexists Dc
  iapply runDefragB_closed c L γf g r ρ old cur Dc gd qo qg qs $$ Hread

/-- Use the same durable image regardless of the directory entry that
survives. Only the surviving inode is consumed from crashRest. -/
theorem runDefragB_file (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (J old cur : Ino) (c : DataNU) (γf : GName) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (ρ : GName)
    (Dc : Data) (gd : Gen) (qo qg qs : Qp)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    £ 1 ∗ crashed (hC := (atCtxD L).goose_crashGS) ∗
      runDefragCrashB c L γf g r ρ old cur Dc gd qo qg qs ⊢
      |={⊤}=> ∃ Dl : Data, kbStageB c r.2.2.2 g.γb r.2.2.1 Dl Dc ∗
        ∀ (i : Ino) (Dx : List Ino), ⌜i = old ∨ i = cur⌝ -∗
          ⌜V'.now.entry J go!"db" = some (.file i)⌝ -∗ ⌜i ∉ Dx⌝ -∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
          bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i Dc ∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i :: Dx) tt V' := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  have hfs := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro ⟨Hlc, #Hcr, Hrow⟩
  icases runDefragB_closed c L γf g r ρ old cur Dc gd qo qg qs $$ Hrow with ⟨Hold, Hnew⟩
  imod Hnew $$ Hlc Hcr with ⟨%Dl, HK, Hcur⟩
  imodintro
  iexists Dl
  iframe HK
  iintro %i %Dx %hn %he %hi Hr
  ihave Hfile : dbFileDurCI i Dc $$ [Hold Hcur]
  · rcases hn with rfl | rfl
    · iexact Hold
    · iexact Hcur
  isimp only [dbFileDurCI, backend.onFs_some hfs] at Hfile
  imodintro
  iapply bbolt.fileHoldsMDurCI_crash Q (atCtxD L) (atCtxD L') Dx tt V' i hi ⟨J, go!"db", he⟩ Dc $$ Hr Hfile

/-- Resolve the member's directory claim against the actual crashed
tree. The caller only needs the usual separation of previously consumed
inodes from the database entry. The tree determines which file to read. -/
theorem runDefragB_recover (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (R : Roots) (J old cur : Ino) (x : Nat) (e : Fs.LogEntry)
    (c : DataNU) (γf : GName) (g : DataGB) (r : GName × Ino × Option Nat × GName)
    (ρ : GName) (Dc : Data) (gd : Gen) (qo qg qs : Qp)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (Dx : List Ino) (hDx : ∀ i ∈ Dx, V'.now.entry J go!"db" ≠ some (.file i)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    £ 1 ∗ crashed (hC := (atCtxD L).goose_crashGS) ∗ osSharedInv (L := atCtxD L) R ∗
      Robust.dataRenName J old cur x e ∗ runDefragCrashB c L γf g r ρ old cur Dc gd qo qg qs ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ⊢
      |={⊤}=> ∃ (i : Ino) (Dl : Data),
        ⌜V'.now.entry J go!"db" = some (.file i) ∧ (i = old ∨ i = cur)⌝ ∗
        kbStageB c r.2.2.2 g.γb r.2.2.1 Dl Dc ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i Dc ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i :: Dx) tt V' := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold Robust.dataRenName
  iintro ⟨Hlc, #Hcr, #Hsi, ⟨-, %h, Hn, #Hboth, -⟩, Hrow, Hr⟩
  imod nameCrash_crash Q (atCtxD L) (atCtxD L') Dx tt V' R J go!"db" (DFrac.own (1 : Qp).half) h
    (durOldNew old cur) ⊤ (by simp) $$ Hsi Hr Hn Hboth with ⟨%hv, Hr, -⟩
  obtain ⟨i, he, hi⟩ : ∃ i, V'.now.entry J go!"db" = some (.file i) ∧ (i = old ∨ i = cur) := by
    rcases hv with h | h
    · exact ⟨old, h, .inl rfl⟩
    · exact ⟨cur, h, .inr rfl⟩
  have hfree : i ∉ Dx := fun hm => hDx i hm he
  imod runDefragB_file Q L L' tt V' J old cur c γf g r ρ Dc gd qo qg qs hQ nec
    $$ [$Hlc $Hcr $Hrow] with ⟨%Dl, HK, Hfile⟩
  imod Hfile $$ %i %Dx %hi %he %hfree Hr with ⟨Hf, Hr⟩
  imodintro
  iexists i, Dl
  iframe HK Hf Hr
  ipureintro; exact ⟨he, hi⟩

/-- At sync the claim lent by code and the member's half have the same
history. Its durability proof retires the old alternative. The next
defrag or snapshot receives the ordinary running row at the original r. -/
private theorem runDefragB_syncName (L : GooseLocalGS GF) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (J old cur : Ino) (x : Nat) (e : Fs.LogEntry) (h : NamesH) (q : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    Robust.dataRenName J old cur x e ∗ osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own q) h ∗
      nameCrash h J go!"db" (durNamed cur) ∗ runSwapIdB r.1 (runNamesB γB) ∗
      runMovedPinB g r ρ γB.db.ino cur ⊢
      Robust.dataDbName J cur ∗ osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own q) h ∗
      runFileB g r.2.1 r.1 cur r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold Robust.dataRenName Robust.dataDbName
  iintro ⟨⟨%hfs, %hn, Hn, -⟩, Hq, #Hdur, #Hid, Hpin⟩
  icases osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ hn h $$ Hn Hq with %he
  subst hn
  iframe Hq
  isplitl [Hn]
  · isplitr; · ipureintro; exact hfs
    iexists h; iframe Hn Hdur
  ihave #Hino := runSwapIdB_ino r.1 γB $$ Hid
  iapply runFileB_moved g r ρ γB.db.ino cur L $$ [$Hino $Hpin]

/-- The rename may start at any temporary name. Only the destination
half belongs to the member. Keep the log result for code and the two
possible entries for the crash proof. -/
theorem runDefragB_rename (L : GooseLocalGS GF) (J old cur : Ino)
    (b : GoString) (hs hd : NamesH) (x s : Nat) (l1 l2 : Qp)
    (hfs : ∃ c, theFs GF = some c) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    let e := renFileEnt J b J go!"db" cur hd s
    nameCrash hd J go!"db" (durNamed old) ∗
      renFileOut J J cur (.only [b]) (.only [go!"db"]) b go!"db" hs hd
        (.own l1) (.own (l2 + (1 : Qp).half)) (some (x, s)) ⊢
      renFileOut J J cur (.only [b]) (.only [go!"db"]) b go!"db" hs hd
        (.own l1) (.own l2) (some (x, s)) ∗ Robust.dataRenName (GF := GF) J old cur x e := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro e
  have hw : e.op.Writes J go!"db" := by
    unfold e renFileEnt
    exact Or.inl (by simp [Fs.MetaOp.slots])
  have hc : (<[go!"db" := Fs.Node.file cur]> hd.cur) !! go!"db" = some (Fs.Node.file cur) :=
    GMap.lookup_insert _ _ _
  simp only [renFileOut, Fs.logOut, Fs.claimOut]
  iintro ⟨#Hdb, Hlog, Hsrc, Hdst⟩
  ihave #Hnew := nameCrash_rename (hd := hd) (i0 := old) (x := x) hw hc $$ Hdb
  icases (osNames_frac (L := atCtxD L) J (.only [go!"db"]) l2 (1 : Qp).half _).1
    $$ Hdst with ⟨Hdst, Hhalf⟩
  iframe Hlog Hsrc Hdst
  iunfold Robust.dataRenName
  isplitr; · ipureintro; exact hfs
  iexists _
  iframe Hhalf Hnew
  iexists hd, _
  iframe Hdb
  ipureintro; exact ⟨rfl, hc, hw⟩

/-- Code can lend the shares returned by swap_renameK unchanged.
The sync discharges the loan before swap_reopenK needs them again.
Use nameAtFQJ_syncLaw to obtain the durable claim at this very history. -/
theorem runDefragB_sync (L : GooseLocalGS GF) (g : DataGB)
    (r : GName × Ino × Option Nat × GName) (γB : BNames) (ρ : GName)
    (J old cur : Ino) (x : Nat) (e : Fs.LogEntry) (d : GoString) (q : Qp)
    (Dc : Data) (gd : Gen) (qo qg qs : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    nameAtFQJD (child d go!"db") q cur J ∗ Robust.dataRenName J old cur x e ∗
      runDefragB L g r γB ρ old cur Dc gd qo qg qs ⊢
      nameAtFQJ (child d go!"db") q cur J ∗ dghostVar γB.opn (DFrac.own qo) false ∗
      genCur γB.db qg none ∗ swpGen γB.db qs Dc gd true ∗ Robust.dataDbName J cur ∗
      runFileB g r.2.1 r.1 cur r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold nameAtFQJD nameAtFQJ runDefragB
  iintro ⟨⟨%R, %d', %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn, #Hdur⟩,
    Hren, #Hcell, Hpin, Hopn, Hg, Hs, -⟩
  have hb := (snapCrash.child_inj (show NameOk go!"db" by unfold NameOk; decide) hp.2.1 hp.1).2
  subst b
  icases runDefragB_syncName L g r γB ρ J old cur x e h q
    $$ [$Hren $Hn $Hdur $Hcell $Hpin] with ⟨Hdb, Hn, Hfile, Htok⟩
  iframe Hopn Hg Hs Hdb Hfile Htok
  iexists R, d', go!"db", dq, qc, h
  iframe Hinv Hsh Hp Hcp Hn
  ipureintro; exact hp

end mode
end Skel
end etcd_dist
end EtcdGrove
end Perennial
