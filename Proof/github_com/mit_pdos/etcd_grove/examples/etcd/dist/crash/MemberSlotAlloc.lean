/- Lean-first (no Rocq counterpart).

# The keep slot's allocation at a member's boot (P4-4, `notes/etcd-crash-t7.md` § "P4-4")

What P4's boot does before it calls `NewServer` by the crash-aware law (`NewServer.crashAware_dist.law`):

* `wal_bootResLeftD_splitK` (B4 S3): the WAL's slot over a first start's leftovers `wal.bootResLeftD` is the law's
  `wal.bootResLeftK` and the WAL area's keep
  `srvWalKeep h` (at some open-WAL witness `h` over the fresh area: `srvKeepAt`'s `.first` phases constrain only
  `h.dir`; the callee re-picks `h` when it moves the phase);
* `srvKeepFirst_alloc`: a first start's slot, allocated at `.first false false false` from the WAL's fresh slot,
  raft's initial state and vacancy (armed: `nodeVacant_arm`, the vacancy for the law, the crash token for the slot)
  and the snapshot directory's empty map (`memberSlice`'s rows), with the slot's crash token for the crash handler;
* `srvKeepRestart_alloc` (P4-5; P4-6: what the image gives directly): a restart's slot at `.restart false false`
  (raft's state and the vacancy's crash token, the snapshot keep).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberLessor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnK
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KeepSlotRows
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart
public import Proof.go_etcd_io.raft.v3.InvNodeRule
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftS
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.NamedRaise

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `touchLeft`'s name shape, at the claim's current entries. -/
theorem touchLeft_touchP (h : Fs.NamesH) :
    touchLeft (GF := GF) h ⊢ touchLeft h ∗ ⌜touchP (fun b => h.cur !! b)⌝ := by
  unfold touchLeft
  iintro (%h0 | ⟨%i, %hi, Ht⟩)
  · isplitl
    · ileft; ipureintro; exact h0
    ipureintro; exact .inl h0
  · isplitl [Ht]
    · iright; iexists i; iframe Ht; ipureintro; exact hi
    ipureintro; exact .inr ⟨i, hi⟩

/-- `snapLeft0`'s name shape (its pure parts), kept. -/
theorem snapLeft_pure (js : Fs.Ino) (hs : Fs.NamesH)
    (blank : Bool) :
    snapLeft0 (GF := GF) js hs blank ⊢ snapLeft0 js hs blank ∗
      ⌜namesIn hs [go!".touch", go!"db"] ∧ touchP (fun b => hs.cur !! b) ∧
        (hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
        ∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
          hs.valAfter js K b ≠ some (.dir J')⌝ := by
  unfold snapLeft0
  iintro ⟨%hn, Ht, Hdb, %hnd⟩
  icases touchLeft_touchP hs $$ Ht with ⟨Ht, %ht⟩
  icases Hdb with (%h0 | ⟨%i, %hi, Hdl⟩)
  · isplitl [Ht]
    · iframe Ht; isplitr
      · ipureintro; exact hn
      isplitr
      · ileft; ipureintro; exact h0
      ipureintro; exact hnd
    ipureintro; exact ⟨hn, ht, .inl h0, hnd⟩
  · isplitl [Ht Hdl]
    · iframe Ht; isplitr
      · ipureintro; exact hn
      isplitl [Hdl]
      · iright; iexists i; iframe Hdl; ipureintro; exact hi
      ipureintro; exact hnd
    ipureintro; exact ⟨hn, ht, .inr ⟨i, hi⟩, hnd⟩

/-- (B4 S14) **`snapLeft0` split into the callee's `snapLeftK` and `db`'s file** (for the slot's `db` row). -/
theorem snapLeft_splitDb (js : Fs.Ino) (hs : Fs.NamesH) (blank : Bool) :
    snapLeft0 (GF := GF) js hs blank ⊢ snapLeftK js hs ∗
      (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dbLeftK i blank) := by
  unfold snapLeft0 snapLeftK
  iintro ⟨%hn, Ht, Hdb, %hnd⟩
  icases Hdb with (%h0 | ⟨%i, %hi, Hd⟩)
  · iframe Ht
    isplitr
    · ipureintro; exact ⟨hn, .inl h0, hnd⟩
    ileft; ipureintro; exact h0
  · isplitl [Ht]
    · iframe Ht; ipureintro; exact ⟨hn, .inr ⟨i, hi⟩, hnd⟩
    iright; iexists i; iframe Hd; ipureintro; exact hi

/-- (B4 S10, `notes/etcd-crash-b4.md` §10.1) **The settled data directory's leftovers, split between the callee and
the keep slot**: the callee's side (`dataLeftK`: half of each nested claim, the files) and the slot's (the other
halves, `dataSubClaims`), whose histories are in the crash-stable shape at the bound `0` (`dataLeftH`): settled claims
leave their current names at every crash, and those are `dataLeft`'s. -/
theorem dataLeft0_splitK (jd : Fs.Ino) (hd : Fs.NamesH)
    (blank : Bool) (γc γo γk : GName) (hsd : namesSettled jd hd) (E : CoPset) :
    -- (T4 rev. 3, G-F2, #84 7547214090) the row's half of the backend file's one-shot, into the `dbKeepF` arm
    dataLeft0 (GF := GF) hd blank ⊢ dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) -∗
      |={E}=> dataLeftK hd blank ∗
      ∃ (ms : DataSub) (D : bbolt.Data), ⌜dataLeftH jd (.whole hd) ms 0 blank⌝ ∗
        -- (hNS H7, G-S7c (a)) the snapshot claim, if any, has no logged entry (`memberLeft0`'s `hs.ents = []`)
        ⌜∀ (jm : Fs.Ino) (cm : DirCl) (js : Fs.Ino) (hs : Fs.NamesH), ms = some (jm, cm, some (js, hs)) → hs.ents = []⌝ ∗
        dataSubClaims (1 : Qp).half ms ∗
        dataDbRow false ms 0 blank D γc γo γk := by
  unfold dataLeft0 dataLeftK
  iintro ⟨%hn, Ht, Hm⟩ Hk
  icases touchLeft_touchP hd $$ Ht with ⟨Ht, %ht⟩
  icases Hm with (%hm0 | ⟨%jm, %hm, %hjm, Hn, Hml⟩)
  · -- `member` absent
    imodintro
    isplitl [Ht]
    · iframe Ht; isplitr
      · ipureintro; exact hn
      ileft; ipureintro; exact hm0
    iexists none, ∅
    isplitr
    · ipureintro
      intro K _
      have e1 : (DirCl.whole hd).val jd K = fun b => hd.cur !! b := funext (hsd K)
      unfold dataLeftP; rw [e1]
      exact ⟨hn, ht, .inl hm0⟩
    isplitr
    · ipureintro; intro _ _ _ _ hx; cases hx
    isplitr
    · unfold dataSubClaims; ipureintro; trivial
    simp only [dataDbRow]; ipureintro; trivial
  · icases osNames_halves jm _ hm $$ Hn with ⟨Hn1, Hn2⟩
    iunfold memberLeft0 at Hml
    icases Hml with ⟨%hn2, Ht2, Hs⟩
    icases touchLeft_touchP hm $$ Ht2 with ⟨Ht2, %ht2⟩
    icases Hs with (%hs0 | ⟨%js, %hs, %hjs, Hsn, Hsl⟩)
    · -- `snap` absent
      imodintro
      isplitl [Ht Hn1 Ht2]
      · iframe Ht; isplitr
        · ipureintro; exact hn
        iright; iexists jm, hm; iframe Hn1
        isplitr
        · ipureintro; exact hjm.1
        iunfold memberLeftK; iframe Ht2
        isplitr
        · ipureintro; exact hn2
        ileft; ipureintro; exact hs0
      iexists some (jm, .whole hm, none), ∅
      isplitr
      · ipureintro
        intro K _
        have e1 : (DirCl.whole hd).val jd K = fun b => hd.cur !! b := funext (hsd K)
        have e2 : (DirCl.whole hm).val jm K = fun b => hm.cur !! b := funext (hjm.2 K)
        unfold dataLeftP; rw [e1]
        refine ⟨hn, ht, .inr ⟨jm, .whole hm, none, rfl, hjm.1, ?_⟩⟩
        rw [e2]
        exact ⟨hn2, ht2, .inl hs0⟩
      isplitr
      · ipureintro; intro _ _ _ _ hx; cases hx
      isplitl [Hn2]
      · simp only [dataSubClaims]; unfold DirCl.own DirCl.claims; iapply BigSepL.bigSepL_singleton.2; iexact Hn2
      simp only [dataDbRow]; ipureintro; trivial
    · icases osNames_halves js _ hs $$ Hsn with ⟨Hs1, Hs2⟩
      icases snapLeft_pure js hs blank $$ Hsl with ⟨Hsl, %hsp⟩
      -- (B4 S14) `db`'s file into the slot's `db` row
      icases snapLeft_splitDb js hs blank $$ Hsl with ⟨Hsl, Hdb⟩
      imod dbKeepF_alloc (G := hG.goose_globalGS) hG.goose_localGS js hs blank hjs.2.1 E $$ Hdb with ⟨%Dd, Hrow⟩
      imodintro
      isplitl [Ht Hn1 Ht2 Hs1 Hsl]
      · iframe Ht; isplitr
        · ipureintro; exact hn
        iright; iexists jm, hm; iframe Hn1
        isplitr
        · ipureintro; exact hjm.1
        iunfold memberLeftK; iframe Ht2
        isplitr
        · ipureintro; exact hn2
        iright; iexists js, hs; iframe Hs1 Hsl
        ipureintro; exact hjs.1
      iexists some (jm, .whole hm, some (js, hs)), Dd
      isplitr
      · ipureintro
        intro K _
        have e1 : (DirCl.whole hd).val jd K = fun b => hd.cur !! b := funext (hsd K)
        have e2 : (DirCl.whole hm).val jm K = fun b => hm.cur !! b := funext (hjm.2 K)
        have e3 : ∀ b, hs.valAfter js K b = hs.cur !! b := hjs.2.1 K
        obtain ⟨hn3, ht3, hdb, hnd⟩ := hsp
        unfold dataLeftP; rw [e1]
        refine ⟨hn, ht, .inr ⟨jm, .whole hm, some (js, hs), rfl, hjm.1, ?_⟩⟩
        rw [e2]
        refine ⟨hn2, ht2, .inr ⟨js, hs, rfl, hjs.1, ?_, ?_, ?_, fun b J' hb => hnd b K J' hb⟩⟩
        · intro b hb; rw [e3] at hb; exact hn3 b hb
        · have e3' : hs.valAfter js K = fun b => hs.cur !! b := funext e3
          rw [e3']; exact ht3
        · rw [e3]; exact hdb
      isplitr
      · ipureintro; intro _ _ _ _ hx; cases hx; exact hjs.2.2
      isplitl [Hn2 Hs2]
      · simp only [dataSubClaims]
        isplitl [Hn2]
        · unfold DirCl.own DirCl.claims; iapply BigSepL.bigSepL_singleton.2; iexact Hn2
        · iexact Hs2
      simp only [dataDbRow]; ileft; iframe Hrow Hk
      ipureintro; left; intro xe hxe; rw [hjs.2.2] at hxe; cases hxe

/-- **The WAL's slot over a first start's settled leftovers, the slot's rows split out** (B4 S3, 2026-12-04; until
then `wal_bootResLeftD_splitK`, from the fresh areas `wal.bootRes`; B4 S10: from the settled `wal.bootResLeftD0`,
with the data row): `wal.bootResLeftD0 cfg` is the law's `wal.bootResLeftK cfg` (the same rows, the data directory at
the WAL area's instances with half of each claim, but the area's crash token) and the slot's rows: the area's keep
`srvWalKeep h` (`walInv` and `osSharedInv` out of the persistent `walAreaOk`, and the crash token), at an open-WAL
witness `h` over the area whose other names are arbitrary, the no-save row (`walNoSaveR h blank false γw`: `walNoSaveF0` at a state ghost `γw` allocated here, code's half out; hNS H7 (α)) and the data row
(`dataKeepF h dd blank`: the other halves, at the bound `0`), `blank` false in case (A), true in case (B) (B4 S17: the
row's WAL named, `walNamed`), false in case (C) (B4 S17: the row's unnamed arm, `walAreaUnnamedK`). -/
theorem wal_bootResLeftD_splitK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γc γo γk : GName) (E : CoPset)
    -- (hNS H7, G-C1) case (B)'s view raised to the named WAL (`WalFs.walDirIsI_raiseNamed`), at the WAL invariant
    (hE : ↑WalFs.walN ⊆ E) :
    -- (T4 rev. 3, G-F2) the row's half of the backend file's one-shot
    wal.bootResLeftD0 (GF := GF) cfg ⊢ dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ |={E}=>
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ a : WalA GF, wal.bootResLeftKA a cfg ∗
        ∃ (h : WalH GF) (blank : Bool), ⌜h.toWalA = a⌝ ∗ ⌜h.dir = srvWalDirOf cfg.DataDir' ∧ WalFs.InArea h.r h.dir go!"wal" ∧
          cleanAbsPath h.r ∧ h.Sio.path h.dir ∧ (h.r, h.jr) ∈ h.R⌝ ∗ srvWalKeep h ∗
          -- (hNS H7, (d)+F1 (α)) the WAL row at a fresh state ghost `γw`, code's half of it
          ∃ γw : GName, walNoSaveR h blank false γw ∗
            (∃ (i : Nat) (o : Option WalDur), ghostVar γw (1 : Qp).half (WalRowSt.own i o)) ∗
          -- (hNS H7, T4 rev. 4) the data row at a fresh state ghost `γdr`, code's half of it
          ∃ γdr : GName, dataKeepF h cfg.DataDir' blank false γc γo γk γdr ∗
            -- (G-S7c (a)) its snapshot claim written only at `.touch` (none logged)
            (∃ x : Fs.Ino × DirCl × DataSub × bbolt.Data, ⌜dataJsTouchOnly x⌝ ∗ ghostVar γdr (1 : Qp).half x) := by
  iintro Hb Hk Hnc
  iunfold wal.bootResLeftD0 at Hb
  icases Hb with ⟨%hw, Ha⟩
  iunfold memberAreasLeft0 at Ha
  icases Ha with ⟨%a, %har, (⟨Hf, #Hpo, Hd⟩ | ⟨Hf, Hd⟩ | ⟨Hf, Hd⟩)⟩
  · -- (A) the WAL area fresh
    iunfold walAreaFreshA at Hf
    icases Hf with ⟨%hf, #Hok, #Hdur, Hp, Hres, Hcp, Hut, Hct, Hab⟩
    iunfold dataAreaLeftA0 at Hd
    icases Hd with ⟨%jd, %nh, %hd, Hd⟩
    letI := a.ext; letI := a.semOk; letI := a.has
    icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn, Hdl⟩
    icases osNames_halves jd _ nh $$ Hdn with ⟨Hdn1, Hdn2⟩
    imod dataLeft0_splitK jd nh false γc γo γk hd.2.2.2.2 E $$ Hdl Hk with ⟨Hdl, %ms, %Dd, %hms, %hnil, Hms, Hrow⟩
    imod (ghostVar_alloc (GF := GF) ((jd, DirCl.whole nh, ms, Dd) : Fs.Ino × DirCl × DataSub × bbolt.Data))
      with ⟨%γdr, Hdr⟩
    icases (ghostVar_split_half (GF := GF) γdr 1 _).1 $$ Hdr with ⟨Hdr1, Hdr2⟩
    imod Fs.osCommitLb_zero (GF := GF) (L := hG.goose_localGS) with Hc0
    letI := a.W
    iunfold WalFs.walAbsent at Hab
    iunfold WalFs.walDirIs at Hab
    icases Hab with ⟨%M, %I, HM, HI, %hM⟩
    imod (ghostVar_alloc (GF := GF) (WalRowSt.own (WalFs.incOf I a.dir) none)) with ⟨%γw, Hw⟩
    icases (ghostVar_split_half (GF := GF) γw 1 _).1 $$ Hw with ⟨Hw1, Hw2⟩
    imodintro
    iframe Hnc
    iexists a
    iunfold wal.bootResLeftKA
    isplitr [Hct HM HI Hw1 Hw2 Hdn2 Hms Hc0 Hrow Hdr1 Hdr2]
    · isplitr
      · ipureintro; exact hw
      ileft
      isplitr [Hdp Hdcp Hdn1 Hdl]
      · iunfold walAreaFreshAK
        iframe Hok Hdur Hp Hres Hcp Hut
        ipureintro; exact hf
      · iunfold dataAreaLeftK
        iexists a.ext, a.semOk, a.has, a.R, jd, nh
        iframe Hosi Hsh Habv Hdp Hdcp Hdn1 Hdl
        ipureintro; exact ⟨hd.2.2.1, hd.2.2.2.1⟩
    · iexists (WalH.mk a inferInstance default ⟨default, default, 0⟩ [] default : WalH GF), false
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, har⟩
      isplitl [Hct]
      · iunfold srvWalKeep
        letI := a.W
        iunfold WalFs.walAreaOk at Hok
        icases Hok with ⟨#Hwi, -, #Hsh', -⟩
        iframe Hwi Hct Hsh'
      iexists γw
      isplitl [HM HI Hw1]
      · -- (B4 S4) the slot's no-save row: the area's `walAbsent`, at its incarnation
        iunfold walNoSaveR
        isplitr
        · iexact Hdur
        isplitr
        · iexact Hpo
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        ileft
        iexists WalFs.incOf I a.dir, none
        iframe Hw1
        iunfold walNoSaveF0I
        isplitl [HM HI]
        · iunfold WalFs.walDirIsI
          iexists M, I
          iframe HM HI
          ipureintro; exact ⟨hM, rfl⟩
        isplitr
        · ipureintro; intro d hd; cases hd
        isplitr
        · ileft; ipureintro; rfl
        ileft; ipureintro; exact ⟨rfl, rfl⟩
      isplitl [Hw2]
      · iexists _, _; iexact Hw2
      · -- (B4 S10) the data row: the other halves, settled, at the bound `0`
        iexists γdr
        isplitr [Hdr2]
        rotate_left
        · iexists _; iframe Hdr2; ipureintro; exact dataJsTouchOnly_of_nil _ hnil
        iunfold dataKeepF
        iexists jd, .whole nh, ms, 0, Dd
        simp only [dataSubRow_false]
        iframe Hms Hc0 Hrow Hdr1
        isplitr
        · ipureintro; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hms⟩
        unfold DirCl.own DirCl.claims; iapply BigSepL.bigSepL_singleton.2; iexact Hdn2
  · -- (B) the WAL area holding a blank WAL
    iunfold walAreaBlankA at Hf
    icases Hf with ⟨%hf, ⟨#Hok, #Hdur, Hp, Hres, Hcp, Hct⟩, ⟨%wid, %wcid, Hfl⟩, #Hpo⟩
    icases walFilesRC_splitK a wid wcid walFresh [] $$ Hfl with ⟨Hfl, %wi, %wd, Hwd, #Hwn, #Hwc, %hwd⟩
    iunfold dataAreaLeftA0 at Hd
    icases Hd with ⟨%jd, %nh, %hd, Hd⟩
    letI := a.ext; letI := a.semOk; letI := a.has
    icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn, Hdl⟩
    icases osNames_halves jd _ nh $$ Hdn with ⟨Hdn1, Hdn2⟩
    imod dataLeft0_splitK jd nh true γc γo γk hd.2.2.2.2 E $$ Hdl Hk with ⟨Hdl, %ms, %Dd, %hms, %hnil, Hms, Hrow⟩
    imod (ghostVar_alloc (GF := GF) ((jd, DirCl.whole nh, ms, Dd) : Fs.Ino × DirCl × DataSub × bbolt.Data))
      with ⟨%γdr, Hdr⟩
    icases (ghostVar_split_half (GF := GF) γdr 1 _).1 $$ Hdr with ⟨Hdr1, Hdr2⟩
    -- (hNS H7, G-C1) the view raised to the named WAL, so that the row's `walNamed` arm records `named`
    ihave #Hok' := Hok
    iunfold WalFs.walAreaOk at Hok'
    icases Hok' with ⟨#Hwinv, -⟩
    iunfold WalFs.walDiskAtI at Hwd
    imod WalFs.walDirIsI_raiseNamed (W := a.W) (L := hG.goose_localGS) _ _ _ _ _ E hE a.dir wi wd
      $$ Hwinv Hnc Hwn Hwd with ⟨Hnc, Hwd⟩
    imod Fs.osCommitLb_zero (GF := GF) (L := hG.goose_localGS) with Hc0
    imod (ghostVar_alloc (GF := GF) (WalRowSt.own wi (some { wd with named := true }))) with ⟨%γw, Hw⟩
    icases (ghostVar_split_half (GF := GF) γw 1 _).1 $$ Hw with ⟨Hw1, Hw2⟩
    imodintro
    iframe Hnc
    iexists a
    iunfold wal.bootResLeftKA
    isplitr [Hct Hwd Hw1 Hw2 Hdn2 Hms Hc0 Hrow Hdr1 Hdr2]
    · isplitr
      · ipureintro; exact hw
      iright; ileft
      isplitr [Hdp Hdcp Hdn1 Hdl]
      · iunfold walAreaBlankAK
        iframe Hok Hdur Hp Hres Hcp
        isplitr [Hfl]
        · ipureintro; exact hf
        iexists wid, wcid; iexact Hfl
      · iunfold dataAreaLeftK
        iexists a.ext, a.semOk, a.has, a.R, jd, nh
        iframe Hosi Hsh Habv Hdp Hdcp Hdn1 Hdl
        ipureintro; exact ⟨hd.2.2.1, hd.2.2.2.1⟩
    · iexists (WalH.mk a inferInstance default ⟨default, default, 0⟩ [] default : WalH GF), true
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, har⟩
      isplitl [Hct]
      · iunfold srvWalKeep
        letI := a.W
        iunfold WalFs.walAreaOk at Hok
        icases Hok with ⟨#Hwi, -, #Hsh', -⟩
        iframe Hwi Hct Hsh'
      iexists γw
      isplitl [Hwd Hw1]
      · -- (B4 S4) the slot's no-save row: the blank WAL's disk fragment (`Create`'s history: blank)
        letI := a.W
        iunfold walNoSaveR
        isplitr
        · iexact Hdur
        isplitr
        · iexact Hpo
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        ileft
        iexists wi, some { wd with named := true }
        iframe Hw1
        iunfold walNoSaveF0I
        isplitl [Hwd]
        · iexact Hwd
        isplitr
        · ipureintro
          intro d hd
          cases hd
          have h0 : wd.H = [] := by
            have := hwd.1.1
            unfold walSrvHist at this
            simpa using this
          exact ⟨h0, hwd.2.1, ⟨wid, wcid, hwd.1.2.2.2.2.2.1⟩, hwd.1.2.2.2.2.2.2.1, hwd.2.2⟩
        isplitr
        · iright; iexact Hwc
        iright; ileft
        isplitr
        · ipureintro; exact ⟨rfl, rfl, fun d hd => by cases hd; rfl⟩
        iexact Hwn
      isplitl [Hw2]
      · iexists _, _; iexact Hw2
      · -- (B4 S10) the data row: the other halves, settled, at the bound `0`
        iexists γdr
        isplitr [Hdr2]
        rotate_left
        · iexists _; iframe Hdr2; ipureintro; exact dataJsTouchOnly_of_nil _ hnil
        iunfold dataKeepF
        iexists jd, .whole nh, ms, 0, Dd
        simp only [dataSubRow_false]
        iframe Hms Hc0 Hrow Hdr1
        isplitr
        · ipureintro; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hms⟩
        unfold DirCl.own DirCl.claims; iapply BigSepL.bigSepL_singleton.2; iexact Hdn2
  · -- (C) (B4 S17) the WAL area holding a blank WAL whose name may not be durable
    iunfold walAreaUnnamedA at Hf
    icases Hf with ⟨%hf, ⟨#Hok, #Hdur, Hp, Hres, Hcp, Hct⟩, ⟨%wid, %wcid, %wi, %wd, Hwd, Hu, Hc, %hwd, #Ht⟩, #Hpo⟩
    iunfold dataAreaLeftA0 at Hd
    icases Hd with ⟨%jd, %nh, %hd, Hd⟩
    letI := a.ext; letI := a.semOk; letI := a.has
    icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn, Hdl⟩
    icases osNames_halves jd _ nh $$ Hdn with ⟨Hdn1, Hdn2⟩
    imod dataLeft0_splitK jd nh false γc γo γk hd.2.2.2.2 E $$ Hdl Hk with ⟨Hdl, %ms, %Dd, %hms, %hnil, Hms, Hrow⟩
    imod (ghostVar_alloc (GF := GF) ((jd, DirCl.whole nh, ms, Dd) : Fs.Ino × DirCl × DataSub × bbolt.Data))
      with ⟨%γdr, Hdr⟩
    icases (ghostVar_split_half (GF := GF) γdr 1 _).1 $$ Hdr with ⟨Hdr1, Hdr2⟩
    imod Fs.osCommitLb_zero (GF := GF) (L := hG.goose_localGS) with Hc0
    imod (ghostVar_alloc (GF := GF) (WalRowSt.own wi (some wd))) with ⟨%γw, Hw⟩
    icases (ghostVar_split_half (GF := GF) γw 1 _).1 $$ Hw with ⟨Hw1, Hw2⟩
    imodintro
    iframe Hnc
    iexists a
    iunfold wal.bootResLeftKA
    isplitr [Hct Hwd Hw1 Hw2 Hdn2 Hms Hc0 Hrow Hdr1 Hdr2]
    · isplitr
      · ipureintro; exact hw
      iright; iright
      isplitr [Hdp Hdcp Hdn1 Hdl]
      · iunfold walAreaUnnamedAK
        iframe Hok Hdur Hp Hres Hcp
        isplitr [Hu Hc]
        · ipureintro; exact hf
        iexists wid, wcid, wi, wd
        iframe Hu Hc Ht
        ipureintro; exact hwd
      · iunfold dataAreaLeftK
        iexists a.ext, a.semOk, a.has, a.R, jd, nh
        iframe Hosi Hsh Habv Hdp Hdcp Hdn1 Hdl
        ipureintro; exact ⟨hd.2.2.1, hd.2.2.2.1⟩
    · iexists (WalH.mk a inferInstance default ⟨default, default, 0⟩ [] default : WalH GF), false
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, har⟩
      isplitl [Hct]
      · iunfold srvWalKeep
        letI := a.W
        iunfold WalFs.walAreaOk at Hok
        icases Hok with ⟨#Hwi, -, #Hsh', -⟩
        iframe Hwi Hct Hsh'
      iexists γw
      isplitl [Hwd Hw1]
      · -- the slot's no-save row, its unnamed arm: the blank WAL's disk fragment at `blank = false`
        letI := a.W
        iunfold walNoSaveR
        isplitr
        · iexact Hdur
        isplitr
        · iexact Hpo
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        ileft
        iexists wi, some wd
        iframe Hw1
        iunfold walNoSaveF0I
        isplitl [Hwd]
        · iunfold WalFs.walDiskAtI at Hwd; iexact Hwd
        isplitr
        · ipureintro
          intro d hd
          cases hd
          have h0 : wd.H = [] := by
            have := hwd.1.1
            unfold walSrvHist at this
            simpa using this
          exact ⟨h0, hwd.2.1, ⟨wid, wcid, hwd.1.2.2.2.2.2.1⟩, hwd.1.2.2.2.2.2.2.1, hwd.2.2⟩
        isplitr
        · iright; iexact Ht
        iright; iright
        ipureintro; rfl
      isplitl [Hw2]
      · iexists _, _; iexact Hw2
      · -- the data row: the other halves, settled, at the bound `0`
        iexists γdr
        isplitr [Hdr2]
        rotate_left
        · iexists _; iframe Hdr2; ipureintro; exact dataJsTouchOnly_of_nil _ hnil
        iunfold dataKeepF
        iexists jd, .whole nh, ms, 0, Dd
        simp only [dataSubRow_false]
        iframe Hms Hc0 Hrow Hdr1
        isplitr
        · ipureintro; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hms⟩
        unfold DirCl.own DirCl.claims; iapply BigSepL.bigSepL_singleton.2; iexact Hdn2

/-- **A first start's keep slot** (P4's fresh boot, before `NewServer`): from the slot's two credits, the WAL's
slot over a first start's leftovers (B4 S3), raft's initial durable state and vacancy and the snapshot directory's empty map, the law's rows (the
WAL's `wal.bootResLeftKA` at the slot's area, the armed vacancy `nodeVacantA`), the slot at `.first false false false` with half of its
phase, and the slot's crash token (the crash handler's: `memberKeepS_of_srvKeepInv`). -/
theorem srvKeepFirst_alloc (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (γd : GName) (Kb Kbc : SrvKN GF → IProp GF) (kr : WalA GF → CrashNames → GName → GName → SrvKeepKey GF)
    (γc γo γk : GName)
    -- (hNS H7, T4 rev. 4) and at the data row's state ghost `γdr`
    (hkr : ∀ a x γw γdr ph k, kr a x γw γdr ph k → k.h.toWalA = a ∧ k.νk.x = x ∧ k.γc = γc ∧ k.γo = γo ∧ k.γw = γw ∧
      k.γk = γk ∧ (∃ r : GName, k.γ = { γ with reg := r }) ∧ k.γd = γd ∧ k.γdr = γdr)
    -- (hNS H7, (d)+F1 amendment (x3r), coordinator-E #84 7544528693) the slot's snapshot map is the cluster's
    (hsl : γ.snapLoc id = some γd)
    (E : CoPset) (hE : ↑WalFs.walN ⊆ E) :
    £ 2 ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ wal.bootResLeftD0 (GF := GF) cfg ∗ raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id ∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗
      -- (T4 rev. 3, G-F2, #84 7547214090) the row's half of the backend file's one-shot (code keeps the other)
      dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ⊢ |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      -- (hNS H4, 2026-12-07) the key at the leftovers' WAL area `a` (`srvKeyF`'s), which the row records; (hNS H4 (4b),
      -- 2026-12-08; G7 (A)) and at the vacancy's arm `x`, which the row's crash token records; (hNS H7 (p), 2026-12-09)
      -- the leftovers at that area; (hNS H7, (d)+F1 (α)) and at the WAL row's state ghost `γw`, code's half of it
      ∃ (x : CrashNames) (γph γt : GName) (a : WalA GF) (γw γdr : GName), wal.bootResLeftKA a cfg ∗
        nodeVacantA γ.cl id x ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd
          RaftState.init Kb Kbc (kr a x γw γdr) γph γt hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗ token (GF := GF) γt ∗
        (∃ (i : Nat) (o : Option WalDur), ghostVar γw (1 : Qp).half (WalRowSt.own i o)) ∗
        -- (hNS H7, T4 rev. 4) code's half of the data row's state ghost; (G-S7c (a)) its snapshot claim written only at
        -- `.touch`
        (∃ x : Fs.Ino × DirCl × DataSub × bbolt.Data, ⌜dataJsTouchOnly x⌝ ∗ ghostVar γdr (1 : Qp).half x) := by
  iintro ⟨Hlc, Hnc, Hb, Hrs, Hv, Hm, Hk⟩
  imod wal_bootResLeftD_splitK (GF := GF) cfg γc γo γk E hE $$ Hb Hk Hnc with ⟨Hnc, %a, Hb, %h, %blank, %ha, %hdir, Hwk, %γw, Hns, Hcw, %γdr, Hdk, Hcdr⟩
  subst ha
  imod nodeVacant_arm γ.cl id E $$ Hv with ⟨%x, Hva, Hct⟩
  imod srvKeepInv_alloc (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd RaftState.init Kb Kbc
    (kr h.toWalA x γw γdr) hG.goose_localGS (.first false false false) E $$ Hlc [Hwk Hns Hdk Hrs Hct Hm]
    with ⟨%γph, %γt, Hinv, Hph, Htk⟩
  · simp only [srvKeepAt, Bool.false_eq_true, ite_false]
    isplitr
    · ipureintro; simp
    iexists h, blank
    iframe Hwk Hrs Hm
    isplitr
    · ipureintro
      obtain ⟨h1, h2, h3, h4, h5⟩ := hdir
      exact ⟨h1, h2, h3, h4, h5, fun k ph hk => (hkr _ _ _ _ ph k hk).1⟩
    isplitl [Hns]
    · iexists γw; iframe Hns; ipureintro; exact fun k ph hk => (hkr _ _ _ _ ph k hk).2.2.2.2.1
    isplitr
    · ipureintro
      refine ⟨⟨γk, fun k ph hk => (hkr _ _ _ _ ph k hk).2.2.2.2.2.1⟩, fun k ph hk => ?_⟩
      obtain ⟨-, -, -, -, -, -, hγ, hd, -⟩ := hkr _ _ _ _ ph k hk
      exact ⟨hγ, hd ▸ hsl⟩
    isplitl [Hdk]
    · iexists γc, γo, γk, γdr; rw [Bool.or_false]; iframe Hdk; ipureintro
      exact fun k ph hk => ⟨(hkr _ _ _ _ ph k hk).2.2.1, (hkr _ _ _ _ ph k hk).2.2.2.1,
        (hkr _ _ _ _ ph k hk).2.2.2.2.2.1, (hkr _ _ _ _ ph k hk).2.2.2.2.2.2.2.2⟩
    iexists x; iframe Hct; ipureintro; exact fun k ph hk => (hkr _ _ _ _ ph k hk).2.1
  imodintro
  iframe Hnc
  iexists x, γph, γt, h.toWalA, γw, γdr
  iframe Hb Hva Hinv Hph Htk Hcw Hcdr

/-- **A restart's slot** (P4-5; P4-6: what the image gives directly): with four later credits (two for the slot's
invariant, two for the closed backend's row, B4R-10), raft's state `S`, the
vacancy's crash token and the snapshot directory's keep at the member's snapshot names `γd'` and a removal counter
`γm` the key holds of (`srvKeyAt`), the slot at `.restart false false`. -/
theorem srvKeepRestart_alloc (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (S : RaftState)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (ρo : ReqNames) (γm γd' : GName) (Dn : backend.Data)
    (x : CrashNames) (E : CoPset)
    (hsl : γ.snapLoc id = some γd') (hkr : srvKeyAt kr (.restart false false) ρo γm Dn) :
    £ 4 ∗ raftState γ.cl id S ∗ nodeCrashTok γ.cl id x ∗
      snapDirKeep (config.snapDirOf dd) γd' (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1))
      ⊢ |={E}=>
      ∃ γph γt, srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd S Kb Kbc kr γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.restart false false) ∗ token (GF := GF) γt := by
  iintro ⟨Hlc4, Hrs, Hct, Hsn⟩
  icases (lc_split (n := 2) (m := 2)).1 $$ Hlc4 with ⟨Hlc, Hlb⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlb with ⟨Hb1, Hb2⟩
  imod srvKeepInv_alloc (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd S Kb Kbc kr
    hG.goose_localGS (.restart false false) E $$ Hlc [Hrs Hct Hsn Hb1 Hb2] with ⟨%γph, %γt, Hinv, Hph, Htk⟩
  · simp only [srvKeepAt, Bool.false_eq_true, ite_false]
    iexists ρo, γm, γd', Dn
    isplitr
    · ipureintro; exact ⟨hsl, hkr⟩
    iframe Hsn Hrs Hb1 Hb2
    iexists x; iexact Hct
  imodintro
  iexists γph, γt
  iframe Hinv Hph Htk

/-- **A restart image split for the slot** (P4-6): member `id`'s crash image `srvCrashImageAt` is the law's crash
arm's rest (`srvCrashImageRest`, at the image's removal counter `γm`), the vacancy armed at some `x`
(`nodeVacant_arm`: `nodeVacantA` for `NewServer`, its crash token for the slot), raft's state `S` and the snapshot
directory's keep at the member's snapshot names `γd'` and `γm` (`srvKeepRestart_alloc`'s inputs). -/
theorem srvCrashImage_splitK (γ : SrvRaft) (ρo : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (mb : Membership)
    (M : GMap Loc MemStorNamesRec) (E : CoPset) :
    srvCrashImageAt γ ρo id dd S σ i A D mb M ⊢ |={E}=>
      ∃ (γm γd' : GName) (x : CrashNames), ⌜γ.snapLoc id = some γd'⌝ ∗
        srvCrashImageRest γ ρo id dd S σ i A D mb M γm ∗ nodeVacantA γ.cl id x ∗
        raftState γ.cl id S ∗ nodeCrashTok γ.cl id x ∗
        snapDirKeep (config.snapDirOf dd) γd' (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) := by
  iintro Him
  iunfold srvCrashImageAt at Him
  icases Him with ⟨Hv, Hrs, %hρ, Hlog, %hi, Hmv, Hci, Hrk, Hconf, Hcw, Hwi, Hreg, Hfl, Hsn⟩
  icases Hsn with ⟨%γd', %γm, %c, %hsl, Hb2, Hsk, Hpre, Hmn⟩
  imod nodeVacant_arm γ.cl id E $$ Hv with ⟨%x, Hva, Hct⟩
  imodintro
  iexists γm, γd', x
  isplitr
  · ipureintro; exact hsl
  iframe Hva Hrs Hct Hsk
  iunfold srvCrashImageRest
  iframe Hlog Hmv Hci Hrk Hconf Hcw Hwi Hreg Hfl
  isplitr
  · ipureintro; exact hρ
  isplitr
  · ipureintro; exact hi
  iexists γd', c
  iframe Hb2 Hpre Hmn
  ipureintro; exact hsl

end alloc

end EtcdGrove
end Perennial

end
