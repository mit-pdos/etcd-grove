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

/-- `snapLeft`'s name shape (its pure parts), kept. -/
theorem snapLeft_pure (js : Fs.Ino) (hs : Fs.NamesH)
    (blank : Bool) :
    snapLeft (GF := GF) js hs blank ⊢ snapLeft js hs blank ∗
      ⌜namesIn hs [go!".touch", go!"db"] ∧ touchP (fun b => hs.cur !! b) ∧
        (hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
        ∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
          hs.valAfter js K b ≠ some (.dir J')⌝ := by
  unfold snapLeft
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

/-- (B4 S14) **`snapLeft` split into the callee's `snapLeftK` and `db`'s file** (for the slot's `db` row). -/
theorem snapLeft_splitDb (js : Fs.Ino) (hs : Fs.NamesH) (blank : Bool) :
    snapLeft (GF := GF) js hs blank ⊢ snapLeftK js hs ∗
      (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dbLeft i blank) := by
  unfold snapLeft snapLeftK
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
    (blank : Bool) (hsd : namesSettled jd hd) (E : CoPset) :
    dataLeft0 (GF := GF) hd blank ⊢ |={E}=> dataLeftK hd blank ∗
      ∃ ms : DataSub, ⌜dataLeftH jd hd ms 0 blank⌝ ∗ dataSubClaims (1 : Qp).half ms ∗ dataDbRow false ms 0 blank := by
  unfold dataLeft0 dataLeftK
  iintro ⟨%hn, Ht, Hm⟩
  icases touchLeft_touchP hd $$ Ht with ⟨Ht, %ht⟩
  icases Hm with (%hm0 | ⟨%jm, %hm, %hjm, Hn, Hml⟩)
  · -- `member` absent
    imodintro
    isplitl [Ht]
    · iframe Ht; isplitr
      · ipureintro; exact hn
      ileft; ipureintro; exact hm0
    iexists none
    isplitr
    · ipureintro
      intro K _
      have e1 : hd.valAfter jd K = fun b => hd.cur !! b := funext (hsd K)
      unfold dataLeftP; rw [e1]
      exact ⟨hn, ht, .inl hm0⟩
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
      iexists some (jm, hm, none)
      isplitr
      · ipureintro
        intro K _
        have e1 : hd.valAfter jd K = fun b => hd.cur !! b := funext (hsd K)
        have e2 : hm.valAfter jm K = fun b => hm.cur !! b := funext (hjm.2 K)
        unfold dataLeftP; rw [e1]
        refine ⟨hn, ht, .inr ⟨jm, hm, none, rfl, hjm.1, ?_⟩⟩
        rw [e2]
        exact ⟨hn2, ht2, .inl hs0⟩
      isplitl [Hn2]
      · unfold dataSubClaims; iexact Hn2
      simp only [dataDbRow]; ipureintro; trivial
    · icases osNames_halves js _ hs $$ Hsn with ⟨Hs1, Hs2⟩
      icases snapLeft_pure js hs blank $$ Hsl with ⟨Hsl, %hsp⟩
      -- (B4 S14) `db`'s file into the slot's `db` row
      icases snapLeft_splitDb js hs blank $$ Hsl with ⟨Hsl, Hdb⟩
      imod dbKeepF_alloc (G := hG.goose_globalGS) hG.goose_localGS js hs blank hjs.2 E $$ Hdb with Hrow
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
      iexists some (jm, hm, some (js, hs))
      isplitr
      · ipureintro
        intro K _
        have e1 : hd.valAfter jd K = fun b => hd.cur !! b := funext (hsd K)
        have e2 : hm.valAfter jm K = fun b => hm.cur !! b := funext (hjm.2 K)
        have e3 : ∀ b, hs.valAfter js K b = hs.cur !! b := hjs.2 K
        obtain ⟨hn3, ht3, hdb, hnd⟩ := hsp
        unfold dataLeftP; rw [e1]
        refine ⟨hn, ht, .inr ⟨jm, hm, some (js, hs), rfl, hjm.1, ?_⟩⟩
        rw [e2]
        refine ⟨hn2, ht2, .inr ⟨js, hs, rfl, hjs.1, ?_, ?_, ?_, fun b J' hb => hnd b K J' hb⟩⟩
        · intro b hb; rw [e3] at hb; exact hn3 b hb
        · have e3' : hs.valAfter js K = fun b => hs.cur !! b := funext e3
          rw [e3']; exact ht3
        · rw [e3]; exact hdb
      isplitl [Hn2 Hs2]
      · iapply (show iprop(Fs.osNames jm (.except []) (DFrac.own (1 : Qp).half) hm ∗
            Fs.osNames js (.except []) (DFrac.own (1 : Qp).half) hs) ⊢
            dataSubClaims (GF := GF) (1 : Qp).half (some (jm, hm, some (js, hs))) from by simp only [dataSubClaims]; try exact BI.entails_refl)
        iframe Hn2 Hs2
      simp only [dataDbRow]; iexact Hrow

/-- **The WAL's slot over a first start's settled leftovers, the slot's rows split out** (B4 S3, 2026-12-04; until
then `wal_bootResLeftD_splitK`, from the fresh areas `wal.bootRes`; B4 S10: from the settled `wal.bootResLeftD0`,
with the data row): `wal.bootResLeftD0 cfg` is the law's `wal.bootResLeftK cfg` (the same rows, the data directory at
the WAL area's instances with half of each claim, but the area's crash token) and the slot's rows: the area's keep
`srvWalKeep h` (`walInv` and `osSharedInv` out of the persistent `walAreaOk`, and the crash token), at an open-WAL
witness `h` over the area whose other names are arbitrary, the no-save row (`walNoSaveF h blank`) and the data row
(`dataKeepF h dd blank`: the other halves, at the bound `0`), `blank` false in case (A), true in case (B) (B4 S17: the
row's WAL named, `walNamed`), false in case (C) (B4 S17: the row's unnamed arm, `walAreaUnnamedK`). -/
theorem wal_bootResLeftD_splitK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : CoPset) :
    wal.bootResLeftD0 (GF := GF) cfg ⊢ |={E}=>
      wal.bootResLeftK cfg ∗
        ∃ (h : WalH GF) (blank : Bool), ⌜h.dir = srvWalDirOf cfg.DataDir' ∧ WalFs.InArea h.r h.dir go!"wal" ∧
          cleanAbsPath h.r ∧ h.Sio.path h.dir ∧ (h.r, h.jr) ∈ h.R⌝ ∗ srvWalKeep h ∗ walNoSaveF h blank ∗
          dataKeepF h cfg.DataDir' blank false := by
  iintro Hb
  iunfold wal.bootResLeftD0 at Hb
  icases Hb with ⟨%hw, Ha⟩
  iunfold memberAreasLeft0 at Ha
  icases Ha with ⟨%a, %har, (⟨Hf, Hd⟩ | ⟨Hf, Hd⟩ | ⟨Hf, Hd⟩)⟩
  · -- (A) the WAL area fresh
    iunfold walAreaFreshA at Hf
    icases Hf with ⟨%hf, #Hok, #Hdur, Hp, Hres, Hcp, Hut, Hct, Hab⟩
    iunfold dataAreaLeftA0 at Hd
    icases Hd with ⟨%jd, %nh, %hd, Hd⟩
    letI := a.ext; letI := a.semOk; letI := a.has
    icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn, Hdl⟩
    icases osNames_halves jd _ nh $$ Hdn with ⟨Hdn1, Hdn2⟩
    imod dataLeft0_splitK jd nh false hd.2.2.2.2 E $$ Hdl with ⟨Hdl, %ms, %hms, Hms, Hrow⟩
    imod Fs.osCommitLb_zero (GF := GF) (L := hG.goose_localGS) with Hc0
    imodintro
    iunfold wal.bootResLeftK
    isplitr [Hct Hab Hdn2 Hms Hc0 Hrow]
    · isplitr
      · ipureintro; exact hw
      ileft
      isplitr [Hdp Hdcp Hdn1 Hdl]
      · iunfold walAreaFreshK
        iexists a
        iframe Hok Hdur Hp Hres Hcp Hut
        ipureintro; exact hf
      · iunfold dataAreaLeftK
        iexists a.ext, a.semOk, a.has, a.R, jd, nh
        iframe Hosi Hsh Habv Hdp Hdcp Hdn1 Hdl
        ipureintro; exact ⟨hd.2.2.1, hd.2.2.2.1⟩
    · iexists (WalH.mk a inferInstance default ⟨default, default, 0⟩ [] default : WalH GF), false
      isplitr
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, har⟩
      isplitl [Hct]
      · iunfold srvWalKeep
        letI := a.W
        iframe Hok Hct
      isplitl [Hab]
      · -- (B4 S4) the slot's no-save row: the area's `walAbsent`, at its incarnation
        letI := a.W
        iunfold walNoSaveF
        isplitr
        · iexact Hdur
        ileft
        iunfold WalFs.walAbsent at Hab
        iunfold WalFs.walDirIs at Hab
        icases Hab with ⟨%M, %I, HM, HI, %hM⟩
        iexists WalFs.incOf I a.dir, none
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
      · -- (B4 S10) the data row: the other halves, settled, at the bound `0`
        iunfold dataKeepF
        iexists jd, nh, ms, 0
        simp only [dataSubRow_false]
        iframe Hdn2 Hms Hc0 Hrow
        ipureintro; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hms⟩
  · -- (B) the WAL area holding a blank WAL
    iunfold walAreaBlankA at Hf
    icases Hf with ⟨%hf, ⟨#Hok, #Hdur, Hp, Hres, Hcp, Hct⟩, %wid, %wcid, Hfl⟩
    icases walFilesRC_splitK a wid wcid walFresh [] $$ Hfl with ⟨Hfl, %wi, %wd, Hwd, #Hwn, #Hwc, %hwd⟩
    iunfold dataAreaLeftA0 at Hd
    icases Hd with ⟨%jd, %nh, %hd, Hd⟩
    letI := a.ext; letI := a.semOk; letI := a.has
    icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn, Hdl⟩
    icases osNames_halves jd _ nh $$ Hdn with ⟨Hdn1, Hdn2⟩
    imod dataLeft0_splitK jd nh true hd.2.2.2.2 E $$ Hdl with ⟨Hdl, %ms, %hms, Hms, Hrow⟩
    imod Fs.osCommitLb_zero (GF := GF) (L := hG.goose_localGS) with Hc0
    imodintro
    iunfold wal.bootResLeftK
    isplitr [Hct Hwd Hdn2 Hms Hc0 Hrow]
    · isplitr
      · ipureintro; exact hw
      iright; ileft
      isplitr [Hdp Hdcp Hdn1 Hdl]
      · iunfold walAreaBlankK
        iexists a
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
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, har⟩
      isplitl [Hct]
      · iunfold srvWalKeep
        letI := a.W
        iframe Hok Hct
      isplitl [Hwd]
      · -- (B4 S4) the slot's no-save row: the blank WAL's disk fragment (`Create`'s history: blank)
        letI := a.W
        iunfold walNoSaveF
        isplitr
        · iexact Hdur
        ileft
        iexists wi, some wd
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
        · iright; iexact Hwc
        iright; ileft
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        iexact Hwn
      · -- (B4 S10) the data row: the other halves, settled, at the bound `0`
        iunfold dataKeepF
        iexists jd, nh, ms, 0
        simp only [dataSubRow_false]
        iframe Hdn2 Hms Hc0 Hrow
        ipureintro; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hms⟩
  · -- (C) (B4 S17) the WAL area holding a blank WAL whose name may not be durable
    iunfold walAreaUnnamedA at Hf
    icases Hf with ⟨%hf, ⟨#Hok, #Hdur, Hp, Hres, Hcp, Hct⟩, %wid, %wcid, %wi, %wd, Hwd, Hu, Hc, %hwd, #Ht⟩
    iunfold dataAreaLeftA0 at Hd
    icases Hd with ⟨%jd, %nh, %hd, Hd⟩
    letI := a.ext; letI := a.semOk; letI := a.has
    icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn, Hdl⟩
    icases osNames_halves jd _ nh $$ Hdn with ⟨Hdn1, Hdn2⟩
    imod dataLeft0_splitK jd nh false hd.2.2.2.2 E $$ Hdl with ⟨Hdl, %ms, %hms, Hms, Hrow⟩
    imod Fs.osCommitLb_zero (GF := GF) (L := hG.goose_localGS) with Hc0
    imodintro
    iunfold wal.bootResLeftK
    isplitr [Hct Hwd Hdn2 Hms Hc0 Hrow]
    · isplitr
      · ipureintro; exact hw
      iright; iright
      isplitr [Hdp Hdcp Hdn1 Hdl]
      · iunfold walAreaUnnamedK
        iexists a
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
      · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, har⟩
      isplitl [Hct]
      · iunfold srvWalKeep
        letI := a.W
        iframe Hok Hct
      isplitl [Hwd]
      · -- the slot's no-save row, its unnamed arm: the blank WAL's disk fragment at `blank = false`
        letI := a.W
        iunfold walNoSaveF
        isplitr
        · iexact Hdur
        ileft
        iexists wi, some wd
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
      · -- the data row: the other halves, settled, at the bound `0`
        iunfold dataKeepF
        iexists jd, nh, ms, 0
        simp only [dataSubRow_false]
        iframe Hdn2 Hms Hc0 Hrow
        ipureintro; exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hms⟩

/-- **A first start's keep slot** (P4's fresh boot, before `NewServer`): from the slot's two credits, the WAL's
slot over a first start's leftovers (B4 S3), raft's initial durable state and vacancy and the snapshot directory's empty map, the law's rows (the
WAL's `wal.bootResLeftK`, the armed vacancy `nodeVacantA`), the slot at `.first false false false` with half of its
phase, and the slot's crash token (the crash handler's: `memberKeepS_of_srvKeepInv`). -/
theorem srvKeepFirst_alloc (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (γd : GName) (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (ρo : ReqNames) (E : CoPset) :
    £ 2 ∗ wal.bootResLeftD0 (GF := GF) cfg ∗ raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id ∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) ⊢ |={E}=>
      wal.bootResLeftK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗
      ∃ (γp : GName) (B : SrvRowsB GF) (γph γt : GName), srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id
          cfg.DataDir' γd RaftState.init Kb Kbc kr γp B γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗ token (GF := GF) γt := by
  iintro ⟨Hlc, Hb, Hrs, Hv, Hm⟩
  imod wal_bootResLeftD_splitK (GF := GF) cfg E $$ Hb with ⟨Hb, %h, %blank, %hdir, Hwk, Hns, Hdk⟩
  imod nodeVacant_arm γ.cl id E $$ Hv with ⟨%x, Hva, Hct⟩
  -- (B4-R, 2026-12-06) the rows' binders of the `.restart false _` arm, which a first start never reaches: any
  obtain ⟨B, -⟩ : ∃ B : SrvRowsB GF, True := ⟨⟨ρo, γd, γd, ∅, walFresh, [], h.toWalA, h.jr, h.jr, W64 0, 0, γd, γd,
    γd, γd, γd, γd⟩, trivial⟩
  imod srvKeepInv_alloc (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd RaftState.init Kb Kbc kr
    γd B hG.goose_localGS (.first false false false) E $$ Hlc [Hwk Hns Hdk Hrs Hct Hm] with ⟨%γph, %γt, Hinv, Hph, Htk⟩
  · simp only [srvKeepAt, Bool.false_eq_true, ite_false]
    isplitr
    · ipureintro; simp
    iexists h, blank
    iframe Hwk Hns Hdk Hrs Hm
    isplitr
    · ipureintro; exact hdir
    iexists x; iexact Hct
  imodintro
  iframe Hb
  isplitl [Hva]
  · iexists x; iexact Hva
  iexists γd, B, γph, γt
  iframe Hinv Hph Htk

/-- **A restart's slot** (P4-5, P4-6; B4-R, B4R-W7, 2026-12-06: the `.restart false _` arm is `crashK.srvKeepRF`): with
two later credits (the slot invariant's), the rows lent to the restart at their first phase `RowPh.init` over the
outer binders `B` (`srvRowsT`, `srvRowsP`: the WAL files undropped and the backend file settled, with the closed
payload's counters `srvKBC`, its two credits and `token B.γt`) and the rest (`srvKeepRest`), the slot at
`.restart false false` with half of its phase, its crash token, and code's half of the rows' phase `ghostVar γp ½
RowPh.init` (`srvFilesLent_keep`'s witness, with `srvKeepRF_lends`). Forming the rows from the keep-form image
(`srvCrashImageAtK`; `srvBkRow_init` for the backend row) is the caller's. -/
theorem srvKeepRestart_alloc (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (S : RaftState)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (B : SrvRowsB GF) (E : CoPset) :
    £ 2 ∗ srvRowsT id B (crashK.srvKBC B.γm B.γf B.Dn) (fun g => crashK.srvKBWF γ B.ρo B.γm B.γf g B.Dn) RowPh.init ∗
      □ srvRowsP dd B (bkImage.bkPayload γ B.ρo B.Dn B.Dn) (fun g => crashK.srvKBWF γ B.ρo B.γm B.γf g B.Dn)
        RowPh.init ∗
      crashK.srvKeepRest γ id dd S kr B
      ⊢ |={E}=>
      ∃ γp γph γt, srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd S Kb Kbc kr γp B γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.restart false false) ∗ token (GF := GF) γt ∗
        ghostVar γp (1 : Qp).half RowPh.init := by
  iintro ⟨Hlc, HT, #HP, Hr⟩
  imod ghostVar_alloc (GF := GF) RowPh.init with ⟨%γp, Hw⟩
  icases (ghostVar_split_half (GF := GF) γp 1 RowPh.init).1 $$ Hw with ⟨Hw1, Hw2⟩
  imod srvKeepInv_alloc (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd S Kb Kbc kr γp B
    hG.goose_localGS (.restart false false) E $$ Hlc [HT Hr Hw1] with ⟨%γph, %γt, Hinv, Hph, Htk⟩
  · simp only [srvKeepAt]
    iunfold crashK.srvKeepRF
    iexists RowPh.init
    isplitr
    · ipureintro; rfl
    iframe Hw1 HT HP Hr
  imodintro
  iexists γp, γph, γt
  iframe Hinv Hph Htk Hw2

/-- **A restart image split for the slot** (P4-6): member `id`'s crash image `srvCrashImageAtK` is the law's crash
arm's rest (`srvCrashImageRest`, at the image's removal counter `γm`), the vacancy armed at some `x`
(`nodeVacant_arm`: `nodeVacantA` for `NewServer`, its crash token for the slot), raft's state `S` and the snapshot
directory's keep at the member's snapshot names `γd'` and `γm` (`srvKeepRestart_alloc`'s inputs). -/
theorem srvCrashImage_splitK (γ : SrvRaft) (ρo : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (mb : Membership)
    (M : GMap Loc MemStorNamesRec) (E : CoPset) :
    srvCrashImageAtK γ ρo id dd S σ i A D mb M ⊢ |={E}=>
      ∃ (γm γd' : GName) (x : CrashNames), ⌜γ.snapLoc id = some γd'⌝ ∗
        srvCrashImageRest γ ρo id dd S σ i A D mb M γm ∗ nodeVacantA γ.cl id x ∗
        raftState γ.cl id S ∗ nodeCrashTok γ.cl id x ∗
        snapDirKeep (config.snapDirOf dd) γd' (srvImageM γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) := by
  iintro Him
  iunfold srvCrashImageAtK at Him
  icases Him with ⟨Hv, Hrs, %hρ, Hlog, %hi, Hmv, Hci, Hconf, Hcw, Hwi, Hreg, Hfl, Hsn⟩
  icases Hsn with ⟨%γd', %γm, %c, ⟨%hsl, -⟩, Hb2, Hsk, Hpre, Hmn⟩
  -- (B4R-W9) the backend path's directory side is the restart slot's (`srvRowsInit_ofImage`), not the rest's
  icases Hfl with ⟨%Hs, %a, %J, %i0, %cid, %iw, %hdir, Hwr, Hwh, Hheld, Hdg, Hbk, -⟩
  imod nodeVacant_arm γ.cl id E $$ Hv with ⟨%x, Hva, Hct⟩
  imodintro
  iexists γm, γd', x
  isplitr
  · ipureintro; exact hsl
  iframe Hva Hrs Hct Hsk
  iunfold srvCrashImageRest
  iframe Hlog Hmv Hci Hconf Hcw Hwi Hreg
  isplitr
  · ipureintro; exact hρ
  isplitr
  · ipureintro; exact ⟨hi.1, hi.2.1, hi.2.2.1⟩
  isplitl [Hwr Hwh Hheld Hdg Hbk]
  · iexists Hs, a, J, i0, cid, iw
    isplitr; · ipureintro; exact hdir
    iframe Hwr Hwh Hheld Hdg Hbk
  iexists γd', c
  iframe Hb2 Hpre Hmn
  ipureintro; exact hsl

end alloc

end EtcdGrove
end Perennial

end
