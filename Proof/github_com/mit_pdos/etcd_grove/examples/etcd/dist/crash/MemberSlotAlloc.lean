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

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDistCanonical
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

/-- **The WAL's slot over a first start's leftovers, its area's crash keep split out** (B4 S3, 2026-12-04; until
then `wal_bootRes_splitK`, from the fresh areas `wal.bootRes`): `wal.bootResLeftD cfg` is the law's
`wal.bootResLeftK cfg` (the same rows, the data directory at the WAL area's instances, but the area's crash token)
and the area's keep `srvWalKeep h` (`walInv` and `osSharedInv` out of the persistent `walAreaOk`, and the crash
token), at an open-WAL witness `h` over the area whose other names are arbitrary; in both cases, the WAL area fresh
or holding a blank WAL. -/
theorem wal_bootResLeftD_splitK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    wal.bootResLeftD (GF := GF) cfg ⊢
      wal.bootResLeftK cfg ∗
        ∃ h : WalH GF, ⌜h.dir = srvWalDirOf cfg.DataDir'⌝ ∗ srvWalKeep h ∗ walNoSaveF h := by
  iintro Hb
  iunfold wal.bootResLeftD at Hb
  icases Hb with ⟨%hw, Ha⟩
  iunfold memberAreasLeft at Ha
  icases Ha with ⟨%a, (⟨Hf, Hd⟩ | ⟨Hf, Hd⟩)⟩
  · -- (A) the WAL area fresh
    iunfold walAreaFreshA at Hf
    icases Hf with ⟨%hf, #Hok, Hdur, Hp, Hres, Hcp, Hut, Hct, Hab⟩
    iunfold dataAreaLeftA at Hd
    icases Hd with ⟨%jd, %nh, %hd, Hd⟩
    iunfold wal.bootResLeftK
    isplitr [Hct Hab]
    · isplitr
      · ipureintro; exact hw
      ileft
      icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn, Hdl⟩
      isplitr [Hdp Hdcp Hdn Hdl]
      · iunfold walAreaFreshK
        iexists a
        iframe Hok Hdur Hp Hres Hcp Hut
        ipureintro; exact hf
      · iunfold dataAreaLeft
        iexists a.ext, a.semOk, a.has, a.R, jd, nh
        iframe Hosi Hsh Habv Hdp Hdcp Hdn Hdl
        ipureintro; exact ⟨hd.2.2.1, hd.2.2.2⟩
    · iexists (WalH.mk a inferInstance default ⟨default, default, 0⟩ [] default : WalH GF)
      isplitr
      · ipureintro; exact hf.1
      iunfold srvWalKeep
      letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iunfold WalFs.walAreaOk at Hok
      icases Hok with ⟨#Hwi, -, #Hsh, -⟩
      iframe Hwi Hct Hsh
      -- (B4 S4) the slot's no-save row: the area's `walAbsent`, at its incarnation
      iunfold walNoSaveF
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
      ipureintro; intro d hd; cases hd
  · -- (B) the WAL area holding a blank WAL
    iunfold walAreaBlankA at Hf
    icases Hf with ⟨%hf, ⟨#Hok, Hdur, Hp, Hres, Hcp, Hct⟩, %wid, %wcid, Hfl⟩
    icases walFilesR_splitK a wid wcid walFresh [] $$ Hfl with ⟨Hfl, %wi, %wd, Hwd, %hwd⟩
    iunfold dataAreaLeftA at Hd
    icases Hd with ⟨%jd, %nh, %hd, Hd⟩
    iunfold wal.bootResLeftK
    isplitr [Hct Hwd]
    · isplitr
      · ipureintro; exact hw
      iright
      icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn, Hdl⟩
      isplitr [Hdp Hdcp Hdn Hdl]
      · iunfold walAreaBlankK
        iexists a
        iframe Hok Hdur Hp Hres Hcp
        isplitr [Hfl]
        · ipureintro; exact hf
        iexists wid, wcid; iexact Hfl
      · iunfold dataAreaLeft
        iexists a.ext, a.semOk, a.has, a.R, jd, nh
        iframe Hosi Hsh Habv Hdp Hdcp Hdn Hdl
        ipureintro; exact ⟨hd.2.2.1, hd.2.2.2⟩
    · iexists (WalH.mk a inferInstance default ⟨default, default, 0⟩ [] default : WalH GF)
      isplitr
      · ipureintro; exact hf.1
      iunfold srvWalKeep
      letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iunfold WalFs.walAreaOk at Hok
      icases Hok with ⟨#Hwi, -, #Hsh, -⟩
      iframe Hwi Hct Hsh
      -- (B4 S4) the slot's no-save row: the blank WAL's disk fragment (`Create`'s history: blank)
      iunfold walNoSaveF
      ileft
      iexists wi, some wd
      isplitl [Hwd]
      · iunfold WalFs.walDiskAtI at Hwd; iexact Hwd
      ipureintro
      intro d hd
      cases hd
      have h0 : wd.H = [] := by
        have := hwd.1
        unfold walSrvHist at this
        simpa using this
      rw [h0]; intro o ho; simp at ho

/-- **A first start's keep slot** (P4's fresh boot, before `NewServer`): from the slot's two credits, the WAL's
slot over a first start's leftovers (B4 S3), raft's initial durable state and vacancy and the snapshot directory's empty map, the law's rows (the
WAL's `wal.bootResLeftK`, the armed vacancy `nodeVacantA`), the slot at `.first false false false` with half of its
phase, and the slot's crash token (the crash handler's: `memberKeepS_of_srvKeepInv`). -/
theorem srvKeepFirst_alloc (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (γd : GName) (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (E : CoPset) :
    £ 2 ∗ wal.bootResLeftD0 (GF := GF) cfg ∗ raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id ∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) ⊢ |={E}=>
      wal.bootResLeftK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗
      ∃ γph γt, srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd RaftState.init Kb Kbc kr γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗ token (GF := GF) γt := by
  iintro ⟨Hlc, Hb, Hrs, Hv, Hm⟩
  ihave Hb := wal.bootResLeftD0_D cfg $$ Hb
  icases wal_bootResLeftD_splitK cfg $$ Hb with ⟨Hb, %h, %hdir, Hwk, Hns⟩
  imod nodeVacant_arm γ.cl id E $$ Hv with ⟨%x, Hva, Hct⟩
  imod srvKeepInv_alloc (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd RaftState.init Kb Kbc kr
    hG.goose_localGS (.first false false false) E $$ Hlc [Hwk Hns Hrs Hct Hm] with ⟨%γph, %γt, Hinv, Hph, Htk⟩
  · simp only [srvKeepAt, Bool.false_eq_true, ite_false]
    isplitr
    · ipureintro; simp
    iexists h
    iframe Hwk Hns Hrs Hm
    isplitr
    · ipureintro; exact hdir
    iexists x; iexact Hct
  imodintro
  iframe Hb
  isplitl [Hva]
  · iexists x; iexact Hva
  iexists γph, γt
  iframe Hinv Hph Htk

/-- **A restart's slot** (P4-5; P4-6: what the image gives directly): with two later credits, raft's state `S`, the
vacancy's crash token and the snapshot directory's keep at the member's snapshot names `γd'` and a removal counter
`γm` the key holds of (`srvKeyAt`), the slot at `.restart false false`. -/
theorem srvKeepRestart_alloc (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (S : RaftState)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (ρo : ReqNames) (γm γd' : GName) (Dn : backend.Data)
    (x : CrashNames) (E : CoPset)
    (hsl : γ.snapLoc id = some γd') (hkr : srvKeyAt kr (.restart false false) ρo γm Dn) :
    £ 2 ∗ raftState γ.cl id S ∗ nodeCrashTok γ.cl id x ∗
      snapDirKeep (config.snapDirOf dd) γd' (srvImageM γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1))
      ⊢ |={E}=>
      ∃ γph γt, srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd S Kb Kbc kr γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.restart false false) ∗ token (GF := GF) γt := by
  iintro ⟨Hlc, Hrs, Hct, Hsn⟩
  imod srvKeepInv_alloc (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd S Kb Kbc kr
    hG.goose_localGS (.restart false false) E $$ Hlc [Hrs Hct Hsn] with ⟨%γph, %γt, Hinv, Hph, Htk⟩
  · simp only [srvKeepAt]
    iexists ρo, γm, γd', Dn
    isplitr
    · ipureintro; exact ⟨hsl, hkr⟩
    iframe Hsn Hrs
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
        snapDirKeep (config.snapDirOf dd) γd' (srvImageM γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) := by
  iintro Him
  iunfold srvCrashImageAt at Him
  icases Him with ⟨Hv, Hrs, %hρ, Hlog, %hi, Hmv, Hci, Hconf, Hcw, Hwi, Hreg, Hfl, Hsn⟩
  icases Hsn with ⟨%γd', %γm, %c, %hsl, Hb2, Hsk, Hmn⟩
  imod nodeVacant_arm γ.cl id E $$ Hv with ⟨%x, Hva, Hct⟩
  imodintro
  iexists γm, γd', x
  isplitr
  · ipureintro; exact hsl
  iframe Hva Hrs Hct Hsk
  iunfold srvCrashImageRest
  iframe Hlog Hmv Hci Hconf Hcw Hwi Hreg Hfl
  isplitr
  · ipureintro; exact hρ
  isplitr
  · ipureintro; exact hi
  iexists γd', c
  iframe Hb2 Hmn
  ipureintro; exact hsl

end alloc

end EtcdGrove
end Perennial

end
