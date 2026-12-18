/- Lean-first (no Rocq counterpart).

# hF0e S3b: a crash of a first start after `newRaftNode`, before the first image is committed (2026-12-07)

`memberFirstCrashFTP_law_holds`: `memberFirstCrashFTP.law` (`MemberKeepSlot.lean`), the route-2 case of B4-F at
`n = true` (etcd-grove-03's ruling #84 7471648132, with the fresh flag of (i), 7471796484): the slot at
`.first true true true` with `γi` pending (`srvFirstPend`) leaves a first start's leftovers (`memberFirstL`). The chain
is `memberFirstCrashF0e_law_holds`'s, with three differences: the backend's crash is `memberBackendF.law`'s (its file
`dbLeft _ true` at any image, the WAL row's `blank` being `true`); the WAL directory's row is not the slot's
(`walNoSaveF`) but borrowed from raft's durability invariant, whose history the fresh flag pins at `[]`
(`rnDurK_crash_fresh`, then `walHistH_crash_blank_clean`: `walRow_fresh_crash`), through `memberAreas_crashLeftGR`;
and raft's initial state comes out of that invariant (closed at its crashed side, with the run's `token νk.tk`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstF0e

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace memberCrash

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hF0e S3b) **Raft's durability at a crash while the loop's half of the view still has the fresh flag**: the
history is `[]` and the view the first start's (`rnDurBodyK`'s flag row), so raft's state is the initial one; the
callback `Hw` reads the WAL's empty history at the crash, and the invariant is closed at its crashed side (the run's
`token νk.tk`). The stop's taken state is refuted by the stop's token. -/
theorem rnDurK_crash_fresh (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (E : CoPset)
    (hE : ↑rnDurKN ⊆ E) (hE3 : ↑walHistKN ⊆ E \ ↑rnDurKN) (P : IProp GF) :
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ £ 1 -∗ crashed -∗ token νk.tk -∗ token νk.ν.stop -∗
      rnWalViewKF νk rnViewK0 true -∗
      (walHistH h [] true ={(E \ ↑rnDurKN) \ ↑walHistKN}=∗ walHistH h [] true ∗ P) ={E}=∗
      raftState γn.cl id RaftState.init ∗ P := by
  letI := srvStor (GF := GF) γn
  iintro #Hinv Hlc #Hcr Htk Hst Hvw Hw
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, #Hacc⟩
  iunfold walHistAccK at Hacc
  icases Hacc with ⟨-, -, #Hcrash, -⟩
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hb | ⟨Hst', -, -, -⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hst Hst'
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk, %σ, %Hs, %n, %fv, Hv0, Hcm, Htn, Hr, %Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, %Hp, Hraft, Hslot⟩
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨Hv, -⟩
  icombine Hv Hv0 gives %Hag
  have hvk : rnViewK0 = vk := (Prod.mk.inj Hag.2).1
  have hfv : true = fv := (Prod.mk.inj Hag.2).2
  subst hfv
  obtain ⟨hHs, -⟩ := Hhh rfl
  subst hHs hvk
  icases Hraft with (⟨HrS, -⟩ | ⟨-, Htk'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  -- (ledger 2026-12-12 "the WAL's generic owner") the history read in place at the owner (its crash clause)
  imod Hcrash $$ %(E \ ↑rnDurKN) %([] : WalHist) %P [] Hr Hw with ⟨Hr, HP⟩
  · ipureintro; exact hE3
  imod Hclose $$ [Hv0 Hcm Htn Hr Htk Hslot] with -
  · inext; ileft; iunfold rnDurBodyK
    iexists rnViewK0, σ, [], n, true
    iframe Hv0 Hcm Htn Hr Hsc Hsy Hhc Hlb Hbr
    isplitr
    · ipureintro; exact Hhh
    isplitr
    · ipureintro; exact Hp
    isplitl [Htk]
    · iright; iframe Hcr Htk
    iexact Hslot
  imodintro
  iframe HP
  have e : durOf rnViewK0 = RaftState.init := rfl
  irevert HrS
  rw [e]
  iintro HrS
  iexact HrS

/-- (hF0e S3b) **The WAL directory's leftovers at a crash of a first start's slot after `newRaftNode`** (`hRw` of
`memberAreas_crashLeftGR`): from the crash view, raft's durability with the loop's half of the view at the fresh
flag (`rnDurK_crash_fresh`: the history `[]`), the area root's durability and the incarnation recorded clean
(`srvFirstPend`'s), the root's durability at the new generation (`dirDurable_crash_keep`), a WAL `Create` wrote with
nothing saved, named, clean (`walHistH_crash_blank_clean`; the metadata the slot's, `hmd`), and raft's initial state. -/
theorem walRow_fresh_crash (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (W' : WalFs.WalGS GF)
    (cid : w64) (hmd : h.md = walMetaEnc id cid) :
    letI := srvStor (GF := GF) γn; letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗
      (rnDurInvK γn id νk h ∗ £ 1 ∗ crashed ∗ token νk.tk ∗ token νk.ν.stop ∗ rnWalViewKF νk rnViewK0 true ∗
        WalFs.dirDurable (W := h.W) h.r ∗ WalFs.walCleanI (W := h.W) h.dir h.γ.inc) ={⊤}=∗
      WalFs.dirDurable (W := W') h.r ∗ walRowLeft h W' true ∗ raftState γn.cl id RaftState.init := by
  letI := srvStor (GF := GF) γn; letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcs ⟨#Hinv, Hlc, #Hcr, Htk, Hst, Hvw, #Hd0, #Hcl⟩
  icases WalFs.dirDurable_crash_keep h.W W' h.r $$ Hcs Hd0 with ⟨Hcs, #Hdur⟩
  imod rnDurK_crash_fresh γn id νk h ⊤ CoPset.subseteq_top walHistKN_sub_top_rnDurKN
      iprop(walRowLeft h W' true) $$ Hinv Hlc Hcr Htk Hst Hvw [Hcs] with ⟨HrS, Hrow⟩
  · iintro Hr
    icases walHistH_crash_blank_clean h W' $$ [Hcs Hr] with ⟨Hr, ⟨%d', Hd, %hd, #Hn, #Hcl'⟩⟩
    · iframe Hcs Hr Hcl
    imodintro
    iframe Hr
    iunfold walRowLeft
    iright
    iexists d'
    iframe Hd Hcl'
    isplitr
    · ipureintro
      exact ⟨hd.1, hd.2.1, ⟨id, cid, hd.2.2.1.trans hmd⟩, hd.2.2.2.1, hd.2.2.2.2⟩
    ileft
    isplitr
    · ipureintro; rfl
    iexact Hn
  imodintro
  iframe Hdur Hrow HrS

end fresh

section ft
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

variable [go.BasicIntoValInj] in
/-- (hF0e S3b, 2026-12-07) **B4-F at `γi` pending, route 2** (`memberFirstCrashFTP.law`), from the backend keep's
first-phase crash law (`hBF`, `memberBackendF.law`), over the WAL's W1 (`hQ`), bbolt's crash premise (`hA1`), the
configuration's WAL directory (`hwd`) and the receipt bound (`hrb`): `memberFirstCrashF0e_law_holds`'s chain at
`blank = e = true`, the WAL row borrowed from raft's durability (`walRow_fresh_crash`), raft's initial state out of it. -/
theorem memberFirstCrashFTP_law_holds (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir')
    (hrb : ReceiptBoundLe GF (2 ^ 62))
    (hBF : bkImage.memberBackendF.law KeepB) :
    memberFirstCrashFTP.law C cfg id KeepB Q := by
  intro L L' V' hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL hL'
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hosi
  icases Hk with ⟨%r, %γd, %kr, Hk⟩
  iunfold memberKeepFTP at Hk
  icases Hk with ⟨#Hcf, Hlc2, #Hids, %k, ⟨%hk, -⟩, ⟨Hdur, Hwk⟩, #Hsp, HKb, Hpend⟩
  obtain ⟨⟨r', hγ⟩, hdir, hmd, -, -, hkjd, hr, -⟩ := hk
  -- the WAL area's file-system instance is the program's (`HasExt`'s `sem_eq`)
  obtain ⟨γk, ρo, ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩,
    νk, cid, γb, ki0, Dl, Dn, J, γd', γm, jd, γc, γi, γo, γq, γpf, γrw, γrk, γrdr, γroq⟩ := k
  have hS : Sf = ext := Hf.sem_eq.symm.trans has.sem_eq
  subst hS
  simp only at hγ hdir hmd hkjd hr
  subst hγ
  iunfold srvFirstPend at Hpend
  icases Hpend with ⟨-, Hvw, Hγd, Hdk, #Hd0, #Hwc, %hp⟩
  obtain ⟨hin, hcl, hsio, -⟩ := hp
  iunfold srvDurKeep at Hdur
  icases Hdur with ⟨#Hinv, Htk, Htok, Hst⟩
  -- the old generation's tree: the roots, the crashed tree well formed, the snapshot directory's spine
  iunfold srvWalKeep at Hwk
  icases Hwk with ⟨Hwi, Hwt, #Hsh⟩
  imod osSharedInv_rootsOk (L := ⟨fl, lc', nh, gs, th, cr⟩) R (E := ⊤) (by simp) $$ Hsh with %hRok
  imod crashRest_treeWf' Q ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ [] false V' R ⊤ (by simp)
    $$ Hsh Hrest with ⟨%hwf, Hrest⟩
  imod osSpineDur_crash Q ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ [] false V' R ⊤ (by simp)
    [go!"member", go!"snap"] jd J $$ Hsh Hrest Hsp with ⟨%hw, Hrest⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hw
  -- the backend's crash: `db`'s file taken, left as `dbLeft _ true` (any image: the WAL row's `blank` is `true`)
  iunfold memberKbOf at HKb
  icases HKb with ⟨-, HKB⟩
  imod hBF ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ V' _ Q hA1 $$ HKB Hcr Hrest
    with ⟨%i0, %D', %hdb, Hrest, Hfile, -, -⟩
  ihave Hdbl : dbLeftK (hG := ⟨G, etcd_dist.atCtx ⟨fl', lc', nh', gs', th', cr'⟩⟩) i0 true $$ [Hfile]
  · iunfold dbLeftK
    icases Hfile with (Hf | ⟨-, Hf⟩)
    · iright; iexists D'; iright; iframe Hf; ipureintro; rfl
    · ileft; iexact Hf
  have hDw : ∀ i ∈ [i0], ¬ WalFs.InAreaDir V'.now jr i := by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact notInArea hwf h1 h2 hr hdb
  have hDd : ∀ i ∈ [i0], ∀ j b, (b ≠ go!"db" ∨ true = false) → V'.now.entry j b ≠ some (.file i) := by
    intro i hi j b hb he
    simp only [List.mem_singleton] at hi
    subst hi
    have e := hwf.2.2.2.2 _ _ _ _ _ hdb he
    rcases hb with hb | hb
    · exact hb e.2.symm
    · cases hb
  -- the areas' leftovers at the new generation, the WAL row borrowed from raft's durability
  ihave Hwk : srvWalKeep (hG := ⟨G, etcd_dist.atCtx ⟨fl, lc', nh, gs, th, cr⟩⟩)
      (⟨⟨Sf, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩ : WalH GF)
      $$ [Hwi Hwt]
  · iunfold srvWalKeep; iframe Hwi Hwt Hsh
  letI : CrashGS GF := (⟨fl, lc', nh, gs, th, cr⟩ : GooseLocalGS GF).goose_crashGS
  imod memberAreas_crashLeftGR (G := G) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩
    ⟨⟨Sf, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, rt, dir, fits, covP⟩, inj, w, γw, md, γh⟩ true true
    γc γo γroq γrk γrdr iprop(⌜(cfg.DataDir', jd) ∈ R ∧ walk V'.now (.dir jd) [go!"member", go!"snap"] = some (.dir J) ∧
      V'.now.entry J go!"db" = some (.file i0)⌝ ∗ dbLeftK (hG := ⟨G, etcd_dist.atCtx ⟨fl', lc', nh', gs', th', cr'⟩⟩) i0 true)
    _ _ cfg.DataDir' ⟨hdir, hin, hcl, hsio⟩ Q hQ V' [i0] hDw hDd hr hrb walSrvMr_encState_lt ⊤
    CoPset.subseteq_top CoPset.subseteq_top
    (fun jd' ms n Dd Dx hjd hR => dbStep_true Q _ _ V' ⊤ R cfg.DataDir' jd' jd J i0 ms n true Dd γc γo γroq γrk Dx hjd hR)
    (fun W' => walRow_fresh_crash (hG := hG) _ id νk _ W' cid hmd)
    $$ Hwk [Hinv Hlc2 Htk Hst Hvw] Hdk [Hdbl] Hcr Hosi Hrest
    with ⟨%D1, Hareas, -, -, -, -, -, -, HrS⟩
  · iframe Hinv Hlc2 Hcr Htk Hst Hvw Hd0 Hwc
  · iframe Hdbl; ipureintro; exact ⟨hkjd, hw, hdb⟩
  -- the member's facts
  iunfold memberSlotIds at Hids
  icases Hids with ⟨%hids, #Hpi, #Hnbg⟩
  obtain ⟨hsl, hpok⟩ := hids
  iunfold memberClusterFacts at Hcf
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hsrl, #Hidc, -, -, -, -, -⟩
  ihave #Hcl : isCluster C.γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hok, -⟩
    iunfold srvClusterOk at Hok
    icases Hok with ⟨Hc, -⟩
    iexact Hc
  -- raft's vacancy back
  imod nodeCrash C.γ.cl srvClusterN id νk.x ⊤ CoPset.subseteq_top $$ Hcl Hcr Htok with Hvac
  -- the prefix's invariant at the new generation
  imod (idPfxInv_crash (Gg := G) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩
      (semL := sem) (semL' := sem) C.gen (idPfxOf (W16 (uint.Z id))))
    $$ Hpi Hic with Hpfx
  -- fresh store names and a fresh incarnation key
  imod newServerNames_alloc (GF := GF) with ⟨%γs, %cok, %rev, Hidx, Hcok, Hrev⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%reg, Hreg⟩
  imod (idIncarnation_alloc (GF := GF) _ _ _ _ _ srvFloorFacts (idPfxOf (W16 (uint.Z id))) γs.slog ⊤
      CoPset.subseteq_top hpok) $$ Hidc with ⟨%inc, Hent, Hwt, Hkf⟩
  imodintro
  ileft
  iunfold etcd_dist.memberFirstL
  iexists inc, γs.slog, γs, cok, rev, reg
  isplitr; · ipureintro; rfl
  isplitr [Hareas]
  · iunfold etcdstart.memberSliceK
    isplitl [Hent Hkf HrS Hvac Hγd]
    · iframe Hent Hkf Hnbg Hvac
      isplitl [HrS]
      · iexact HrS
      iexists γd
      isplitr; · ipureintro; exact hsl
      iexact Hγd
    iframe Hwt Hidx Hcok Hrev Hreg
    iright; iexact Hpfx
  iunfold wal.bootResLeftD0
  isplitr; · ipureintro; exact hwd
  iexact Hareas

end ft

end memberCrash
end EtcdGrove
end Perennial

end
