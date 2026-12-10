/- Lean-first (no Rocq counterpart).

**`I_comp_crash`'s not-born pieces** (H7-restcrash, 2026-12-09; sketch `logs/h7/restcrash/icc-sketch.md`, the
coordinator's ruling of 2026-12-09):

* `srvDurKeep_unborn`: raft's durability keep (slot arm (i)) refutes a second `raftState` (the not-born arm's
  `compX.unborn`): the invariant's live arm holds one, its crashed arm the keep's token, its stop arm the stop's token.
* `dataBodyAt_unbornPh`: the data body before the birth (`dataFresh` refutes the born arms' `dataBorn`).
* `absOf_fresh_of`: a not-born, not-pending WAL state is `.fresh` at any data.
* `compRowU`/`compRowOut`/`compUnbornRow_crash`: the WAL store's fresh arm at rest (`walFreshK_rest`'s proved cases:
  absent or unnamed at `k = .none`, named blank, torn blank) crossing the file system's crash to a crash-made fresh
  disk's WAL rows (`compCrash_dataLeftF`'s callback `hW`), at every backend phase.
* `compRestF_regen`: a first start's non-area rows regenerated at the next generation from the keep's ids row
  (`compIdsK`'s not-born arm), as B4-F0 (`MemberFirstF0.lean`).

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompFirst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashLeft
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRestCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash
public import Proof.go_etcd_io.raft.v3.RaftStateExcl
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepC walAbsCrash WalAbs WalMeta WalFresh DbFresh DataAbs DataPh dataIdle dataCarry
  dataFresh dataBorn)

section small
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **Raft's durability keep refutes a second `raftState`** (`I_comp_crash`'s not-born case at slot arm (i), against
`compX.unborn`'s `raftState init`): one credit opens `rnDurInvK`; its live arm's `raftState` is exclusive with the given
one (`raftState_excl`), its crashed arm holds the keep's token `νk.tk`, its stop arm the stop's token. -/
theorem srvDurKeep_unborn (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (S : RaftState) :
    letI := srvStor (GF := GF) γn
    (⊢ srvDurKeep γn id νk h -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ raftState γn.cl id S ={⊤}=∗ False) := by
  iintro Hk #Hcl Hlc HS
  iunfold srvDurKeep at Hk
  icases Hk with ⟨#Hinv, Htk, -, Hst⟩
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, -⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hb | ⟨Hst', -, -, -⟩)
  · iunfold rnDurBodyK at Hb
    icases Hb with ⟨%vk, %σ, %Hs, %n, %fv, -, -, -, -, -, -, -, -, -, -, -, (⟨HS', -⟩ | ⟨-, Htk'⟩)⟩
    · imod raftState_excl γn.cl srvClusterN id S _ (⊤ \ ↑rnDurKN) srvClusterN_rnDurKN $$ Hcl HS HS' with %hF
      exact hF.elim
    · iexfalso; iapply token_exclusive $$ Htk Htk'
  · iexfalso; iapply token_exclusive $$ Hst Hst'

/-- **The data body before the birth** (`dataFresh` refutes the born arms' persistent `dataBorn`): what
`compCrash_dataLeftF`/`compCrash_dataLeftM` take. -/
theorem dataBodyAt_unbornPh [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl GF) (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh)
    (q : Qp) (b : DbFresh) :
    ⊢ dataFresh (GF := GF) c.γf q b -∗ Perennial.EtcdGrove.Robust.dataBodyAt c cl g d ph -∗
      ⌜ph = .first ∨ ph = .opened ∨ ph = .moved⌝ ∗ dataFresh c.γf q b ∗
        Perennial.EtcdGrove.Robust.dataBodyAt c cl g d ph := by
  iintro Hf Hbody
  cases ph with
  | first => iframe Hf Hbody; ipureintro; simp
  | opened => iframe Hf Hbody; ipureintro; simp
  | moved => iframe Hf Hbody; ipureintro; simp
  | run o =>
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    icases Hbody with ⟨%jd, %J, %i0, %Dl, %Dc, %x, -, Hb, -⟩
    iapply dataBorn_fresh c.γf q b $$ [Hb Hf]
    iframe Hb Hf
  | ropen γo =>
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    icases Hbody with ⟨%jd, %J, %i0, %Dl, %Dc, %x, -, Hb, -⟩
    iapply dataBorn_fresh c.γf q b $$ [Hb Hf]
    iframe Hb Hf
  | ren j =>
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    icases Hbody with ⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, -, Hb, -⟩
    iapply dataBorn_fresh c.γf q b $$ [Hb Hf]
    iframe Hb Hf

/-- A not-born, not-pending WAL state holds no `Save`: the abstract state is `.fresh` at any data. -/
theorem absOf_fresh_of (S : RaftState) (w : WalAbs) (d : DataAbs) (k : WalFresh)
    (hk : w.fresh? = some k) (hnp : ∀ md, k ≠ .pending md) :
    Perennial.EtcdGrove.Robust.absOf S w d = .fresh := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · rfl
  · simp [Perennial.EtcdGrove.Robust.absOf]
  · cases m with
    | zero =>
      simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk
      exact absurd hk.symm (hnp md)
    | succ m => simp [Perennial.EtcdGrove.Robust.WalAbs.fresh?] at hk

/-- **The WAL store's fresh arm at rest, in the cases `I_comp_crash` proves** (`walFreshK_rest`'s): no WAL or an
unnamed (or not known named) clean one with nothing saved (`blank = false`), a named clean one with nothing saved
(`blank = true`), or (area D) a named blank WAL that may be torn (`walFilesK … [] false`) at `k = .unsaved md`; with
the area root's durability (`walAreaInv`'s). At `blank = false` the crash may leave the phase `.none`: from an unsaved
`k`, that is gap 4(b) (point 5 / F12), which `I_comp_crash` meets at the backend's phase. Not here: `Discard`'s window on
a torn WAL (`walUnnTornAt`, tornstore task (i)). -/
def compRowU (h : WalH GF) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop((∃ (blank : Bool) (i : Nat) (o : Option WalDur),
      ⌜(∀ d0, o = some d0 → walNoSaveD d0) ∧ (blank = true → o.isSome = true)⌝ ∗
      WalFs.dirDurable (W := h.W) h.r ∗
      (WalFs.walDirIsI (W := h.W) h.dir i o ∗ (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗
        (⌜blank = false⌝ ∨ (⌜blank = true⌝ ∗ WalFs.walNamed (W := h.W) h.dir i)))) ∨
    (∃ md : WalMeta, WalFs.dirDurable (W := h.W) h.r ∗
      ∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK h.toWalA id cid i σ [] false ∗
        ⌜md = walMetaEnc id cid⌝))

/-- **A crash-made fresh disk's WAL rows** (`compDiskF`'s WAL part and `compLeftRows`' area part), at an unsaved phase or
`.none`, at every backend phase (`compDiskF`'s `phaseOk` at `.none` is the caller's). -/
def compRowOut (C : Perennial.EtcdGrove.Robust.CoupleCtx) (a : WalA GF) (dd : GoString) : IProp GF :=
  iprop(∃ (w' : WalAbs) (k' : WalFresh),
    ⌜w'.fresh? = some k' ∧ (∀ md, k' ≠ .pending md) ∧ ((∃ md, k' = .unsaved md) ∨ k' = .none)⌝ ∗
    (∀ b : DbFresh, walRepCF C b a w') ∗ Perennial.EtcdGrove.Robust.walAreaInv a ∗ compLeftAK a dd ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)))

/-- **The WAL at rest at a not-born, not-pending phase is a row `compRowU`** (with the area root's durability): absent or
clean with nothing saved at `blank = false`, or the torn blank files (area D). -/
theorem walRepC_row (h : WalH GF) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k)
    (hnp : ∀ md, k ≠ .pending md) :
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) ∗ walRepC h.toWalA w ⊢
      compRowU h := by
  letI := h.ext; letI := h.semOk; letI := h.has
  rcases w with _ | ⟨md, _ | ⟨c0, H⟩, m⟩
  · simp only [walRepC]
    iintro ⟨#Hd0, ⟨%i, %o, Hd, %ho, Hcl⟩⟩
    iunfold compRowU
    ileft
    iexists false, i, o
    isplitr; · ipureintro; exact ⟨ho, by simp⟩
    isplitr; · iexact Hd0
    isplitl [Hd]; · iexact Hd
    isplitl [Hcl]; · iexact Hcl
    ileft; ipureintro; rfl
  · simp only [walRepC]
    iintro ⟨#Hd0, %hm, (⟨%i, %d0, Hd, #Hcl, %hnd⟩ | ⟨%i, %σ, %id, %cid, Hf, %hmd⟩)⟩
    · iunfold compRowU
      ileft
      iexists false, i, some d0
      isplitr; · ipureintro; exact ⟨fun d1 h1 => by cases h1; exact hnd.1, by simp⟩
      isplitr; · iexact Hd0
      isplitl [Hd]; · iunfold WalFs.walDiskAtI at Hd; iexact Hd
      isplitr; · iright; iexact Hcl
      ileft; ipureintro; rfl
    · iunfold compRowU
      iright
      iexists md
      isplitr; · iexact Hd0
      iexists i, σ, id, cid
      iframe Hf; ipureintro; exact hmd
  · exfalso
    cases m with
    | zero =>
      simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk
      exact hnp _ hk.symm
    | succ m => simp [Perennial.EtcdGrove.Robust.WalAbs.fresh?] at hk

/-- **The WAL store's fresh arm at the crash** (`walFreshK_rest`, keeping the minted mark's `walNamed`): the area's crash
token, and the row `compRowU` (a minted blank WAL at `blank = true`, named at its incarnation), or `Discard`'s window on
a torn WAL (`walUnnTornAt`, tornstore task (i)). -/
theorem walFreshK_row (h : WalH GF) (γk γhw γnm : GName) (w : WalAbs)
    (hnp : ∀ k, w.fresh? = some k → ∀ md, k ≠ .pending md) :
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) ∗
      Perennial.EtcdGrove.Robust.walFreshK h.toWalA γk γhw γnm w ⊢
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ∗
        (compRowU h ∨ ∃ (i : Nat) (md : WalMeta), Perennial.EtcdGrove.Robust.walUnnTornAt h.toWalA i md) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨#Hd0, Hf⟩
  iunfold Perennial.EtcdGrove.Robust.walFreshK at Hf
  icases Hf with ⟨%k, %hk, -, Ht, (⟨Hc, -, -⟩ | ⟨%i, %b, %ic, -, -, Hc, -⟩ | ⟨%i, %ic, %b, %t, -, -, Hc, -⟩)⟩
  · iframe Ht
    iunfold Perennial.EtcdGrove.Robust.walUnpinC at Hc
    icases Hc with (⟨-, Hc⟩ | ⟨%i, Hm, Hc, %hw⟩)
    · ileft
      iapply walRepC_row h w k hk (hnp k hk)
      iframe Hd0 Hc
    · obtain ⟨md, rfl⟩ := hw
      iunfold Perennial.EtcdGrove.Robust.walMintedAt at Hm
      icases Hm with ⟨-, #Hn⟩
      isimp only [Perennial.EtcdGrove.Robust.walRestAt, Perennial.EtcdGrove.Robust.walNilAt] at Hc
      icases Hc with ⟨-, (⟨%d0, Hd, #Hcl, %hnd⟩ | ⟨%σ, %id, %cid, Hf, %hmd⟩)⟩
      · ileft
        iunfold compRowU
        ileft
        iexists true, i, some d0
        isplitr; · ipureintro; exact ⟨fun d1 h1 => by cases h1; exact hnd.1, fun _ => rfl⟩
        isplitr; · iexact Hd0
        isplitl [Hd]; · iunfold WalFs.walDiskAtI at Hd; iexact Hd
        isplitr; · iright; iexact Hcl
        iright; isplitr; · ipureintro; rfl
        iexact Hn
      · ileft
        iunfold compRowU
        iright
        iexists md
        isplitr; · iexact Hd0
        iexists i, σ, id, cid
        iframe Hf; ipureintro; exact hmd
  · iframe Ht
    icases Perennial.EtcdGrove.Robust.walFreshPin_restW h.toWalA i b ic w $$ Hc with (Hc | ⟨%md, %hw, Hc⟩)
    · ileft
      iapply walRepC_row h w k hk (hnp k hk)
      iframe Hd0 Hc
    · iright
      iexists i, md
      iexact Hc
  · iframe Ht
    ihave Hc := Perennial.EtcdGrove.Robust.walProbeC_rest h.toWalA i b ic w $$ Hc
    ihave Hc := (Perennial.EtcdGrove.Robust.walRepC_restAt h.toWalA w k hk).2 $$ [Hc]
    · iexists i; iexact Hc
    ileft
    iapply walRepC_row h w k hk (hnp k hk)
    iframe Hd0 Hc

end small

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `compWalBlank_of_blankA` at every backend phase (its WAL at rest is named: `walRepCF`'s left disjunct by
`walNamed`). -/
theorem compWalBlank_of_blankAU (C : Perennial.EtcdGrove.Robust.CoupleCtx) (L : GooseLocalGS GF) (a : WalA GF)
    (dir : GoString) :
    walAreaBlankA (hG := ⟨G, L⟩) a dir ⊢
      ∃ md : WalMeta, (∀ b : DbFresh, walRepCF (hG := ⟨G, L⟩) C b a (.made md [] 0)) ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, L⟩) a ∗ walAreaBlankAK (hG := ⟨G, L⟩) a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  iunfold walAreaBlankA at Ha
  icases Ha with ⟨%hp, ⟨#Hok, #Hdd, Hpath, Hres, Hcp, Ht⟩, %id, %cid, Hf⟩
  icases walFilesRC_splitK a id cid walFresh [] $$ Hf with ⟨HK, %i, %d, Hd, #Hn, #Hcl, %hf⟩
  obtain ⟨hnd, -⟩ := walNoSaveD_of_facts hf.1 hf.2.1 hf.2.2
  iexists d.metadata
  isplitl [Hd]
  · iintro %b0
    simp only [walRepCF]
    isplitr; · ipureintro; simp
    ileft; iexists i, d
    isplitl [Hd]; · iexact Hd
    isplitr; · iexact Hcl
    isplitr; · ipureintro; exact ⟨hnd, rfl⟩
    ileft; iexact Hn
  isplitr [Ht HK Hpath Hres Hcp]
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh, -⟩
    iframe Hwi Hsh Hdd
  isplitr [Ht]
  · iunfold walAreaBlankAK
    isplitr; · ipureintro; exact hp
    isplitl [Hpath Hres Hcp]; · iframe Hok Hdd Hpath Hres Hcp
    iexists id, cid; iexact HK
  iexact Ht

/-- **The not-born WAL row across the file system's crash** (`compCrash_dataLeftF`'s callback `hW` at `compRowU`):
absent or unnamed (`blank = false`, `k = .none`) and named (`blank = true`) through `walRestRow_crash` and
`memberWalArea_leftC` to areas (A)/(C) at `.none` and (B) at an unsaved WAL; torn (area D) through
`walRepCF_torn_crash` and `walAreaTornAK_crash` (the root's call permission split, half to the WAL directory's
`walFilesH`), as `memberWal_crashTorn`. -/
theorem compUnbornRow_crash (L L' : GooseLocalGS GF) (h : WalH GF) (C : Perennial.EtcdGrove.Robust.CoupleCtx)
    (dd : GoString)
    (hpa : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (hr : (h.r, h.jr) ∈ h.R) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
      WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
      WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
      Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
      Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗ compRowU h ={⊤}=∗
      compRowOut (hG := ⟨G, atCtx L'⟩) C { h.toWalA with W := W' } dd := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcw Hu Hct #Hok Hres Hp Hcp Hrow
  ihave #HshR : Fs.osSharedInv (L := atCtx L') h.R $$ []
  · iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨-, -, #Hsh, -⟩
    iexact Hsh
  imod Fs.osSharedInv_rootsOk (L := atCtx L') h.R (E := ⊤) (by simp) $$ HshR with %hRok
  have hkey := memberCrash.walDir_callKey h.R h.r h.dir h.jr hRok hr hpa.2.1
  iunfold compRowU at Hrow
  icases Hrow with (⟨%blank, %i, %o, ⟨%ho, %hbo⟩, #Hd0, Hrw⟩ | ⟨%md, #Hd0, Htorn⟩)
  · -- areas (A)/(B)/(C)
    imod walRestRow_crash (atCtx L') h blank i o ho hbo W' ⊤ $$ Hcw [Hrw] with ⟨#Hdur, Hrl, -⟩
    · isplitr; · iexact Hd0
      iexact Hrw
    ihave Hleft := memberWalArea_leftC (hG := ⟨G, atCtx L'⟩) h W' blank (srvWalDirOf dd) hpa hkey $$
      [Hrl Hp Hres Hcp Hu Hct]
    · iframe Hdur Hrl Hok Hp Hres Hcp Hu Hct
    iunfold compRowOut
    icases Hleft with (⟨%hb, Ha⟩ | ⟨%hb, Ha⟩ | ⟨%hb, Ha⟩)
    · icases compWalNone_of_freshA (hG := ⟨G, atCtx L'⟩) _ _ $$ Ha with ⟨Hrep, #Hai', Hak', Ht'⟩
      imodintro
      iexists WalAbs.none, WalFresh.none
      isplitr; · ipureintro; exact ⟨rfl, (by intro md h; cases h), Or.inr rfl⟩
      isplitl [Hrep]
      · iintro %b0
        iapply (walRepCF_none (hG := ⟨G, atCtx L'⟩) C b0 _)
        iexact Hrep
      iframe Hai' Ht'
      iunfold compLeftAK; ileft; iexact Hak'
    · icases compWalBlank_of_blankAU C (atCtx L') _ _ $$ Ha with ⟨%md', Hrep, #Hai', Hak', Ht'⟩
      imodintro
      iexists WalAbs.made md' [] 0, WalFresh.unsaved md'
      isplitr; · ipureintro; exact ⟨rfl, (by intro md h; cases h), Or.inl ⟨md', rfl⟩⟩
      iframe Hrep Hai' Ht'
      iunfold compLeftAK; iright; ileft; iexact Hak'
    · icases compWalNone_of_unnamedA (atCtx L') _ _ $$ Ha with ⟨Hrep, #Hai', Hak', Ht'⟩
      imodintro
      iexists WalAbs.none, WalFresh.none
      isplitr; · ipureintro; exact ⟨rfl, (by intro md h; cases h), Or.inr rfl⟩
      isplitl [Hrep]
      · iintro %b0
        iapply (walRepCF_none (hG := ⟨G, atCtx L'⟩) C b0 _)
        iexact Hrep
      iframe Hai' Ht'
      iunfold compLeftAK; iright; iright; ileft; iexact Hak'
  · -- area D: the torn blank WAL
    icases WalFs.dirDurable_crash_keep h.W W' h.r $$ Hcw Hd0 with ⟨Hcw, #Hdur⟩
    have hsplit : Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 ⊢
        Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) (1 : Qp).half ∗
          Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.dir) (1 : Qp).half := by
      rw [hkey]
      have h2 := (Fs.osCallPerm_split (L := atCtx L') (Fs.callKey h.R h.r) (1 : Qp).half (1 : Qp).half).1
      rwa [Qp.half_add_half] at h2
    icases hsplit $$ Hcp with ⟨Hcr1, Hcd⟩
    ihave Hfh : walFilesH (hG := ⟨G, atCtx L'⟩) { h.toWalA with W := W' } $$ [Hu Hcd]
    · iunfold walFilesH
      isplitl [Hu]; · iexact Hu
      iexact Hcd
    ihave Hak := Perennial.EtcdGrove.Robust.walAreaTornAK_crash (hG := ⟨G, atCtx L'⟩) h.toWalA W'
      (srvWalDirOf dd) hpa $$ [Hres Hp Hcr1 Hfh]
    · isplitr [Hfh]
      · iframe Hok Hdur Hp Hres Hcr1
      iexact Hfh
    imodintro
    iunfold compRowOut
    iexists WalAbs.made md [] 0, WalFresh.unsaved md
    isplitr; · ipureintro; exact ⟨rfl, (by intro md' h; cases h), Or.inl ⟨md, rfl⟩⟩
    isplitl [Hcw Htorn]
    · iintro %b0
      iapply walRepCF_torn_crash (hG := ⟨G, atCtx L'⟩) C b0 h.toWalA W' md
      iframe Hcw Htorn
    isplitr
    · iunfold Perennial.EtcdGrove.Robust.walAreaInv
      iunfold WalFs.walAreaOk at Hok
      icases Hok with ⟨#Hwi, -, #Hsh2, -⟩
      iframe Hwi Hsh2 Hdur
    isplitl [Hak]
    · iunfold compLeftAK; iright; iright; iright; iexact Hak
    iexact Hct

end rows

section laws

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **A first start's non-area rows, regenerated at the next generation** (Q2, as B4-F0, `MemberFirstF0.lean`): from the
keep's ids row (`compIdsK`'s not-born arm: the prefix's well-formedness, its invariant, the node's boot fact), the
cluster's id issuer (`clusterFacts`' `idClusterInv`) and the id issuer's crash start: the prefix's invariant at the
next generation (`idPfxInv_crash`), a fresh incarnation key (`idIncarnation_alloc`) and fresh store names
(`newServerNames_alloc`). -/
theorem compRestF_regen (L L' : GooseLocalGS etcdDistGF) (C : MemberCl) (id : w64)
    (hpok : idPfxOk (idPfxOf (W16 (uint.Z id)))) :
    ⊢ memberCrash.memberClusterFacts (hG := ⟨G, atCtx L⟩) C -∗
      idPfxInv (hG := ⟨G, atCtx L⟩) C.gen (idPfxOf (W16 (uint.Z id))) -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) ={⊤}=∗
      compRestF (hG := ⟨G, atCtx L'⟩) C id := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L'⟩
  iintro #Hcf #Hpi #Hnbg Hic
  iunfold memberCrash.memberClusterFacts at Hcf
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨-, #Hidc, -⟩
  imod (idPfxInv_crash (Gg := G) (atCtx L) (atCtx L') (semL := sem) (semL' := sem) C.gen
      (idPfxOf (W16 (uint.Z id)))) $$ Hpi Hic with Hpfx
  imod newServerNames_alloc (GF := etcdDistGF) with ⟨%γs, %cok, %rev, Hidx, Hcok, Hrev⟩
  imod (idIncarnation_alloc (GF := etcdDistGF) _ _ _ _ _ srvFloorFacts (idPfxOf (W16 (uint.Z id))) γs.slog ⊤
      CoPset.subseteq_top hpok) $$ Hidc with ⟨%inc, Hent, Hwt, Hkf⟩
  imodintro
  iunfold compRestF
  iexists inc, γs.slog, γs, cok, rev
  isplitr; · ipureintro; rfl
  isplitl [Hent Hkf]
  · isplitl [Hent]; · iexact Hent
    isplitl [Hkf]; · iexact Hkf
    iexact Hnbg
  isplitl [Hwt]; · iexact Hwt
  isplitl [Hidx Hcok Hrev]
  · isplitl [Hidx]; · iexact Hidx
    isplitl [Hcok]; · iexact Hcok
    iexact Hrev
  iright; iexact Hpfx

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
