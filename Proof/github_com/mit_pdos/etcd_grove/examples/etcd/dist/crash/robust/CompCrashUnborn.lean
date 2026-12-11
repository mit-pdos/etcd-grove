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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalCreateOps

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

/-- **The not-born arm's resource, unfolded** (`compX.unborn`; finding 9 (a): raft's initial state, or its receipt's
lent half). -/
theorem compX_unborn_split (C : MemberCl) (id : w64) (c : Perennial.EtcdGrove.Robust.DataN)
    (g : Perennial.EtcdGrove.Robust.DataG) (γrl : GName) :
    (compX (GF := GF) C id c g γrl).unborn ⊢
      (raftState C.γ.cl id RaftState.init ∨ ghostVar γrl (1 : Qp).half true) ∗
      ∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗
        (ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, Perennial.EtcdGrove.Robust.dataPin g.γps γk) :=
  .rfl

/-- **The not-born arm's raft state** (`compX.unborn`'s first conjunct, finding 9 (a): `raftState init` or the
receipt's lent half; the snapshot map's part dropped). -/
theorem compX_unborn_raft (C : MemberCl) (id : w64) (c : Perennial.EtcdGrove.Robust.DataN)
    (g : Perennial.EtcdGrove.Robust.DataG) (γrl : GName) :
    (compX (GF := GF) C id c g γrl).unborn ⊢
      raftState C.γ.cl id RaftState.init ∨ ghostVar γrl (1 : Qp).half true := by
  iintro H
  icases compX_unborn_split C id c g γrl $$ H with ⟨H, -⟩
  iexact H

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
    icases Hbody with ⟨%jd, %J, %i0, %Dl, %Dc, %x, %no, -, Hb, -⟩
    iapply dataBorn_fresh c.γf q b $$ [Hb Hf]
    iframe Hb Hf
  | ropen γo n =>
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    icases Hbody with ⟨%jd, %J, %i0, %Dl, %Dc, %x, -, Hb, -⟩
    iapply dataBorn_fresh c.γf q b $$ [Hb Hf]
    iframe Hb Hf
  | ren j =>
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    icases Hbody with ⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %xr, %er, -, Hb, -⟩
    iapply dataBorn_fresh c.γf q b $$ [Hb Hf]
    iframe Hb Hf
  | live j dur m =>
    iexfalso
    cases dur
    · simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
      icases Hbody with ⟨%jd, %J, %i0, %is, %Dl, %Dc, %Ds, %x, %xs, %xr, %er, %n, -, Hb, -⟩
      iapply dataBorn_fresh c.γf q b $$ [Hb Hf]
      iframe Hb Hf
    · simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
      icases Hbody with ⟨%jd, %J, %is, %Ds, %x, -, Hb, -⟩
      iapply dataBorn_fresh c.γf q b $$ [Hb Hf]
      iframe Hb Hf

/-- (#92 item 4, gap 5) **The data body before the birth names a data directory other than its WAL root** (`dataDirs`'
`c.dd ≠ c.rw`, at all three pre-birth phases): what the next generation's `compDiskF` states. -/
theorem dataBodyAt_unbornRw [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl GF) (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh)
    (hph : ph = .first ∨ ph = .opened ∨ ph = .moved) :
    Perennial.EtcdGrove.Robust.dataBodyAt c cl g d ph ⊢ ⌜c.dd ≠ c.rw⌝ := by
  rcases hph with rfl | rfl | rfl
  · simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    iintro (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, -, -, -, -, Hd, -⟩ | HL)
    · iunfold Perennial.EtcdGrove.Robust.dataDirsF at Hd
      icases Hd with ⟨%h, -⟩
      ipureintro; exact h.2.1
    · iunfold Perennial.EtcdGrove.Robust.dataFirstLeft at HL
      icases HL with ⟨%blank, %jd, %js, %hs, %b, %hp, -⟩
      ipureintro; exact hp.2.2.1
  · simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b, %x, -, -, -, Hd, -⟩
    iunfold Perennial.EtcdGrove.Robust.dataDirs at Hd
    icases Hd with ⟨%h, -⟩
    ipureintro; exact h.2.1
  · simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b, %x, -, -, -, Hd, -⟩
    iunfold Perennial.EtcdGrove.Robust.dataDirs at Hd
    icases Hd with ⟨%h, -⟩
    ipureintro; exact h.2.1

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
        (⌜blank = false⌝ ∨ (⌜blank = true⌝ ∗ WalFs.walNamed (W := h.W) h.dir i)) ∗
        Perennial.EtcdGrove.Robust.walPreOk h.toWalA)) ∨
    (∃ md : WalMeta, WalFs.dirDurable (W := h.W) h.r ∗
      ∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK h.toWalA id cid i σ [] false ∗
        ⌜md = walMetaEnc id cid⌝ ∗ Perennial.EtcdGrove.Robust.walPreLone h.toWalA))

/-- (hKBnone (C′), 2026-12-10) **A crash-made WAL row with the lineage witness**: at an unsaved phase, the WAL at
rest at every backend phase (the shot side inside); or under `Pn`, the unshot witness, which the WAL at rest takes back
at a backend phase `.none` admits (the caller reads that phase off the carry with the witness: `dataCarry_normTie`). -/
def compRowKB (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF) (a : WalA GF) (w' : WalAbs)
    (k' : WalFresh) (Pn : Prop) : IProp GF :=
  iprop((⌜∃ md, k' = .unsaved md⌝ ∗ ∀ b : DbFresh, walRepCF C KBn KBs b a w') ∨
    (⌜Pn⌝ ∗ KBn ∗ ∀ b : DbFresh, ⌜Perennial.EtcdGrove.Robust.phaseOk C .none b⌝ -∗ KBn -∗ walRepCF C KBn KBs b a w'))

/-- **A crash-made fresh disk's WAL rows** (`compDiskF`'s WAL part and `compLeftRows`' area part), at an unsaved phase or
`.none`, at every backend phase (`compDiskF`'s `phaseOk` at `.none` is the caller's). (hKBnone (C′)) With the lineage
witness, `compRowKB`. -/
def compRowOut (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF) (a : WalA GF) (dd : GoString) :
    IProp GF :=
  iprop(∃ (w' : WalAbs) (k' : WalFresh),
    ⌜w'.fresh? = some k' ∧ (∀ md, k' ≠ .pending md) ∧ ((∃ md, k' = .unsaved md) ∨ k' = .none)⌝ ∗
    compRowKB C KBn KBs a w' k' True ∗ Perennial.EtcdGrove.Robust.walAreaInv a ∗ compLeftAK a dd ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)))

/-- (F12 T6, F2) **`compRowU`'s named rows**: a named clean WAL with nothing saved (`blank = true`), or area D's torn
blank files. The boot's named mark with the backend-removed flag unshot leaves the fresh store only these
(`walFreshK_row_named`), whose crash keeps an unsaved WAL (`compUnbornRowN_crash`). -/
def compRowUN (h : WalH GF) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop((∃ (i : Nat) (o : Option WalDur),
      ⌜(∀ d0, o = some d0 → walNoSaveD d0) ∧ o.isSome = true⌝ ∗
      WalFs.dirDurable (W := h.W) h.r ∗
      (WalFs.walDirIsI (W := h.W) h.dir i o ∗ (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗
        (⌜true = false⌝ ∨ (⌜true = true⌝ ∗ WalFs.walNamed (W := h.W) h.dir i)) ∗
        Perennial.EtcdGrove.Robust.walPreOk h.toWalA)) ∨
    (∃ md : WalMeta, WalFs.dirDurable (W := h.W) h.r ∗
      ∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK h.toWalA id cid i σ [] false ∗
        ⌜md = walMetaEnc id cid⌝ ∗ Perennial.EtcdGrove.Robust.walPreLone h.toWalA))

/-- (F12 T6, F2) **`compRowOut` with the `.none` outcome under `Pn`** (`compCrash_unbornF`'s data-crash output: `Pn` the
backend's `phaseOk C .none b`, or `False` from a named row). -/
def compRowOutP (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF) (a : WalA GF) (dd : GoString)
    (Pn : Prop) : IProp GF :=
  iprop(∃ (w' : WalAbs) (k' : WalFresh),
    ⌜w'.fresh? = some k' ∧ (∀ md, k' ≠ .pending md) ∧ ((∃ md, k' = .unsaved md) ∨ k' = .none)⌝ ∗
    compRowKB C KBn KBs a w' k' Pn ∗ Perennial.EtcdGrove.Robust.walAreaInv a ∗ compLeftAK a dd ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)))

theorem compRowKB_mono (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF) (a : WalA GF) (w' : WalAbs)
    (k' : WalFresh) (Pn Pn' : Prop) (hP : Pn → Pn') : compRowKB C KBn KBs a w' k' Pn ⊢ compRowKB C KBn KBs a w' k' Pn' := by
  unfold compRowKB
  iintro (⟨%hu, Hr⟩ | ⟨%hp, HKn, Hr⟩)
  · ileft; iframe Hr; ipureintro; exact hu
  · iright; iframe HKn Hr; ipureintro; exact hP hp

theorem compRowOut_P (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF) (a : WalA GF) (dd : GoString)
    (Pn : Prop) (hP : Pn) : compRowOut C KBn KBs a dd ⊢ compRowOutP C KBn KBs a dd Pn := by
  unfold compRowOut compRowOutP
  iintro ⟨%w', %k', ⟨%h1, %h2, %h3⟩, Hr, Hai, Hak, Ht⟩
  iexists w', k'
  isplitr; · ipureintro; exact ⟨h1, h2, h3⟩
  iframe Hai Hak Ht
  iapply compRowKB_mono C KBn KBs a w' k' True Pn (fun _ => hP) $$ Hr

theorem compRowOutP_mono (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF) (a : WalA GF) (dd : GoString)
    (Pn Pn' : Prop) (hP : Pn → Pn') : compRowOutP C KBn KBs a dd Pn ⊢ compRowOutP C KBn KBs a dd Pn' := by
  unfold compRowOutP
  iintro ⟨%w', %k', ⟨%h1, %h2, %h3⟩, Hr, Hai, Hak, Ht⟩
  iexists w', k'
  isplitr; · ipureintro; exact ⟨h1, h2, h3⟩
  iframe Hai Hak Ht
  iapply compRowKB_mono C KBn KBs a w' k' Pn Pn' hP $$ Hr

/-- **The WAL at rest at a not-born, not-pending phase is a row `compRowU`** (with the area root's durability): absent or
clean with nothing saved at `blank = false`, or the torn blank files (area D). -/
theorem walRepC_row (h : WalH GF) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k)
    (hnp : ∀ md, k ≠ .pending md) :
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) ∗
      Perennial.EtcdGrove.Robust.walPreOk h.toWalA ∗ walRepC h.toWalA w ⊢
      compRowU h := by
  letI := h.ext; letI := h.semOk; letI := h.has
  rcases w with _ | ⟨md, _ | ⟨c0, H⟩, m⟩
  · simp only [walRepC]
    iintro ⟨#Hd0, #Hpo, ⟨%i, %o, Hd, %ho, Hcl⟩⟩
    iunfold compRowU
    ileft
    iexists false, i, o
    isplitr; · ipureintro; exact ⟨ho, by simp⟩
    isplitr; · iexact Hd0
    isplitl [Hd]; · iexact Hd
    isplitl [Hcl]; · iexact Hcl
    iframe Hpo; ileft; ipureintro; rfl
  · simp only [walRepC]
    iintro ⟨#Hd0, #Hpo, %hm, (⟨%i, %d0, Hd, #Hcl, %hnd⟩ | ⟨%i, %σ, %id, %cid, Hf, %hmd, #Hpl⟩)⟩
    · iunfold compRowU
      ileft
      iexists false, i, some d0
      isplitr; · ipureintro; exact ⟨fun d1 h1 => by cases h1; exact hnd.1, by simp⟩
      isplitr; · iexact Hd0
      isplitl [Hd]; · iunfold WalFs.walDiskAtI at Hd; iexact Hd
      isplitr; · iright; iexact Hcl
      iframe Hpo; ileft; ipureintro; rfl
    · iunfold compRowU
      iright
      iexists md
      isplitr; · iexact Hd0
      iexists i, σ, id, cid
      iframe Hf Hpl; ipureintro; exact hmd
  · exfalso
    cases m with
    | zero =>
      simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk
      exact hnp _ hk.symm
    | succ m => simp [Perennial.EtcdGrove.Robust.WalAbs.fresh?] at hk

/-- **The WAL store's fresh arm at the crash** (`walFreshK_rest`, keeping the minted mark's `walNamed`): the area's crash
token, and the row `compRowU` (a minted blank WAL at `blank = true`, named at its incarnation), or `Discard`'s window on
a torn WAL (`walUnnTornAt`, tornstore task (i)) or the unnamed WAL at `.none` (`walUnnPE`, unpinned, pinned or probed at
`(2, _)`: #92 tornwin stage 2), as `walNoneU` with the area root's durability (#92 tornwin). -/
theorem walFreshK_row (h : WalH GF) (γk γhw γnm γds : GName) (w : WalAbs)
    (hnp : ∀ k, w.fresh? = some k → ∀ md, k ≠ .pending md) :
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) ∗
      Perennial.EtcdGrove.Robust.walFreshK h.toWalA γk γhw γnm γds w ⊢
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ∗
        (compRowU h ∨ (WalFs.dirDurable (W := h.W) h.r ∗ Perennial.EtcdGrove.Robust.walNoneU h.toWalA)) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨#Hd0, Hf⟩
  iunfold Perennial.EtcdGrove.Robust.walFreshK at Hf
  icases Hf with ⟨%k, %hk, -, Ht, #Hpo, (⟨Hc, -, -⟩ | ⟨%i, %b, %ic, -, -, Hc, -⟩ | ⟨%i, %ic, %b, %t, -, -, Hc, -⟩)⟩
  · iframe Ht
    iunfold Perennial.EtcdGrove.Robust.walUnpinC at Hc
    icases Hc with (⟨-, Hc⟩ | ⟨%i, Hm, Hc, %hw⟩ | ⟨-, %i, Hc⟩)
    rotate_right
    · -- (#92 tornwin stage 2) the unnamed WAL at `.none`, unpinned
      iright
      iframe Hd0
      iapply Perennial.EtcdGrove.Robust.walUnnP_U h.toWalA i w
      iexact Hc
    · ileft
      iapply walRepC_row h w k hk (hnp k hk)
      iframe Hd0 Hpo Hc
    · obtain ⟨md, rfl⟩ := hw
      iunfold Perennial.EtcdGrove.Robust.walMintedAt at Hm
      icases Hm with ⟨-, #Hn⟩
      isimp only [Perennial.EtcdGrove.Robust.walRestAt, Perennial.EtcdGrove.Robust.walNilAt] at Hc
      icases Hc with ⟨-, (⟨%d0, Hd, #Hcl, %hnd⟩ | ⟨%σ, %id, %cid, Hf, %hmd, #Hpl⟩)⟩
      · ileft
        iunfold compRowU
        ileft
        iexists true, i, some d0
        isplitr; · ipureintro; exact ⟨fun d1 h1 => by cases h1; exact hnd.1, fun _ => rfl⟩
        isplitr; · iexact Hd0
        isplitl [Hd]; · iunfold WalFs.walDiskAtI at Hd; iexact Hd
        isplitr; · iright; iexact Hcl
        iframe Hpo; iright; isplitr; · ipureintro; rfl
        iexact Hn
      · ileft
        iunfold compRowU
        iright
        iexists md
        isplitr; · iexact Hd0
        iexists i, σ, id, cid
        iframe Hf Hpl; ipureintro; exact hmd
  · iframe Ht
    icases Perennial.EtcdGrove.Robust.walFreshPin_restW h.toWalA i b ic w $$ Hc with (Hc | ⟨%md, %hw, Hc⟩ | Hc)
    · ileft
      iapply walRepC_row h w k hk (hnp k hk)
      iframe Hd0 Hpo Hc
    · iright
      iframe Hd0
      iapply Perennial.EtcdGrove.Robust.walUnnTornAt_U h.toWalA i md
      iexact Hc
    · iright
      iframe Hd0
      iapply Perennial.EtcdGrove.Robust.walUnnP_U h.toWalA i w
      iexact Hc
  · iframe Ht
    icases Perennial.EtcdGrove.Robust.walProbeC_restU h.toWalA i b ic t w $$ Hc with (Hc | Hc)
    · ihave Hc := (Perennial.EtcdGrove.Robust.walRepC_restAt h.toWalA w k hk).2 $$ [Hc]
      · iexists i; iexact Hc
      ileft
      iapply walRepC_row h w k hk (hnp k hk)
      iframe Hd0 Hpo Hc
    · iright
      iframe Hd0
      iapply Perennial.EtcdGrove.Robust.walUnnP_U h.toWalA i w
      iapply Perennial.EtcdGrove.Robust.walUnnPT_E
      iexact Hc

/-- (F12 T6) A minted store's WAL at rest at its named incarnation is a named row. -/
theorem mintedRest_rowN (h : WalH GF) (i : Nat) (w : WalAbs) (hw : ∃ md, w = .made md [] 0) :
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) ∗
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walNamed (W := h.W) h.dir i) ∗
      Perennial.EtcdGrove.Robust.walRestAt h.toWalA i w ∗ Perennial.EtcdGrove.Robust.walPreOk h.toWalA ⊢
      compRowUN h := by
  letI := h.ext; letI := h.semOk; letI := h.has
  obtain ⟨md, rfl⟩ := hw
  iintro ⟨#Hd0, #Hn, Hc, #Hpo⟩
  isimp only [Perennial.EtcdGrove.Robust.walRestAt, Perennial.EtcdGrove.Robust.walNilAt] at Hc
  icases Hc with ⟨-, (⟨%d0, Hd, #Hcl, %hnd⟩ | ⟨%σ, %id, %cid, Hf, %hmd, #Hpl⟩)⟩
  · iunfold compRowUN
    ileft
    iexists i, some d0
    isplitr; · ipureintro; exact ⟨fun d1 h1 => by cases h1; exact hnd.1, rfl⟩
    isplitr; · iexact Hd0
    isplitl [Hd]; · iunfold WalFs.walDiskAtI at Hd; iexact Hd
    isplitr; · iright; iexact Hcl
    iframe Hpo; iright; isplitr; · ipureintro; rfl
    iexact Hn
  · iunfold compRowUN
    iright
    iexists md
    isplitr; · iexact Hd0
    iexists i, σ, id, cid
    iframe Hf Hpl; ipureintro; exact hmd

/-- (F12 T6, F2; #84 7579284874) **The fresh store with the boot's named mark and the backend-removed flag unshot is a
named row**: the unminted mark (unpinned, probed) is refuted by the mark (`walNoNamedG_mark`); every pin by
`walNmC_pin_named` (a pin is made by `Exist`, unminted, or by `Discard`/`Create`'s rename, after the removal's shot);
the minted unpinned and probed states hold the WAL at rest at the mark's named incarnation (`mintedRest_rowN`). -/
theorem walFreshK_row_named (h : WalH GF) (γk γhw γnm γds : GName) (w : WalAbs) (j : Nat) :
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) ∗
      Perennial.EtcdGrove.Robust.walFreshK h.toWalA γk γhw γnm γds w ∗
      Perennial.EtcdGrove.Robust.walNamedMark γnm j ∗ Perennial.EtcdGrove.Robust.walRmNot γds ⊢
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ∗ compRowUN h := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨#Hd0, Hf, #Hm, Hrn⟩
  iunfold Perennial.EtcdGrove.Robust.walFreshK at Hf
  icases Hf with ⟨%k, %hk, -, Ht, #Hpo, (⟨Hc, -, -⟩ | ⟨%i, %b, %ic, -, -, -, Hnm⟩ | ⟨%i, %ic, %b, %t, -, -, Hc, Hnm⟩)⟩
  · iframe Ht
    iunfold Perennial.EtcdGrove.Robust.walUnpinC at Hc
    icases Hc with (⟨Hnn, -⟩ | ⟨%i, Hmi, Hc, %hw⟩ | ⟨Hnn, -⟩)
    · iexfalso
      iapply Perennial.EtcdGrove.Robust.walNoNamedG_mark γnm j
      iframe Hnn Hm
    · iunfold Perennial.EtcdGrove.Robust.walMintedAt at Hmi
      icases Hmi with ⟨-, #Hn⟩
      iapply mintedRest_rowN h i w hw
      iframe Hd0 Hn Hc Hpo
    · -- (#92 tornwin stage 2) the unnamed WAL at `.none`, unminted: refuted by the mark
      iexfalso
      iapply Perennial.EtcdGrove.Robust.walNoNamedG_mark γnm j
      iframe Hnn Hm
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walNmC_pin_named h.toWalA γnm γds i j b ic w
    iframe Hm Hrn Hnm
  · iframe Ht
    isimp only [Perennial.EtcdGrove.Robust.walNmC] at Hnm
    icases Hnm with (Hnn | ⟨Hmi, %hh⟩)
    · iexfalso
      iapply Perennial.EtcdGrove.Robust.walNoNamedG_mark γnm j
      iframe Hnn Hm
    · iunfold Perennial.EtcdGrove.Robust.walMintedAt at Hmi
      icases Hmi with ⟨-, #Hn⟩
      icases Perennial.EtcdGrove.Robust.walProbeC_restU h.toWalA i b ic t w $$ Hc with (Hc | Hc)
      · iapply mintedRest_rowN h i w hh.2
        iframe Hd0 Hn Hc Hpo
      · -- (#92 tornwin stage 2) the probe at `(2, 0)` holds `.none`, against the minted `.made`
        iexfalso
        iunfold Perennial.EtcdGrove.Robust.walUnnPT at Hc
        icases Hc with ⟨%id, %cid, -, Hc⟩
        iunfold Perennial.EtcdGrove.Robust.walUnnP at Hc
        icases Hc with ⟨%hw, -⟩
        obtain ⟨md, hmd⟩ := hh.2
        rw [hw] at hmd; cases hmd

/-- (F12, for `compCrashCreated.law`; S0 R9 arm (iii′)) **The store at `Create`'s shot, with `Create`'s history held by
the slot, is its open arm at `h`, unsaved, with a server's metadata**: the closed arm's quarter and the fresh arm are
refuted by the shot (`walHdl_QS`, `walFreshK_hdlS`); in the open arm (at `h`, `walHdl_SS`), `w = .none`'s directory
fragment (`walNoSaveF0I h false`) and the closed form of `made md [] 0` (`walNoSaveF0I h true`) are refuted by the
opened WAL's history (`walHistH_dirIsI_excl`); the two forms left, lent (`walLentAt h md 0`) and opened
(`walNoSaveF1 h true`, the store holding a history of its own, which is dropped), give the metadata. A pending `w`
(`k = .pending`) is excluded by `hnp`. -/
theorem compCreated_row (a : WalA GF) (γk γhw γhw2 γnm γds : GName) (h : WalH GF) (ha : h.toWalA = a) (w : WalAbs)
    (k : WalFresh) (hk : w.fresh? = some k) (hnp : ∀ md, k ≠ .pending md) :
    Perennial.EtcdGrove.Robust.walRepR a γk γhw γhw2 γnm γds w ∗ Perennial.EtcdGrove.Robust.walHdlS γhw h ∗
      walHistH h [] true ∗ Perennial.EtcdGrove.Robust.walHdlQ γhw2 ⊢
      ⌜(∃ md, k = .unsaved md) ∧ ∃ id cid : w64, h.md = walMetaEnc id cid⌝ ∗
        Perennial.EtcdGrove.Robust.walPreOk h.toWalA ∗ walHistH h [] true ∗
        Perennial.EtcdGrove.Robust.walHdlQ γhw2 := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨Hr, #Hs, HH, Hq2⟩
  iunfold Perennial.EtcdGrove.Robust.walRepR at Hr
  icases Hr with (⟨%iw, %Hs', %dr, %ic, -, -, Hq, -⟩ | ⟨%h', Hcur, %ha', Hrep⟩ | ⟨Hf, -⟩)
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdl_QS γhw h
    iframe Hq Hs
  rotate_left
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walFreshK_hdlS a γk γhw γnm γds w h
    iframe Hf Hs
  iunfold Perennial.EtcdGrove.Robust.walHdlCur at Hcur
  icases Hcur with (⟨#Hs', -⟩ | ⟨%h0, -, #Hs2⟩)
  rotate_left
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdl_QS γhw2 h' $$ [Hq2 Hs2]
    iframe Hq2 Hs2
  ihave %he := Perennial.EtcdGrove.Robust.walHdl_SS γhw h h' (ha.trans ha'.symm) $$ [Hs Hs']
  · iframe Hs Hs'
  subst he
  ihave Hrep := Perennial.EtcdGrove.Robust.walRepK_rep γk γhw2 h w $$ Hrep
  iframe Hq2
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · -- `.none`: the directory's fragment against the opened WAL's history
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.walRep]
    icases Hrep with ⟨%i, %o, Hd⟩
    iunfold walNoSaveF0I at Hd
    icases Hd with ⟨Hd, -⟩
    iapply walHistH_dirIsI_excl h [] true h.dir i o $$ HH Hd
  · simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk
    simp only [Perennial.EtcdGrove.Robust.walRep]
    icases Hrep with ⟨%hm, #Hpo, (⟨%i, %d, Hd, -⟩ | ⟨Hf1, %hmd⟩ | Hl)⟩
    · -- closed, not lent: the directory's fragment against the opened WAL's history
      iexfalso
      iunfold walNoSaveF0I at Hd
      icases Hd with ⟨Hd, -⟩
      iapply walHistH_dirIsI_excl h [] true h.dir i (some d) $$ HH Hd
    · -- opened by the store (`walNoSaveF1`): its metadata
      iunfold walNoSaveF1 at Hf1
      icases Hf1 with ⟨-, -, %hf⟩
      iframe HH Hpo
      ipureintro; exact ⟨⟨md, hk.symm⟩, hf.2⟩
    · -- lent (`Create`'s store step)
      iunfold Perennial.EtcdGrove.Robust.walLentAt at Hl
      icases Hl with ⟨-, %hl⟩
      obtain ⟨hmd, id, cid, hid⟩ := hl
      iframe HH Hpo
      ipureintro; exact ⟨⟨md, hk.symm⟩, id, cid, hmd.trans hid⟩
  · exfalso
    cases m with
    | zero =>
      simp only [Perennial.EtcdGrove.Robust.WalAbs.fresh?, Option.some.injEq] at hk
      exact hnp _ hk.symm
    | succ m => simp [Perennial.EtcdGrove.Robust.WalAbs.fresh?] at hk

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
theorem compWalBlank_of_blankAU (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF) (L : GooseLocalGS GF)
    (a : WalA GF) (dir : GoString) :
    walAreaBlankA (hG := ⟨G, L⟩) a dir ⊢
      ∃ md : WalMeta, (∀ b : DbFresh, walKBU C KBn KBs b -∗ walRepCF (hG := ⟨G, L⟩) C KBn KBs b a (.made md [] 0)) ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, L⟩) a ∗ walAreaBlankAK (hG := ⟨G, L⟩) a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  iunfold walAreaBlankA at Ha
  icases Ha with ⟨%hp, ⟨#Hok, #Hdd, Hpath, Hres, Hcp, Ht⟩, ⟨%id, %cid, Hf⟩, #Hpo⟩
  icases walFilesRC_splitK a id cid walFresh [] $$ Hf with ⟨HK, %i, %d, Hd, #Hn, #Hcl, %hf⟩
  obtain ⟨hnd, -⟩ := walNoSaveD_of_facts hf.1 hf.2.1 hf.2.2
  iexists d.metadata
  isplitl [Hd]
  · iintro %b0 HKb
    simp only [walRepCF]
    isplitr; · ipureintro; simp
    isplitr; · iexact Hpo
    ileft; iexists i, d
    isplitl [Hd]; · iexact Hd
    isplitr; · iexact Hcl
    isplitr; · ipureintro; exact ⟨hnd, rfl⟩
    ileft; iframe Hn HKb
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
    (KBn KBs : IProp GF) (dd : GoString)
    (hpa : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (hr : (h.r, h.jr) ∈ h.R) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
      WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
      WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
      Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
      Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗ compRowU h -∗ KBn ={⊤}=∗
      compRowOut (hG := ⟨G, atCtx L'⟩) C KBn KBs { h.toWalA with W := W' } dd := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcw Hu Hct #Hok Hres Hp Hcp Hrow HKn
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
    icases Hleft with (⟨%hb, Ha, #Hpo⟩ | ⟨%hb, Ha⟩ | ⟨%hb, Ha⟩)
    · icases compWalNone_of_freshA (hG := ⟨G, atCtx L'⟩) _ _ $$ Ha with ⟨Hrep, #Hai', Hak', Ht'⟩
      imodintro
      iexists WalAbs.none, WalFresh.none
      isplitr; · ipureintro; exact ⟨rfl, (by intro md h; cases h), Or.inr rfl⟩
      isplitl [Hrep HKn]
      · unfold compRowKB
        iright
        isplitr; · ipureintro; trivial
        iframe HKn
        iintro %b0 %_ HKn
        iapply (walRepCF_none (hG := ⟨G, atCtx L'⟩) C KBn KBs b0 _)
        iframe Hrep HKn Hpo
      iframe Hai' Ht'
      iunfold compLeftAK; ileft; iexact Hak'
    · icases compWalBlank_of_blankAU C KBn KBs (atCtx L') _ _ $$ Ha with ⟨%md', Hrep, #Hai', Hak', Ht'⟩
      imodintro
      iexists WalAbs.made md' [] 0, WalFresh.unsaved md'
      isplitr; · ipureintro; exact ⟨rfl, (by intro md h; cases h), Or.inl ⟨md', rfl⟩⟩
      iframe Hai' Ht'
      isplitl [Hrep HKn]
      · unfold compRowKB
        iright
        isplitr; · ipureintro; trivial
        iframe HKn
        iintro %b0 %hp0 HKn
        iapply Hrep
        unfold walKBU; iright; iframe HKn; ipureintro; exact hp0
      iunfold compLeftAK; iright; ileft; iexact Hak'
    · icases compWalNone_of_unnamedA (atCtx L') _ _ $$ Ha with ⟨Hrep, #Hai', Hak', Ht', #Hpo⟩
      imodintro
      iexists WalAbs.none, WalFresh.none
      isplitr; · ipureintro; exact ⟨rfl, (by intro md h; cases h), Or.inr rfl⟩
      isplitl [Hrep HKn]
      · unfold compRowKB
        iright
        isplitr; · ipureintro; trivial
        iframe HKn
        iintro %b0 %_ HKn
        iapply (walRepCF_none (hG := ⟨G, atCtx L'⟩) C KBn KBs b0 _)
        iframe Hrep HKn Hpo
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
    isplitl [Hcw Htorn HKn]
    · unfold compRowKB
      iright
      isplitr; · ipureintro; trivial
      iframe HKn
      iintro %b0 %hp0 HKn
      iapply walRepCF_torn_crash (hG := ⟨G, atCtx L'⟩) C KBn KBs b0 h.toWalA W' md
      iframe Hcw Htorn
      unfold walKBU; iright; iframe HKn; ipureintro; exact hp0
    isplitr
    · iunfold Perennial.EtcdGrove.Robust.walAreaInv
      iunfold WalFs.walAreaOk at Hok
      icases Hok with ⟨#Hwi, -, #Hsh2, -⟩
      iframe Hwi Hsh2 Hdur
    isplitl [Hak]
    · iunfold compLeftAK; iright; iright; iright; iexact Hak
    iexact Hct

/-- (F12 T6) **The named row across the file system's crash**: `compUnbornRow_crash` at `compRowUN`, whose `blank = true` row
and torn files leave an unsaved WAL (the `.none` outcome under `False`). -/
theorem compUnbornRowN_crash (L L' : GooseLocalGS GF) (h : WalH GF) (C : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp GF) (dd : GoString)
    (hpa : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (hr : (h.r, h.jr) ∈ h.R) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
      WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
      WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
      Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
      Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗ compRowUN h -∗ KBs ={⊤}=∗
      compRowOutP (hG := ⟨G, atCtx L'⟩) C KBn KBs { h.toWalA with W := W' } dd False := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcw Hu Hct #Hok Hres Hp Hcp Hrow HKs
  ihave #HshR : Fs.osSharedInv (L := atCtx L') h.R $$ []
  · iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨-, -, #Hsh, -⟩
    iexact Hsh
  imod Fs.osSharedInv_rootsOk (L := atCtx L') h.R (E := ⊤) (by simp) $$ HshR with %hRok
  have hkey := memberCrash.walDir_callKey h.R h.r h.dir h.jr hRok hr hpa.2.1
  iunfold compRowUN at Hrow
  icases Hrow with (⟨%i, %o, ⟨%ho, %hiso⟩, #Hd0, Hrw⟩ | ⟨%md, #Hd0, Htorn⟩)
  · -- area (B): named
    imod walRestRow_crash (atCtx L') h true i o ho (fun _ => hiso) W' ⊤ $$ Hcw [Hrw] with ⟨#Hdur, Hrl, -⟩
    · isplitr; · iexact Hd0
      iexact Hrw
    ihave Hleft := memberWalArea_leftC (hG := ⟨G, atCtx L'⟩) h W' true (srvWalDirOf dd) hpa hkey $$
      [Hrl Hp Hres Hcp Hu Hct]
    · iframe Hdur Hrl Hok Hp Hres Hcp Hu Hct
    iunfold compRowOutP
    icases Hleft with (⟨%hb, -⟩ | ⟨%hb, Ha⟩ | ⟨%hb, -⟩)
    · cases hb
    · icases compWalBlank_of_blankAU C KBn KBs (atCtx L') _ _ $$ Ha with ⟨%md', Hrep, #Hai', Hak', Ht'⟩
      imodintro
      iexists WalAbs.made md' [] 0, WalFresh.unsaved md'
      isplitr; · ipureintro; exact ⟨rfl, (by intro md h; cases h), Or.inl ⟨md', rfl⟩⟩
      iframe Hai' Ht'
      isplitl [Hrep HKs]
      · unfold compRowKB
        ileft
        isplitr; · ipureintro; exact ⟨md', rfl⟩
        iintro %b0
        iapply Hrep
        unfold walKBU; ileft; iexact HKs
      iunfold compLeftAK; iright; ileft; iexact Hak'
    · cases hb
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
    iunfold compRowOutP
    iexists WalAbs.made md [] 0, WalFresh.unsaved md
    isplitr; · ipureintro; exact ⟨rfl, (by intro md' h; cases h), Or.inl ⟨md, rfl⟩⟩
    isplitl [Hcw Htorn HKs]
    · unfold compRowKB
      ileft
      isplitr; · ipureintro; exact ⟨md, rfl⟩
      iintro %b0
      iapply walRepCF_torn_crash (hG := ⟨G, atCtx L'⟩) C KBn KBs b0 h.toWalA W' md
      iframe Hcw Htorn
      unfold walKBU; ileft; iexact HKs
    isplitr
    · iunfold Perennial.EtcdGrove.Robust.walAreaInv
      iunfold WalFs.walAreaOk at Hok
      icases Hok with ⟨#Hwi, -, #Hsh2, -⟩
      iframe Hwi Hsh2 Hdur
    isplitl [Hak]
    · iunfold compLeftAK; iright; iright; iright; iexact Hak
    iexact Hct

/-- (#92 item 4, gap 2) **The carry normalized to its tie stage**: the member's lifecycle half at a stage `b` admitted
at `k`, the not-born carry and D10's `.none` guard on the carry's `d'` (free at `k ≠ .none`; or the client's `KBnone`,
through `dataKBLeft_preNone`; `hdc` unused) move both halves to the carry's tie stage `b'`, admitted at `k` and tied to
`d'`. -/
theorem dataCarry_normTie (L' : GooseLocalGS GF) (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl GF) (d' : DataAbs) (k : WalFresh) (b : DbFresh)
    (hk : Perennial.EtcdGrove.Robust.phaseOk cl.C k b) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, Perennial.EtcdGrove.Robust.atCtxD L'⟩
      iprop((⌜k ≠ .none⌝ ∨ cl.KBnone) -∗
        dataFresh c.γf (1 : Qp).half b -∗ dataCarry L' c cl false d' ==∗
        ∃ b' : DbFresh, ⌜Perennial.EtcdGrove.Robust.phaseOk cl.C k b' ∧ Perennial.EtcdGrove.Robust.freshTie cl.C d' b'⌝ ∗
          dataFresh c.γf (1 : Qp).half b' ∗ dataCarry L' c cl false d' ∗ (⌜k ≠ .none⌝ ∨ cl.KBnone))) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Perennial.EtcdGrove.Robust.atCtxD L'⟩
  iintro Hn Hm Hc
  iunfold dataCarry at Hc
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hc
  icases Hc with ⟨⟨⟨%b0, Hf0, %hw⟩, HKL⟩, Hx⟩
  obtain ⟨b', hb', himp⟩ := hw
  have hL : Perennial.EtcdGrove.Robust.dataKBLeft cl d' ∗ (⌜k ≠ .none⌝ ∨ cl.KBnone) ⊢
      ⌜k ≠ .none ∨ ∀ D, d'.db = some D → D ≠ ∅ → cl.C.preCreate D⌝ := by
    iintro ⟨HKL, (%h | Hn)⟩
    · ipureintro; exact .inl h
    · ihave %hpre := Perennial.EtcdGrove.Robust.dataKBLeft_preNone cl d' $$ [HKL Hn]
      · iframe HKL Hn
      ipureintro; exact .inr hpre
  icases (and_intro hL .rfl) $$ [HKL Hn] with ⟨%hg, ⟨HKL, Hn⟩⟩
  · iframe HKL Hn
  iunfold dataFresh at Hf0 Hm
  icombine Hf0 Hm gives %hb
  obtain ⟨-, hb⟩ := hb
  simp only [Option.some.injEq] at hb
  subst hb
  imod dghostVar_update_halves (some b' : Option DbFresh) c.γf _ _ $$ Hf0 Hm
    with ⟨Hf0, Hm⟩
  imodintro
  iexists b'
  isplitr; · ipureintro; exact ⟨himp k hk hg, hb'⟩
  isplitl [Hm]; · iunfold dataFresh; iexact Hm
  iframe Hn
  iunfold dataCarry
  isimp only [Bool.false_eq_true, ↓reduceIte]
  isplitl [Hf0 HKL]
  · isplitl [Hf0]
    · iexists b'
      isplitl [Hf0]
      · iunfold dataFresh; iexact Hf0
      ipureintro; exact ⟨b', hb', fun _ h _ => h⟩
    iexact HKL
  iexact Hx

/-- (#92 tornwin, 2026-12-10; ledger "#92 tornwin") **`Discard`'s window on a torn WAL across the file system's crash**
(`compCrash_dataLeftF`'s callback `hW` at `walFreshK_row`'s second disjunct; was `I_comp_crash`'s `hTornWin`): the WAL
absent or unnamed with nothing saved (`walNoneU`) crosses to `walNoneT` (`walNoneU_crash`), which is `walRepCF … .none` at
every backend phase, at `k' = .none`; the area's rows in `walAreaTornAK` (`walAreaTornAK_crash`: the root's call
permission split, half to the WAL directory's `walFilesH`), as area D's branch of `compUnbornRow_crash`. -/
theorem compTornWinRow_crash (L L' : GooseLocalGS GF) (h : WalH GF) (C : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp GF) (dd : GoString)
    (hpa : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (hr : (h.r, h.jr) ∈ h.R) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
      WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
      WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
      Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
      Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗
      iprop(WalFs.dirDurable (W := h.W) h.r ∗ Perennial.EtcdGrove.Robust.walNoneU h.toWalA) -∗ KBn ={⊤}=∗
      compRowOut (hG := ⟨G, atCtx L'⟩) C KBn KBs { h.toWalA with W := W' } dd := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcw Hu Hct #Hok Hres Hp Hcp ⟨#Hd0, Hn⟩ HKn
  ihave #HshR : Fs.osSharedInv (L := atCtx L') h.R $$ []
  · iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨-, -, #Hsh, -⟩
    iexact Hsh
  imod Fs.osSharedInv_rootsOk (L := atCtx L') h.R (E := ⊤) (by simp) $$ HshR with %hRok
  have hkey := memberCrash.walDir_callKey h.R h.r h.dir h.jr hRok hr hpa.2.1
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
  icases Perennial.EtcdGrove.Robust.walNoneU_crash (hG := ⟨G, atCtx L'⟩) h.toWalA W' $$ [Hcw Hn] with ⟨Hnt, #Hpo'⟩
  · iframe Hcw Hn
  imodintro
  iunfold compRowOut
  iexists WalAbs.none, WalFresh.none
  isplitr; · ipureintro; exact ⟨rfl, (by intro md h; cases h), Or.inr rfl⟩
  isplitl [Hnt HKn]
  · unfold compRowKB
    iright
    isplitr; · ipureintro; trivial
    iframe HKn
    iintro %b0 %_ HKn
    simp only [walRepCF]
    iframe Hnt HKn Hpo'
  isplitr
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh2, -⟩
    iframe Hwi Hsh2 Hdur
  isplitl [Hak]
  · iunfold compLeftAK; iright; iright; iright; iexact Hak
  iexact Hct

/-- (F12, for `compCrashCreated.law`) **`Create`'s opened WAL across the file system's crash**: the history `[]` the slot
holds (named, synced from `0`: `walHistH_synced0`), with a server's metadata, crashes to its closed files at the empty
history (`walHistH_crashK`: the prefix kept is `[]`, whose facts are `walOkFrom_nil`'s), area D's form, whose row is
unsaved (the `.none` outcome under `False`), as `compUnbornRowN_crash`'s torn branch. -/
theorem compCreatedRow_crash (L L' : GooseLocalGS GF) (h : WalH GF) (C : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp GF) (Pn : Prop) (dd : GoString)
    (hpa : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (hr : (h.r, h.jr) ∈ h.R) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
      WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
      WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
      Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
      Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗
      iprop(walHistH (hG := ⟨G, atCtx L⟩) h [] true ∗ ⌜∃ id cid : w64, h.md = walMetaEnc id cid⌝ ∗
        WalFs.dirDurable (W := h.W) h.r ∗ Perennial.EtcdGrove.Robust.walPreOk h.toWalA) -∗
      (KBs ∨ (⌜Pn⌝ ∗ KBn)) ={⊤}=∗
      compRowOutP (hG := ⟨G, atCtx L'⟩) C KBn KBs { h.toWalA with W := W' } dd Pn := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcw Hu Hct #Hok Hres Hp Hcp ⟨HH, %hmd, #Hd0, #Hpo⟩ HKb
  obtain ⟨id, cid, hid⟩ := hmd
  ihave #HshR : Fs.osSharedInv (L := atCtx L') h.R $$ []
  · iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨-, -, #Hsh, -⟩
    iexact Hsh
  imod Fs.osSharedInv_rootsOk (L := atCtx L') h.R (E := ⊤) (by simp) $$ HshR with %hRok
  have hkey := memberCrash.walDir_callKey h.R h.r h.dir h.jr hRok hr hpa.2.1
  icases WalFs.dirDurable_crash_keep h.W W' h.r $$ Hcw Hd0 with ⟨Hcw, #Hdur⟩
  icases walHistH_synced0 h [] true $$ HH with ⟨HH, #H0⟩
  -- (#92 D22 part 3, item 6, A1) the new generation's start entry, lone (`walPreLone_of_entry`)
  icases walHistH_nil_preH_crash h W' $$ [Hcw HH] with ⟨Hcw, HH, %H1, #Hp1, Ho⟩
  · iframe Hcw HH
  icases Perennial.EtcdGrove.Robust.walPreLone_of_entry h.toWalA W' H1 $$ [Ho] with #Hpl'
  · iframe Hpo; isplitr [Ho]
    · iexact Hp1
    iexact Ho
  icases Perennial.EtcdGrove.Robust.walHistH_crashK h W' [] 0 id cid hid $$ [Hcw HH] with ⟨-, %j, %hj, Hf⟩
  · iframe Hcw HH H0
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  obtain ⟨hs, h1, h2, h3⟩ := Perennial.EtcdGrove.Robust.walOkFrom_nil 0 (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hs
  have hpre : walRead (([] : WalHist).take 0) = some σ ∧ walCommitLe (([] : WalHist).take 0) ∧
      walCommitMono (([] : WalHist).take 0) ∧ walIdxLe (2 ^ 61 - 1) (([] : WalHist).take 0) := ⟨hσ, h1, h2, h3⟩
  ihave HK := Hf $$ %σ %hpre
  isimp only [List.take_zero] at HK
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
  iunfold compRowOutP
  iexists WalAbs.made (walMetaEnc id cid) [] 0, WalFresh.unsaved (walMetaEnc id cid)
  isplitr; · ipureintro; exact ⟨rfl, (by intro md' h; cases h), Or.inl ⟨_, rfl⟩⟩
  isplitl [HK HKb]
  · unfold compRowKB
    icases HKb with (HKs | ⟨%hpn, HKn⟩)
    · ileft
      isplitr; · ipureintro; exact ⟨_, rfl⟩
      iintro %b0
      simp only [walRepCF]
      isplitr; · ipureintro; trivial
      isplitr; · iapply Perennial.EtcdGrove.Robust.walPreOk_of_lone; iexact Hpl'
      iright
      iexists 0, σ, id, cid
      iframe HK Hpl'
      isplitr; · ipureintro; rfl
      unfold walKBU; ileft; iexact HKs
    · iright
      isplitr; · ipureintro; exact hpn
      iframe HKn
      iintro %b0 %hp0 HKn
      simp only [walRepCF]
      isplitr; · ipureintro; trivial
      isplitr; · iapply Perennial.EtcdGrove.Robust.walPreOk_of_lone; iexact Hpl'
      iright
      iexists 0, σ, id, cid
      iframe HK Hpl'
      isplitr; · ipureintro; rfl
      unfold walKBU; iright; iframe HKn; ipureintro; exact hp0
  isplitr
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh2, -⟩
    iframe Hwi Hsh2 Hdur
  isplitl [Hak]
  · iunfold compLeftAK; iright; iright; iright; iexact Hak
  iexact Hct

/-- (F12, for `compCrashCreated.law`; S0 R9 arm (iii′)) **The store at `Create`'s shot crashes to a named, unsaved
WAL**: with the slot's arm (iii′) components (the shot handle `h`, the history `[]` `Create` made, which nobody appends
to before `newRaftNode`), the store's representation is its open arm at `h` (the closed arm's `walHdlQ` and the fresh
arm are refuted by the shot: `walHdl_QS`, `walFreshK_hdlS`), at `w = .made md [] 0` (`w = .none`, i.e. `k = .none`, is
refuted: `walRep h .none`'s directory fragment `walNoSaveF0I h false` against the open handle's history `walHistH h []
true`; so is the closed form `walNoSaveF0I h true`; the lent form `walLentAt h md 0` and the opened form `walNoSaveF1 h
true` give the metadata): `compCreated_row`. The crash keeps the empty history, named (`Create`'s parent fsync,
wal.go:268, before the shot: `walHistH`'s `walNamed`), so the next generation's row is `.unsaved` only
(`compCreatedRow_crash`). -/
theorem compCrash_walCreated (L L' : GooseLocalGS GF) (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF)
    (Pn : Prop) (a : WalA GF)
    (γk γhw γhw2 γnm γds : GName) (h : WalH GF) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k)
    (hnp : ∀ md, k ≠ .pending md) (dd : GoString)
    (hpa : h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir)
    (hr : (h.r, h.jr) ∈ h.R) (W' : WalFs.WalGS GF) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
      WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
      WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗ Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
      Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗
      Perennial.EtcdGrove.Robust.walRepR (hG := ⟨G, atCtx L⟩) a γk γhw γhw2 γnm γds w -∗
      Perennial.EtcdGrove.Robust.walHdlS (hG := ⟨G, atCtx L⟩) γhw h -∗
      Perennial.EtcdGrove.Robust.walHdlQ (hG := ⟨G, atCtx L⟩) γhw2 -∗ ⌜h.toWalA = a⌝ -∗
      Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a -∗
      walHistH (hG := ⟨G, atCtx L⟩) h [] true -∗ (KBs ∨ (⌜Pn⌝ ∗ KBn)) ={⊤}=∗
      ⌜∃ md, k = .unsaved md⌝ ∗ compRowOutP (hG := ⟨G, atCtx L'⟩) C KBn KBs { h.toWalA with W := W' } dd Pn := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcw Hu Hct #Hok Hres Hp Hcp Hr #Hs Hq2 %ha #Hai HH HKs
  icases compCreated_row a γk γhw γhw2 γnm γds h ha w k hk hnp $$ [Hr HH Hq2] with ⟨%hc, #Hpo, HH, -⟩
  · iframe Hr Hs HH Hq2
  subst ha
  iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai
  icases Hai with ⟨-, -, #Hd0⟩
  imod compCreatedRow_crash L L' h C KBn KBs Pn dd hpa hr W' $$ Hcw Hu Hct Hok Hres Hp Hcp [HH] HKs with Ho
  · iframe HH Hd0 Hpo
    ipureintro; exact hc.2
  imodintro
  iframe Ho
  ipureintro; exact hc.1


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

/-- (F12, for `compCrashCreated.law`) **`compCrash_unbornF`'s data and protocol half**, given the WAL's: the run's WAL
keep `srvWalKeep h` and a WAL row `Rw` whose crash (`hW`, inside the data's crash) gives the next generation's WAL rows
`compRowOutP … Pn`, with `Pn` (the unshot witness's side condition) giving the backend's `phaseOk C .none b`. (hKBnone
(C′), 2026-12-10) The rows carry the client's lineage witness (`compRowKB`): at the shot side the normalization is at the
row's unsaved phase; at the unshot one at `.none`, D10's guard read off the carry with the witness
(`dataCarry_normTie`, `dataKBLeft_preNone`), which goes back to the WAL at rest. Used by `compCrash_unbornF` (the
store's fresh arm) and `compCrashCreated_holds` (the open arm at `Create`'s shot). -/
theorem compCrash_unbornTail (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (L L' : GooseLocalGS etcdDistGF)
    (hWA : ∀ (a : WalA etcdDistGF) (W' : WalFs.WalGS etcdDistGF), P.walA L a → W'.roots = a.R →
      P.walA L' { a with W := W' })
    (hRB : receiptBound etcdDistGF ≤ 2 ^ 62) (V' : Fs.Hist)
    (N : CompN) (n : CompRN etcdDistGF) (h : WalH etcdDistGF) (ha : h.toWalA = n.a) (k : WalFresh)
    (b : DbFresh) (d : DataAbs) (ph : DataPh) (x : CrashNames)
    (hN : N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a ∧ n.g.γbn = n.γbn ∧
      n.g.γpn = n.γpn)
    (hnp : ∀ md, k ≠ .pending md) (hph : Perennial.EtcdGrove.Robust.phaseOk P.cl.C k b)
    (Rw : IProp etcdDistGF) (Pn : Prop) (hPn : Pn → Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b)
    (hW : ∀ W' : WalFs.WalGS etcdDistGF, letI := h.ext; letI := h.semOk; letI := h.has;
      ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
        WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
        WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
        Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
        Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗ Rw ={⊤}=∗
        compRowOutP (hG := ⟨G, atCtx L'⟩) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) { h.toWalA with W := W' } N.c.dd Pn) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS;
    ⊢ memberCrash.memberClusterFacts (hG := ⟨G, atCtx L⟩) C -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗ £ 3 -∗
      srvWalKeep h -∗ Rw -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      dataFresh N.c.γf (1 : Qp).half b -∗ (compX C id N.c n.g n.γrl).unborn -∗
      -- (finding 9 (a)) the slot's receipt, whole and unlent (arm (iii)'s), which refutes `unborn`'s lent form
      ghostVar n.γrl (1 : Qp) false -∗
      Perennial.EtcdGrove.Robust.walUnbornG n.γbn -∗ compIdsK C id N.c.γd n.γbn L -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d ph -∗ Perennial.EtcdGrove.Robust.dataH N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g -∗
      nodeCrashTok C.γ.cl id x ={⊤}=∗
      ∃ γm' : GName, compDiskF C cfg id P L' ∗ compProtoF (hG := ⟨G, atCtx L'⟩) C id γm' := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS
  obtain ⟨hdd, hwa, hR', hgeo, hγbn, hγpn⟩ := hN
  rw [← ha] at hwa hR' hgeo
  have hgeo0 := hgeo
  obtain ⟨hne, hr, hia, hcl, hfit, hpa⟩ := hgeo0
  have hext : h.ext = etcdFsSemStall := h.has.sem_eq.symm.trans etcdNetExts_hasFs.sem_eq
  have hsd : config.snapDirOf N.c.dd = joinPath N.c.dd [go!"member", go!"snap"] := by
    rw [config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)]
    simp [Fs.child, joinPath, List.append_assoc]
  have hrb : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨hRB⟩
  have hfs : ∃ cx, backend.theFs etcdDistGF = some cx := ⟨_, backend.theFs_eq etcdDistGF (ne := etcdFsNoErr)⟩
  have hpa' : h.dir = srvWalDirOf N.c.dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir :=
    ⟨hpa.1, hia, hpa.2.1, hpa.2.2⟩
  iintro #Hcf #Hcr #Hos Hrest Hic Hlc Hk Hrow Hf1 Hf2 Hdf Hun Hrl Hunb #Hids Hbody #HH Htok
  -- the cluster
  ihave #Hcl : isCluster C.γ.cl srvClusterN $$ []
  · iunfold memberCrash.memberClusterFacts at Hcf
    iunfold etcdstart.clusterFacts at Hcf
    icases Hcf with ⟨#Hsrl, -⟩
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hok, -⟩
    iunfold srvClusterOk at Hok
    icases Hok with ⟨Hc, -⟩
    iexact Hc
  -- the ids row: the first start's rows at the next generation
  iunfold compIdsK at Hids
  icases Hids with ⟨%hsl, (#Hbg | ⟨%hpok, #Hpi, #Hnbg⟩)⟩
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walBornG_unborn (GF := etcdDistGF) n.γbn
    isplitr [Hunb]
    · iexact Hbg
    · iexact Hunb
  imod compRestF_regen L L' C id hpok $$ Hcf Hpi Hnbg Hic with Hrf
  -- the data body before the birth
  icases dataBodyAt_unbornPh N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d ph (1 : Qp).half b $$ Hdf Hbody with ⟨%hph3, Hdf, Hbody⟩
  icases (and_intro (dataBodyAt_unbornRw N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d ph hph3) .rfl) $$ Hbody with ⟨%hrwN, Hbody⟩
  -- raft's initial state and the snapshot map's part (S1, d26b 2026-12-11: the map goes to the store's crash)
  icases compX_unborn_unlent C id N.c n.g n.γrl $$ [Hun Hrl] with ⟨-, Hrs, %γd, %hsl2, Hm⟩
  · iframe Hun Hrl
  obtain rfl : γd = N.c.γd := Option.some.inj (hsl2.symm.trans hsl)
  ihave Hui : Perennial.EtcdGrove.Robust.dataUnbornIn N.c n.g ph $$ [Hunb Hm]
  · rcases hph3 with rfl | rfl | rfl <;>
      (simp only [Perennial.EtcdGrove.Robust.dataUnbornIn]; rw [hγbn]; iframe Hunb Hm)
  -- the credits
  icases (lc_split (n := 1) (m := 2)).1 $$ Hlc with ⟨Hc1, Hl2⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hl2 with ⟨Hc2, Hc3⟩
  -- the file system's crash and the data body's
  ihave Hres : iprop(|={⊤}=> ∃ (W' : WalFs.WalGS etcdDistGF) (d' : DataAbs) (born : Bool) (D2 : List Fs.Ino),
      ⌜W'.roots = h.R⌝ ∗ compRowOutP (hG := ⟨G, atCtx L'⟩) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) { h.toWalA with W := W' } N.c.dd Pn ∗
      ⌜Perennial.EtcdGrove.Robust.dataAbsCrashP ph d d'⌝ ∗
      Perennial.EtcdGrove.Robust.dataUnbornOut N.c n.g ph ∗
      Perennial.EtcdGrove.Robust.dataIdle L' N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) born d' ∗
      Perennial.EtcdGrove.Robust.dataCarryAt L' N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g ph born d' ∗
      (if born then iprop(True) else compDdRow L' h N.c.dd) ∗
      Fs.osSharedInv (L := atCtx L') N.c.R ∗ Fs.osAboveInv (L := atCtx L') ∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D2 true V')
      $$ [Hk Hrow Hrest Hc1 Hc2 Hc3 Hbody Hui]
  · rcases hph3 with rfl | rfl | rfl
    · iapply compCrash_dataLeftF L L' h hext etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) V' N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d .first
        rfl hR' hne hr hia hsd hfit hfs hrb walSrvMr_encState_lt _ _ hW
        $$ Hk Hrow Hcr Hos Hrest Hc1 Hc2 Hc3 HH Hbody Hui
    · iapply compCrash_dataLeftF L L' h hext etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) V' N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d .opened
        rfl hR' hne hr hia hsd hfit hfs hrb walSrvMr_encState_lt _ _ hW
        $$ Hk Hrow Hcr Hos Hrest Hc1 Hc2 Hc3 HH Hbody Hui
    · iapply compCrash_dataLeftM L L' h hext etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) V' N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d .moved
        ⟨(fun e => by cases e), (fun e => by cases e)⟩ hR' hne hr hia hsd hfit hfs hrb walSrvMr_encState_lt _ _ hW
        $$ Hk Hrow Hcr Hos Hrest Hc1 Hc2 Hc3 HH Hbody Hui
  imod Hres with ⟨%W', %d', %born, %D2, %hWR, Hout, %hdc, Huo, Hidle, Hcar, Hddr, #Hsh', #Hab', Hrest⟩
  ihave Hidle := (dataIdle_atK P.cl N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph) L' N.c born d').1 $$ Hidle
  ihave Hcar := (dataCarryAt_atK P.cl N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph) L' N.c n.g ph born d').1 $$ Hcar
  cases born with
  | true =>
    -- a born outcome: the carry's `dataBorn` against the member's `dataFresh` half
    iexfalso
    ihave Hc : Perennial.EtcdGrove.Robust.dataCarry L' N.c (P.cl.at N.γkb) true d' $$ [Hcar]
    · rcases hph3 with rfl | rfl | rfl
      · iunfold Perennial.EtcdGrove.Robust.dataCarryAt at Hcar
        icases Hcar with (Hcar | ⟨%hF, -⟩)
        · iexact Hcar
        · cases hF
      · iunfold Perennial.EtcdGrove.Robust.dataCarryAt at Hcar
        iexact Hcar
      · iunfold Perennial.EtcdGrove.Robust.dataCarryAt at Hcar
        iexact Hcar
    iunfold Perennial.EtcdGrove.Robust.dataCarry at Hc
    isimp only [↓reduceIte] at Hc
    icases Hc with ⟨⟨#Hb, -⟩, -⟩
    have hbn : dataBorn (GF := etcdDistGF) (hG := ⟨G, Perennial.EtcdGrove.Robust.atCtxD L'⟩) N.c.γf ⊢
        dataBorn (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) N.c.γf := by
      unfold dataBorn; exact .rfl
    ihave #Hb' := hbn $$ Hb
    iapply dataBorn_fresh (GF := etcdDistGF) N.c.γf (1 : Qp).half b
    isplitr [Hdf]
    · iexact Hb'
    · iexact Hdf
  | false =>
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hddr
  -- the WAL's rows at the new names
  iunfold compRowOutP at Hout
  icases Hout with ⟨%w', %k', ⟨%hk', %hnp', %hk'c⟩, Hrep, #Hai3, Hak, Ht'⟩
  -- the phase the backend's half must admit, with the lineage witness (hKBnone (C′)): an unsaved WAL with the shot side
  -- at its own phase; the unshot witness at `.none` (`Pn`: the backend at a phase `.none` admits), the carry's guard
  have hk'1 : ∀ b', Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b' → Perennial.EtcdGrove.Robust.phaseOk P.cl.C k' b' := by
    intro b' h0
    rcases hk'c with ⟨md', rfl⟩ | rfl
    · trivial
    · exact h0
  iunfold compRowKB at Hrep
  ihave Hkk : iprop(∃ kk : WalFresh, ⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C kk b ∧ (∀ md, kk ≠ .pending md) ∧
      (∀ b', Perennial.EtcdGrove.Robust.phaseOk P.cl.C kk b' → Perennial.EtcdGrove.Robust.phaseOk P.cl.C k' b')⌝ ∗
      (⌜kk ≠ .none⌝ ∨ (P.cl.at N.γkb).KBnone) ∗
      ∀ b' : DbFresh, ⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C kk b'⌝ -∗ (⌜kk ≠ .none⌝ ∨ (P.cl.at N.γkb).KBnone) -∗
        walRepCF (hG := ⟨G, atCtx L'⟩) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b' { h.toWalA with W := W' } w') $$ [Hrep]
  · icases Hrep with (⟨%hku, Hrep⟩ | ⟨%hpn, HKn, Hrep⟩)
    · obtain ⟨md', hmd'⟩ := hku
      iexists (WalFresh.unsaved md')
      isplitr; · ipureintro; exact ⟨trivial, (fun _ e => by cases e), fun _ _ => by rw [hmd']; trivial⟩
      isplitr; · ileft; ipureintro; intro e; cases e
      iintro %b' %_ -
      ispecialize Hrep $$ %b'
      iexact Hrep
    · iexists WalFresh.none
      isplitr; · ipureintro; exact ⟨hPn hpn, (fun _ e => by cases e), hk'1⟩
      iframe HKn
      iintro %b' %hb' Hg
      icases Hg with (%hne | HKn)
      · exact absurd rfl hne
      ispecialize Hrep $$ %b' %hb' HKn
      iexact Hrep
  icases Hkk with ⟨%kk, ⟨%hkk, %hnpk, %himp⟩, Hg, Hrep⟩
  -- the carry, normalized at a crash in the removal window
  have hdfg : ∀ (L1 L2 : GooseLocalGS etcdDistGF) (b0 : DbFresh),
      dataFresh (hG := ⟨G, L1⟩) N.c.γf (1 : Qp).half b0 ⊢ dataFresh (hG := ⟨G, L2⟩) N.c.γf (1 : Qp).half b0 := by
    intro L1 L2 b0; unfold dataFresh; exact .rfl
  ihave Hdf := hdfg (atCtx L) (Perennial.EtcdGrove.Robust.atCtxD L') b $$ Hdf
  ihave Hcb : iprop(|==> ∃ b' : DbFresh, ⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C kk b'⌝ ∗
      dataFresh (hG := ⟨G, Perennial.EtcdGrove.Robust.atCtxD L'⟩) N.c.γf (1 : Qp).half b' ∗
      Perennial.EtcdGrove.Robust.dataCarry L' N.c (P.cl.at N.γkb) false d') $$ [Hcar Hdf]
  · have hplain : ⊢ dataFresh (GF := etcdDistGF) (hG := ⟨G, Perennial.EtcdGrove.Robust.atCtxD L'⟩) N.c.γf (1 : Qp).half b -∗
        Perennial.EtcdGrove.Robust.dataCarry L' N.c (P.cl.at N.γkb) false d' -∗
        |==> ∃ b' : DbFresh, ⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C kk b'⌝ ∗
          dataFresh (hG := ⟨G, Perennial.EtcdGrove.Robust.atCtxD L'⟩) N.c.γf (1 : Qp).half b' ∗
          Perennial.EtcdGrove.Robust.dataCarry L' N.c (P.cl.at N.γkb) false d' := by
      iintro Hdf Hcar
      imodintro
      iexists b
      isplitr; · ipureintro; exact hkk
      isplitl [Hdf]
      · iexact Hdf
      · iexact Hcar
    rcases hph3 with rfl | rfl | rfl
    · iunfold Perennial.EtcdGrove.Robust.dataCarryAt at Hcar
      icases Hcar with (Hcar | ⟨-, Hwin⟩)
      · iapply hplain $$ Hdf Hcar
      · ihave Hp : iprop(⌜∀ md, kk ≠ .pending md⌝ ∨ Perennial.EtcdGrove.Robust.walPendG n.g.γpn) $$ []
        · ileft; ipureintro; exact hnpk
        iapply Perennial.EtcdGrove.Robust.dataCarryWin_norm L' N.c (P.cl.at N.γkb) n.g d' kk b hkk $$ Hp Hdf Hwin
    · iunfold Perennial.EtcdGrove.Robust.dataCarryAt at Hcar
      iapply hplain $$ Hdf Hcar
    · iunfold Perennial.EtcdGrove.Robust.dataCarryAt at Hcar
      iapply hplain $$ Hdf Hcar
  imod Hcb with ⟨%b0', %hkb0', Hdf, Hcar⟩
  -- (gap 2) both halves at the carry's tie stage
  -- D10's `.none` guard on the carry's `d'`: free at `kk ≠ .none`; at `.none` the lineage's unshot witness (hKBnone (C′))
  imod dataCarry_normTie L' N.c (P.cl.at N.γkb) d' kk b0' hkb0' $$ Hg Hdf Hcar with ⟨%b', ⟨%hkb', %hft'⟩, Hdf, Hcar, Hg⟩
  ihave Hdf := hdfg (Perennial.EtcdGrove.Robust.atCtxD L') (atCtx L') b' $$ Hdf
  have hph' : Perennial.EtcdGrove.Robust.phaseOk P.cl.C k' b' := himp b' hkb'
  -- the lifecycle halves at `k'`
  imod Perennial.EtcdGrove.Robust.walFresh_update N.γwf k k k' $$ [Hf1 Hf2] with ⟨Hf1, Hf2⟩
  · isplitl [Hf1]
    · iexact Hf1
    · iexact Hf2
  -- raft's vacancy
  imod nodeCrash (GF := etcdDistGF) C.γ.cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Htok with Hnv
  -- a fresh registry
  imod ghost_map_alloc_empty (GF := etcdDistGF) (K := Loc) (V := MemStorNamesRec) with ⟨%γm', Hreg⟩
  imodintro
  iexists γm'
  isplitr [Hreg Hrs Hnv]
  · iunfold compDiskF
    iexists N, { h.toWalA with W := W' }, w', d', k', b'
    isplitr
    · ipureintro
      exact ⟨hdd, hWA _ W' hwa hWR, hR', hgeo, hsl, hrwN, absOf_fresh_of _ w' d' k' hk' hnp', hk', hnp', hph', hft'⟩
    isplitl [Hrep Hg]
    · ispecialize Hrep $$ %b' %hkb' Hg
      iexact Hrep
    isplitr; · iexact Hai3
    isplitr; · iexact Hos
    isplitr; · iexact Hab'
    isplitl [Hf1]; · iexact Hf1
    isplitl [Hf2]; · iexact Hf2
    isplitl [Hidle]; · iexact Hidle
    isplitl [Hcar]; · iexact Hcar
    isplitl [Hdf]; · iexact Hdf
    isplitl [Hrf]; · iexact Hrf
    iright
    iunfold compLeftRows
    isplitl [Ht']; · iexact Ht'
    isplitl [Hak]
    · iunfold compLeftAK at Hak
      iexact Hak
    iunfold compDdRow at Hddr
    iexact Hddr
  · iunfold compProtoF
    isplitl [Hrs]; · iexact Hrs
    isplitl [Hnv]; · iexact Hnv
    iexact Hreg

/-- **`I_comp_crash`'s not-born case with the WAL store fresh** (U-F, slot arm (iii): raft never started, the WAL not
opened): the keep opened at a member not born (`compCrash_open`, `compCrash_life`'s not-born arm at a not-pending `k`),
the store's fresh arm `walFreshK` with the area's invariants, the ids row, the data body before the birth and the arm's
crash token give the next generation's `compDiskF` and `slotProtoF` at a fresh registry.
- **The WAL**: `walFreshK_row` (the row `compRowU`, or `Discard`'s window on a torn WAL as `walNoneU`), the area's crash
  token to the run's WAL keep (`srvWalKeep_of_area`), crossed by `compUnbornRow_crash` (or `compTornWinRow_crash`, #92
  tornwin, at `.none`) inside the data's crash.
- **The data**: `compCrash_dataLeftF`/`_M` at `first`/`opened`/`moved` (`dataBodyAt_unbornPh`), with the life's
  `walUnbornG` as `dataUnbornIn`; a born outcome refuted by the member's `dataFresh` half (`dataBorn_fresh`); at
  `first`, a crash in the removal window normalized (`dataCarryWin_norm`).
- **The phase**: the row's `k'` is unsaved (`phaseOk` holds) or `.none`, whose `phaseOk C .none b` is the life's at
  `k = .none`, and at `k = .unsaved md` the unsaved WAL's tie's (F12 T6, F2): the boot's named mark with the
  backend-removed flag unshot leaves a named row, whose crash is unsaved (`walFreshK_row_named`,
  `compUnbornRowN_crash`); `Create`'s end is refuted (`walFreshK_hdlS`); otherwise the tie's `phaseOk C .none b`.
- **The tie** (#92 item 4, gap 2; hKBnone (C′), 2026-12-10): the carry normalized to its tie stage
  (`dataCarry_normTie`) with D10's guard: free at an unsaved row with the shot side; otherwise the member invariant's
  tie's unshot witness (`phaseTie`: at `k = .none`, and at `k = .unsaved` its third disjunct), threaded through the
  WAL's rows (`compRowKB`); so the next `compDiskF` gets `freshTie`; `N.c.dd ≠ N.c.rw` read off the body's `dataDirs` (`dataBodyAt_unbornRw`).
- **The rows**: `compRestF_regen` from `compIdsK`'s not-born arm (its born arm refuted by `walUnbornG`), `compLeftRows`
  from the row's leftovers and `compDdRow`.
- **The protocol state**: `compX.unborn`'s `raftState init` (its lent form refuted by the slot's whole receipt,
  finding 9 (a)) and the snapshot map (or its pin, through
  `dataUnbornOut`'s wand), `nodeCrash` with the arm's token, a fresh registry.
`hWA` is `compWalA_crash.law`'s instance. The WAL row is computed here;
the rest is `compCrash_unbornTail`. -/
theorem compCrash_unbornF (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (L L' : GooseLocalGS etcdDistGF)
    (hWA : ∀ (a : WalA etcdDistGF) (W' : WalFs.WalGS etcdDistGF), P.walA L a → W'.roots = a.R →
      P.walA L' { a with W := W' })
    (hRB : receiptBound etcdDistGF ≤ 2 ^ 62) (V' : Fs.Hist)
    (N : CompN) (n : CompRN etcdDistGF) (h : WalH etcdDistGF) (ha : h.toWalA = n.a) (w : WalAbs) (k : WalFresh)
    (b : DbFresh) (s : Bool) (d : DataAbs) (ph : DataPh) (x : CrashNames)
    (hN : N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a ∧ n.g.γbn = n.γbn ∧
      n.g.γpn = n.γpn)
    (hk : w.fresh? = some k) (hnp : ∀ md, k ≠ .pending md) (hph : Perennial.EtcdGrove.Robust.phaseOk P.cl.C k b) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS;
    ⊢ memberCrash.memberClusterFacts (hG := ⟨G, atCtx L⟩) C -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗ £ 3 -∗
      Perennial.EtcdGrove.Robust.walFreshK n.a n.γk n.γhw n.γnm n.γds w -∗
      Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      dataFresh N.c.γf (1 : Qp).half b -∗ (compX C id N.c n.g n.γrl).unborn -∗
      -- (finding 9 (a)) the slot's receipt, whole and unlent (arm (iii)'s), which refutes `unborn`'s lent form
      ghostVar n.γrl (1 : Qp) false -∗
      Perennial.EtcdGrove.Robust.walRmB n.γds s -∗ phaseTie (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) n.γnm n.γhw s k b -∗
      Perennial.EtcdGrove.Robust.walUnbornG n.γbn -∗ compIdsK C id N.c.γd n.γbn L -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d ph -∗ Perennial.EtcdGrove.Robust.dataH N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g -∗
      nodeCrashTok C.γ.cl id x ={⊤}=∗
      ∃ γm' : GName, compDiskF C cfg id P L' ∗ compProtoF (hG := ⟨G, atCtx L'⟩) C id γm' := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS
  obtain ⟨hdd, hwa, hR', hgeo, hγbn, hγpn⟩ := hN
  rw [← ha] at hwa hR' hgeo
  have hgeo0 := hgeo
  obtain ⟨hne, hr, hia, hcl, hfit, hpa⟩ := hgeo0
  have hnpw : ∀ k0, w.fresh? = some k0 → ∀ md, k0 ≠ .pending md := by
    intro k0 h0
    rw [hk, Option.some.injEq] at h0
    subst h0
    exact hnp
  have hpa' : h.dir = srvWalDirOf N.c.dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir :=
    ⟨hpa.1, hia, hpa.2.1, hpa.2.2⟩
  have hai : Perennial.EtcdGrove.Robust.walAreaInv n.a ⊢ Perennial.EtcdGrove.Robust.walAreaInv h.toWalA := by
    rw [ha]
  have hfk : Perennial.EtcdGrove.Robust.walFreshK n.a n.γk n.γhw n.γnm n.γds w ⊢
      Perennial.EtcdGrove.Robust.walFreshK h.toWalA n.γk n.γhw n.γnm n.γds w := by
    rw [ha]
  iintro #Hcf #Hcr #Hos Hrest Hic Hlc Hfk #Hai Hf1 Hf2 Hdf Hun Hrl Hrs Hti Hunb #Hids Hbody #HH Htok
  -- the WAL row and the run's WAL keep
  ihave #Hai' := hai $$ Hai
  ihave #Hd0 : iprop(letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) $$ []
  · ihave #Hai2 := hai $$ Hai
    iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai2
    icases Hai2 with ⟨-, -, #Hd⟩
    iexact Hd
  ihave Hfk' := hfk $$ Hfk
  -- (F12 T6, F2; #84 7579284874) the row, by the unsaved WAL's tie: the boot's named mark with the flag unshot leaves a
  -- named row (`walFreshK_row_named`, its crash unsaved); `Create`'s end is refuted by the fresh arm
  -- (`walFreshK_hdlS`); otherwise the backend is at a phase `.none` admits
  -- (hKBnone (C′)) with the tie's lineage witness: the shot side beside the named mark, the unshot one otherwise
  ihave Hrow0 : iprop((letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ∗
      ((compRowUN h ∗ P.cl.KBshot N.γkb) ∨ (⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b⌝ ∗
        (compRowU h ∨ (WalFs.dirDurable (W := h.W) h.r ∗ Perennial.EtcdGrove.Robust.walNoneU h.toWalA)) ∗
        (P.cl.at N.γkb).KBnone)))
      $$ [Hfk' Hrs Hti]
  · cases k with
    | pending md => exact absurd rfl (hnp md)
    | none =>
      iclear Hrs
      isimp only [phaseTie] at Hti
      icases walFreshK_row h n.γk n.γhw n.γnm n.γds w hnpw $$ [Hfk'] with ⟨Ht, Hrow⟩
      · isplitr
        · iexact Hd0
        · iexact Hfk'
      iframe Ht
      iright
      iframe Hrow Hti
      ipureintro; exact hph
    | unsaved md =>
      have htie : phaseTie (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) n.γnm n.γhw s (.unsaved md) b ⊢
          iprop(((∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark n.γnm i) ∗ ⌜s = false⌝ ∗ P.cl.KBshot N.γkb) ∨
            ((∃ h0 : WalH etcdDistGF, Perennial.EtcdGrove.Robust.walHdlS n.γhw h0) ∗ P.cl.KBshot N.γkb) ∨
            (⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b⌝ ∗ (P.cl.at N.γkb).KBnone)) := by
        simp only [phaseTie, compX]; exact .rfl
      ihave Hti := htie $$ Hti
      icases Hti with (⟨⟨%j, #Hm⟩, %hs, HKs⟩ | ⟨⟨%h0, #Hhs⟩, -⟩ | ⟨%hpn, HKn⟩)
      · subst hs
        ihave Hrn := (Perennial.EtcdGrove.Robust.walRmB_false n.γds).1 $$ Hrs
        icases walFreshK_row_named h n.γk n.γhw n.γnm n.γds w j $$ [Hfk' Hrn] with ⟨Ht, Hrow⟩
        · iframe Hd0 Hfk' Hm Hrn
        iframe Ht
        ileft
        iframe Hrow HKs
      · iexfalso
        iapply Perennial.EtcdGrove.Robust.walFreshK_hdlS h.toWalA n.γk n.γhw n.γnm n.γds w h0
        iframe Hfk' Hhs
      · iclear Hrs
        icases walFreshK_row h n.γk n.γhw n.γnm n.γds w hnpw $$ [Hfk'] with ⟨Ht, Hrow⟩
        · isplitr
          · iexact Hd0
          · iexact Hfk'
        iframe Ht
        iright
        iframe Hrow HKn
        ipureintro; exact hpn
  icases Hrow0 with ⟨Ht, Hrow⟩
  ihave Hk := Perennial.EtcdGrove.Robust.srvWalKeep_of_area h h.toWalA rfl $$ [Ht]
  · isplitr
    · iexact Hai'
    · iexact Ht
  -- the file system's crash and the data body's
  have hW : ∀ W' : WalFs.WalGS etcdDistGF, letI := h.ext; letI := h.semOk; letI := h.has;
      ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
        WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
        WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
        Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
        Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗
        iprop((compRowUN h ∗ P.cl.KBshot N.γkb) ∨ (⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b⌝ ∗
          (compRowU h ∨ (WalFs.dirDurable (W := h.W) h.r ∗ Perennial.EtcdGrove.Robust.walNoneU h.toWalA)) ∗
          (P.cl.at N.γkb).KBnone)) ={⊤}=∗
        compRowOutP (hG := ⟨G, atCtx L'⟩) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) { h.toWalA with W := W' } N.c.dd
          (Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b) := by
    intro W'
    dsimp only
    iintro Hcw Hu Hct #Hok Hres Hp Hcp Hrw
    icases Hrw with (⟨Hrw, HKs⟩ | ⟨%hpn, (Hrw | Hrw), HKn⟩)
    · imod compUnbornRowN_crash L L' h P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.c.dd hpa' hr W' $$ Hcw Hu Hct Hok Hres Hp Hcp Hrw HKs
        with Ho
      imodintro
      iapply compRowOutP_mono (hG := ⟨G, atCtx L'⟩) P.cl.C _ _ _ _ False _ (fun e => e.elim)
      iexact Ho
    · imod compUnbornRow_crash L L' h P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.c.dd hpa' hr W' $$ Hcw Hu Hct Hok Hres Hp Hcp Hrw HKn
        with Ho
      imodintro
      iapply compRowOut_P (hG := ⟨G, atCtx L'⟩) P.cl.C _ _ _ _ _ hpn
      iexact Ho
    · imod compTornWinRow_crash L L' h P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.c.dd hpa' hr W' $$ Hcw Hu Hct Hok Hres Hp Hcp Hrw HKn
        with Ho
      imodintro
      iapply compRowOut_P (hG := ⟨G, atCtx L'⟩) P.cl.C _ _ _ _ _ hpn
      iexact Ho
  -- (#92 item 4, gap 2 (b), closed by hKBnone (C′)) an unsaved WAL lost by the crash (`k' = .none`) carries the unshot
  -- witness from the tie's third disjunct; the carry's guard reads it (`dataCarry_normTie`, `dataKBLeft_preNone`)
  iapply compCrash_unbornTail C cfg id P L L' hWA hRB V' N n h ha k b d ph x
    ⟨hdd, by rw [← ha]; exact hwa, by rw [← ha]; exact hR', by rw [← ha]; exact hgeo, hγbn, hγpn⟩ hnp hph _
    (Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b) (fun e => e) hW
    $$ Hcf Hcr Hos Hrest Hic Hlc Hk Hrow Hf1 Hf2 Hdf Hun Hrl Hunb Hids Hbody HH Htok

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
