/-
**`finishDefrag`'s crash path: the caller's hook and the reopen's laws** (#92 landing 2b-3 stage 3a,
`notes/defrag-proof/plan.md`, "Landing 2b-3", "Stage 3a"; ledger 2026-12-19 "landing 2b-3 stage 3a").

In crash mode the opener (the server's row, m1's body) keeps half of the claim on the database's name `db` in its crash
invariant (`newFileM`) and the opener's share of the current file (`inoHold`). `finishDefrag` renames the synced
temporary database onto `db` and reopens it with bbolt's crash-mode `Open`, so it needs the caller at three steps,
as `OpenSnapshotBackend` does at its rename (`renStep`):
- **the rename's commit** (`dfMoveLaw`, `renStep`): the caller's update gets code's moved file (`Fm`), which carries
  code's part of the swap's exchange (`swap_renameK`): with the caller's `inoHold` it moves the four quarters of the
  current file to the renamed one and hands the caller the old file (`dbFileDurCI`), which a crash may still find named
  `db` until the directory sync;
- **the directory sync** (`dfSyncStep`): settle the caller's rename receipt at the durable name and recover the open
  flag, generation and swap shares before reopening;
- **the reopen's commit** (`dfOpenStep`): the caller's half of the claim on `db`, lent to bbolt's crash `Open` and
  given back unchanged with the caller's permit (the name holds a file, so `Open` creates nothing).

`dfPath γ md dbp J U` is what `finishDefrag.spec` takes of the path claim and the hook, by the backend's mode, and
`dfPathOut` what it gives back. (#92 landing 2b-3 stage 3b) `dfPathC` is `dfPath` for the `defrag*` specs, which take
no file-extension instances (the hook under `onFs`; `dfPathC_eq`), with its laws (`dfPathC_claim`, `dfPathC_out`,
`dfPathC_plain`), and `defragFld_opts` gives `finishDefrag` the backend's options at the mode's sync index.

The laws (crash mode): `swap_reopenK` builds `Open`'s update (`OpenHold.inv`) from the commit invariant's swapping case
and the caller's open step (the record into the case's record arm at a generation carrying `Open`'s names, the payload
synced to `(Dc, Dc)`); `swap_liveK`, after `Open` returns, allocates the new generation and moves the case back to live
(the crash form of `swap_advance`); `swap_back_ownM` is `swap_back_own` in either mode (for 3b's catch-up error path).
-/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpCell

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SwapLawsK
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep
public import Spec.go_etcd_io.bbolt.Open

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode
open Fs

section hook
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The caller's mask at the reopen's step: bbolt's crash `Open` mask, less the commit invariant's namespace (which
code's part of the update opens). -/
def dfOpenMask (γ : BNames) : CoPset := bbolt.boltAuMaskC γ.db.ns \ ↑cmtN

/-- **What the caller may do with code's moved file at the rename's commit** (persistent; `renStep`'s `F`/`Qr` at
`finishDefrag`'s): at any mask holding the commit invariant's and the quarters' namespaces, under the opener's token, the
moved file `Fm is` and the caller's share of the current file `inoHold γ.db i0 gq i` give the share at the renamed file
`is`, the old file `i` in its crash-left form (the caller keeps it while a crash may still find `db` naming it) and
code's `Qm is`. (#92 row 6a, codex-1's crash-window review) The old file at the swap's data `Dc` itself, and the open flag, a quarter of
the current generation and a quarter of the swap's data `swpGen` at `(Dc, gd, true)` lent to the caller until the directory sync (`dfSyncStep`), so that the
caller's crash promise holds the same `Dc` whichever file a crash finds named `db`. -/
def dfMoveLaw (γ : BNames) (Dc : Data) (gd : Gen) (qo : Qp) (Fm Qm : Ino → IProp GF) : IProp GF :=
  iprop(□ ∀ (i0 : Ino) (gq γt : GName) (P : BParams) (W Pk Pkh : IProp GF)
      (Pr : GMap GoString BktData → IProp GF) (KB IC : Data → Data → IProp GF)
      (Out : Data → IProp GF) (gic gout : GName) (Hk : Data → IProp GF),
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk -∗
    ∀ (is i : Ino) (E : CoPset), ⌜(↑cmtN : CoPset) ⊆ E ∧ (↑inoMN : CoPset) ⊆ E⌝ -∗ Fm is -∗
    inoHold γ.db i0 gq i -∗ token γt -∗ |={E}=> token γt ∗ inoHold γ.db i0 gq is ∗ dbFileDurCI i Dc ∗
      dghostVar γ.opn (DFrac.own qo) false ∗ genCur γ.db (1 : Qp).half.half none ∗
      swpGen γ.db (1 : Qp).half.half Dc gd true ∗ Qm is)

instance dfMoveLaw_persistent (γ : BNames) (Dc : Data) (gd : Gen) (qo : Qp) (Fm Qm : Ino → IProp GF) :
    Persistent (dfMoveLaw (GF := GF) γ Dc gd qo Fm Qm) := by
  unfold dfMoveLaw; infer_instance

/-- `optsAtNoErrS` at the sync index `true` are options that sync (`Open`'s crash mode). -/
theorem dfOpts_syncs (l : Loc) (dq : DFrac) (o : bbolt.OptsM) :
    bbolt.optsAtNoErrS (GF := GF) l dq o true ⊢ bbolt.optsAtSyncs l dq o := by
  unfold bbolt.optsAtNoErrS bbolt.optsAtSyncs bbolt.optsSyncs
  iintro ⟨%v, Hv, %h⟩
  iexists v; iframe Hv; ipureintro; exact ⟨h.1, h.2.1, (h.2.2 rfl).1, (h.2.2 rfl).2⟩

/-- And back. -/
theorem dfOpts_ofSyncs (l : Loc) (dq : DFrac) (o : bbolt.OptsM) :
    bbolt.optsAtSyncs (GF := GF) l dq o ⊢ bbolt.optsAtNoErrS l dq o true := by
  unfold bbolt.optsAtNoErrS bbolt.optsAtSyncs bbolt.optsSyncs
  iintro ⟨%v, Hv, %h⟩
  iexists v; iframe Hv; ipureintro; exact ⟨h.1, h.2.1, fun _ => ⟨h.2.2.1, h.2.2.2⟩⟩

/-- (#92 row 6a, the crash window's Lean check) **The old alternative is retired before later writes**: the swap's data
has two halves (the commit invariant's swapping case's and code's) and a quarter of code's lent to the caller at the
rename (`dfMoveLaw`); two halves and any further share are inconsistent. The live case, which every later write needs,
is entered only by `swap_liveK`, from code's half: code has it whole only after the sync step returned the caller's
quarter (`dfSyncStep`), after the directory sync. So no caller still holds the old file's alternative (with its
quarter) once the backend writes again. -/
theorem swpGen_retired (γv : VDB) (q : Qp) (D1 D2 D3 : Data) (g1 g2 g3 : Gen) (c1 c2 c3 : Bool) :
    swpGen (GF := GF) γv (1 : Qp).half D1 g1 c1 ∗ swpGen γv (1 : Qp).half D2 g2 c2 ∗ swpGen γv q D3 g3 c3 ⊢ False := by
  unfold swpGen
  iintro ⟨H1, H2, H3⟩
  ihave %Ha := ghostVar_agree γv.swp ((D1, g1, c1) : Data × Gen × Bool) (1 : Qp).half (D2, g2, c2) (1 : Qp).half $$ H1 H2
  simp only [Prod.mk.injEq] at Ha
  obtain ⟨rfl, rfl, rfl⟩ := Ha
  ihave H12 := (ghostVar_split_half (GF := GF) γv.swp 1 ((D1, g1, c1) : Data × Gen × Bool)).2 $$ [$H1 $H2]
  ihave %Hv := ghostVar_valid_2 γv.swp ((D1, g1, c1) : Data × Gen × Bool) 1 (D3, g3, c3) q $$ H12 H3
  exfalso; have := Hv.1; have := q.2
  simp only [Qp.le_iff, Qp.val_add, Qp.val_one] at *; grind

/-- The commit invariant's namespace lies in bbolt's crash `Open` mask. -/
theorem cmtN_sub_boltAuMaskC (p : GoString) : (↑cmtN : CoPset) ⊆ bbolt.boltAuMaskC (dbNs p) := by
  have h1 : (↑bN : CoPset) ## ↑(dbNs p) := by
    unfold bN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hc : (↑cmtN : CoPset) ## ↑(dbNs p) := by
    unfold cmtN; exact ndot_preserve_disjoint_l _ h1
  have hcO : (↑cmtN : CoPset) ## ↑osN := by
    unfold cmtN bN osN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  have hcS : (↑cmtN : CoPset) ## ↑osShN := by
    unfold cmtN bN osShN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun h => hc q ⟨hq, h⟩⟩, fun h => hcO q ⟨hq, h⟩⟩, fun h => hcS q ⟨hq, h⟩⟩

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The caller's step at the reopen's commit** (`dfOpenAU`, `dfOpenStep`): for the database's name `dbp = d/b` in the directory `J`, at the
claim's history `h`, given a fraction `l` of the claim lent by code (so the caller agrees its half with it), an `osAUnc`
at `dfOpenMask γ` over the claim at `l + ½` (code's and the caller's) that commits it unchanged and gives code back its
`l`: bbolt's crash `Open` takes the name at its commit and gives it back unchanged (the name holds a file). -/
def dfOpenAU (γ : BNames) (J : Ino) (b : GoString) (h : NamesH) (l : Qp) (U : IProp GF) : IProp GF :=
  osAUnc (osNames J (.only [b]) (DFrac.own (l + (1 : Qp).half)) h)
    (fun _ : Unit => osNames J (.only [b]) (DFrac.own (l + (1 : Qp).half)) h)
    (fun _ => iprop(osNames J (.only [b]) (DFrac.own l) h ∗ U)) (dfOpenMask γ)

/-- A successful reopen returns the caller's permit with the lent name. -/
def dfOpenStep (γ : BNames) (dbp : GoString) (J : Ino) (U : IProp GF) : IProp GF :=
  iprop(∀ (d b : GoString) (h : NamesH) (l : Qp),
    ⌜dbp = child d b ∧ NameOk b⌝ -∗ osNames J (.only [b]) (DFrac.own l) h -∗
    |NC={⊤}=> dfOpenAU γ J b h l U)

/-- The directory sync settles the exact rename that lent the three shares.
The name's history is durable, so the old file can be retired now. -/
def dfSyncStep (γ : BNames) (dbp : GoString) (J : Ino) (U : IProp GF)
    (Receipt : Ino → Data → Gen → Qp → IProp GF) : IProp GF :=
  iprop(∀ (i : Ino) (Dc : Data) (gd : Gen) (qo : Qp),
    Receipt i Dc gd qo -∗ nameAtFQJD dbp (1 : Qp).half i J -∗
    |NC={⊤}=> nameAtFQJ dbp (1 : Qp).half i J ∗ dghostVar γ.opn (DFrac.own qo) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ swpGen γ.db (1 : Qp).half.half Dc gd true ∗ dfOpenStep γ dbp J U)

/-- (#92 row 6a, the crash window's Lean check) **A synced rename is durable**: the rename's log
entry and the directory sync's commit past it are `renamedDur src dbp`, the form `OpenSnapshotBackend` gives the
member's crash law. So at the open step the caller can retire its crash promise's "`db` names the old file"
alternative. -/
theorem dfOpen_renamedDur [FsNoErrAll] (src dbp : GoString) (x : Nat) :
    renameEntF (GF := GF) src dbp x ∗ osCommitLb (x + 1) ⊢ renamedDur src dbp := by
  unfold renamedDur
  rw [onFs_eq]
  iintro ⟨H1, H2⟩
  iexists x
  iframe H1 H2

/-- The caller chooses its receipt. Rename exchanges the permit for this
receipt, directory sync consumes it and reopen returns the permit. -/
def dfHookK (γ : BNames) (dbp : GoString) (J : Ino) (U : IProp GF) : IProp GF :=
  iprop(∃ Receipt : Ino → Data → Gen → Qp → IProp GF,
    (∀ (src : GoString) (Dc : Data) (gd : Gen) (qo : Qp) (Fm Qm : Ino → IProp GF),
      dfMoveLaw γ Dc gd qo Fm Qm -∗ U -∗
      renStep src dbp γ.db none (some (1 : Qp).half) J Fm (fun i => iprop(Qm i ∗ Receipt i Dc gd qo))
        (M := osAuMask ∖ ↑tmpN)) ∗
    dfSyncStep γ dbp J U Receipt)

/-- **What `finishDefrag` takes of the path claim, by the mode**: plain, the whole claim on `dbp` (`bPathQ` at `1`);
crash, code's half (the opener keeps the other half in its crash invariant), the permit and the caller's hook. -/
def dfPath (γ : BNames) (md : BMode hlc GF) (dbp : GoString) (J : Ino) (U : IProp GF) : IProp GF :=
  match md with
  | .plain => bPathQ γ.db dbp 1 J
  | .crash _ _ _ _ _ _ _ _ _ _ => iprop(bPathQ γ.db dbp (1 : Qp).half J ∗ U ∗ dfHookK γ dbp J U)

/-- **What `finishDefrag` gives back of the path claim, by the mode** (naming the renamed file),
with the permit in crash mode. -/
def dfPathOut (γ : BNames) (md : BMode hlc GF) (dbp : GoString) (J : Ino) (U : IProp GF) : IProp GF :=
  match md with
  | .plain => bPathQ γ.db dbp 1 J
  | .crash _ _ _ _ _ _ _ _ _ _ => iprop(bPathQ γ.db dbp (1 : Qp).half J ∗ U)

end hook

section hookC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- (#92 landing 2b-3 stage 3b) **`dfPath` for a caller without the file extension's instances** (the `defrag*`
specs'): the crash mode's hook at the program's instances (`onFs`); `dfPath` once they are in scope (`dfPathC_eq`). -/
def dfPathC (γ : BNames) (md : BMode hlc GF) (dbp : GoString) (J : Ino) (U : IProp GF) : IProp GF :=
  match md with
  | .plain => bPathQ γ.db dbp 1 J
  | .crash _ _ _ _ _ _ _ _ _ _ => iprop(bPathQ γ.db dbp (1 : Qp).half J ∗ U ∗ onFs iprop(dfHookK γ dbp J U))

theorem dfPathC_eq [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] (γ : BNames) (md : BMode hlc GF)
    (dbp : GoString) (J : Ino) (U : IProp GF) : dfPathC (GF := GF) γ md dbp J U = dfPath γ md dbp J U := by
  cases md <;> simp only [dfPathC, dfPath, onFs_eq]

/-- **The path claim out of `dfPathC`, by the mode's fraction**, and back (the hook kept aside). -/
theorem dfPathC_claim (γ : BNames) (md : BMode hlc GF) (dbp : GoString) (J : Ino) (U : IProp GF) :
    dfPathC (GF := GF) γ md dbp J U ⊢ ∃ q : Qp, bPathQ γ.db dbp q J ∗ (bPathQ γ.db dbp q J -∗ dfPathC γ md dbp J U) := by
  cases md with
  | plain =>
    simp only [dfPathC]
    iintro H
    iexists 1
    iframe H
    iintro H; iexact H
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [dfPathC]
    iintro ⟨H, Hk⟩
    iexists (1 : Qp).half
    iframe H
    iintro H; iframe H Hk

/-- **The path claim given back without the hook** (an error path: `finishDefrag` not run). -/
theorem dfPathC_out (γ : BNames) (md : BMode hlc GF) (dbp : GoString) (J : Ino) (U : IProp GF) :
    dfPathC (GF := GF) γ md dbp J U ⊢ dfPathOut γ md dbp J U := by
  cases md with
  | plain => simp only [dfPathC, dfPathOut]; exact .rfl
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [dfPathC, dfPathOut]
    iintro ⟨H, HU, -⟩; iframe H HU

/-- **The plain instance**: `bPath` is `dfPathC` at the plain mode (at some directory inode). -/
theorem dfPathC_plain (γ : BNames) (dbp : GoString) :
    bPath (GF := GF) γ.db dbp ⊣⊢ ∃ J : Ino, dfPathC γ (BMode.plain (hlc := hlc) (GF := GF)) dbp J iprop(True) := by
  simp only [dfPathC]; exact bPath_bPathQ γ.db dbp

/-- **The options for `finishDefrag` in the backend's mode**: `defragFldOk`'s options at their sync bit, which is set
unless the backend is plain, with the mode's tag: at the mode's sync index. -/
theorem defragFld_opts (γ : BNames) (md : BMode hlc GF) (bo : Loc) (o : bbolt.OptsM) (sy : Bool) :
    bbolt.optsAtNoErrS (GF := GF) bo DFrac.discard o sy ∗ (⌜sy = true⌝ ∨ bModeTag γ none) ∗ bModeTag γ md.tagOf ⊢
      bbolt.optsAtNoErrS bo DFrac.discard o md.tagOf.isSome := by
  cases md with
  | plain =>
    simp only [BMode.tagOf, Option.isSome_none]
    unfold bbolt.optsAtNoErrS
    iintro ⟨⟨%v, Hv, %hv⟩, -, -⟩
    iexists v; iframe Hv; ipureintro; exact ⟨hv.1, hv.2.1, fun h => by cases h⟩
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    iintro ⟨H, (%hs | #Hn), #Ht⟩
    · subst hs; simp only [BMode.tagOf, Option.isSome_some]; iexact H
    · ihave %he := bModeTag_agree γ none (BMode.tagOf (.crash i0 KB IC Out gic gout γt gq hh hKBt)) $$ [$Hn $Ht]
      simp [BMode.tagOf] at he

end hookC

section plainPre
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `renStep` does not read the backend's names: the update lent at one `VDB` serves at another (code lends the path
claim at a fresh `inoCur` name, `finishDefrag`). -/
theorem renStep_vdb (src dst : GoString) (γ γ' : VDB) (s1 s2 : Option Qp) (j' : Ino) (F Qr : Ino → IProp GF) :
    renStep (GF := GF) src dst γ s1 s2 j' F Qr ⊢ renStep src dst γ' s1 s2 j' F Qr := by
  unfold renStep; exact .rfl

end plainPre

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **What code gets back at the reopen's commit** (`swap_reopenK`'s `Open` update's `Q`, at `Open`'s names `γn` and
inode `i`): the open flag's share, the swapper's quarter of the generation at `none`, its half of the swap's data, now at
the record arm (`false`) and a generation carrying `γn`, the path claim's quarter of the current file (the renamed file
`i1`, which `i` is), code's lent quarter of the claim on `b` and the caller's permit. -/
def reopenQ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (γ : BNames) (qn : Qp) (gd : Gen) (D : Data)
    (i1 J : Fs.Ino) (b : GoString) (h : Fs.NamesH) (γn : bbolt.BoltName) (i : Fs.Ino) (U : IProp GF) : IProp GF :=
  iprop(dghostVar γ.opn (DFrac.own qn) false ∗ genCur γ.db (1 : Qp).half.half none ∗
    swpGen γ.db (1 : Qp).half D ⟨gd.k, gd.db, γn⟩ false ∗ inoCur γ.db (1 : Qp).half.half i1 ∗ ⌜i = i1⌝ ∗
    Fs.osNames J (.only [b]) (DFrac.own (1 : Qp).half.half) h ∗ U)

/-- **The reopen's update** (`Open.spec`'s `OpenHold.inv (.only [b]) (some ¼) (¼ + ½)` update, at the database's
namespace): after the rename (the swap's data at `(D, gd, true)`, the case holding the renamed file `i1` in its
crash-left form, which the name `b` holds), from the commit invariant and the caller's open step (`dfOpenAU`, at code's
lent quarter). Its opening opens the commit invariant (the live and stopped cases refuted by the swapper's quarter of
the generation and the open flag), then the caller's step, and lends `Open` the claim at `¼ + ½` and the file (the
case's file agreed with the path claim's quarter); an abort puts both back. Its commit (the name unchanged: `b` holds a
file, so `Open` created nothing) gives the caller its half back and puts bbolt's new record at `(D, D)` into the case's
record arm, at a generation carrying `Open`'s names (`dbSwapRec` reads only them), the swap's data back to `false`, the
payload synced to `(D, D)` (`kbSyncI`). -/
theorem swap_reopenK [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (qn : Qp) (gd : Gen) (D : Data) (i1 J : Fs.Ino) (b : GoString) (h : Fs.NamesH) (p : GoString) (U : IProp GF)
    (hns : γ.db.ns = dbNs p) (hb : h.cur !! b = some (.file i1)) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ dghostVar γ.opn (DFrac.own qn) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ swpGen γ.db (1 : Qp).half D gd true ∗
      inoCur γ.db (1 : Qp).half.half i1 ∗ dfOpenAU γ J b h (1 : Qp).half.half U ⊢
    Fs.osAUnc iprop(Fs.osNames J (.only [b]) (DFrac.own ((1 : Qp).half.half + (1 : Qp).half)) h ∗
        bbolt.openFileC h b D)
      (fun x : bbolt.BoltName × Option (Nat × Nat × Fs.Ino) × Fs.Ino => iprop(⌜x.1.ns = γ.db.ns ∧
        crIno b h x.2.1 x.2.2⌝ ∗ bbolt.boltCrashRec x.1 x.2.2 D D ∗
        crOut J (.only [b]) b h (DFrac.own ((1 : Qp).half.half + (1 : Qp).half)) x.2.1))
      (fun x => reopenQ γ qn gd D i1 J b h x.1 x.2.2 U) (bbolt.boltAuMaskC γ.db.ns) := by
  have hE : (↑cmtN : CoPset) ⊆ bbolt.boltAuMaskC γ.db.ns := by rw [hns]; exact cmtN_sub_boltAuMaskC p
  haveI := hKBt
  iintro ⟨#Hinv, Hopn, Hb, Hs, Hq, Hau⟩
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, #Hsync, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hci⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(dghostVar γ.opn (DFrac.own qn) false ∗ genCur γ.db (1 : Qp).half.half none ∗
      swpGen γ.db (1 : Qp).half D gd true ∗ inoCur γ.db (1 : Qp).half.half i1 ∗ dfOpenAU γ J b h (1 : Qp).half.half U)
      (bbolt.boltAuMaskC γ.db.ns) $$ [] [$Hopn $Hb $Hs $Hq $Hau]
  iintro !> ⟨Hopn, Hb, Hs, Hq, Hau⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iinv Hci with Hbody Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hbody] with ⟨Hnc, Hbody⟩
  iunfold cmtBodyLast at Hbody
  icases Hbody with (⟨%Dc, %Dl, %i', -, Hk, -⟩ | Hsw | ⟨>#Hstp, -⟩)
  · ihave Hk := later_mono (dbCrashKeep_split γ.db i' Dl Dc) $$ Hk
    icases Hk with ⟨%gd', >Hc', -⟩
    ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hb $Hc']
    exact absurd Hag (by simp)
  rotate_right
  · unfold bStopped
    icombine Hopn Hstp gives %Hcb
    exact absurd Hcb.2 (by decide)
  iunfold cmtSwapL at Hsw
  icases Hsw with ⟨Hcn, Hr', %Dc, %Dl, %i', %gd', >Hq', Hrec, HK, Hrest⟩
  icases Hrec with (⟨>Hs', -⟩ | ⟨>Hs', >Hf⟩)
  · icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨-, -, %hg⟩
    exact absurd hg.2.2 (by decide)
  icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨Hs, Hs', %hg⟩
  obtain ⟨rfl, rfl, -⟩ := hg
  ihave %hi : ⌜i1 = i'⌝ $$ [Hq Hq']
  · unfold inoCur
    icombine Hq Hq' gives %hq
    ipureintro; exact hq.2
  subst hi
  -- the caller's step, at the mask left
  iunfold dfOpenAU at Hau
  ihave Hacc := Fs.osAUnc_unfold _ _ _ _ $$ Hau
  unfold Fs.osAUncPre dfOpenMask
  imod Hacc $$ Hnc with ⟨Hα, Hnc, Hcl⟩
  imodintro
  iframe Hnc
  isplitl [Hα Hf]
  · iframe Hα
    simp only [bbolt.openFileC, hb]
    isimp only [dbFileDurCI, onFs_eq] at Hf
    iexact Hf
  isplit
  · -- abort: the claim to the caller's step, the file back to the case
    iintro ⟨Hα, Hfc⟩
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hau
    simp only [bbolt.openFileC, hb]
    imod Hclose $$ [Hcn Hr' Hs' Hfc Hq' HK Hrest] with -
    · inext
      ileft
      iunfold cmtBodyLast
      iright; ileft
      iunfold cmtSwapL
      iframe Hcn Hr'
      iexists D, Dl, i1, gd
      iframe Hq' HK Hrest
      iright
      iframe Hs'
      isimp only [dbFileDurCI, onFs_eq]
      iexact Hfc
    imodintro
    iframe Hopn Hb Hs Hq
    iunfold dfOpenAU; unfold dfOpenMask; iexact Hau
  · -- commit: the record into the case's record arm, the claim back to the caller
    iintro %x ⟨%hx, Hrec, Hcr⟩
    obtain ⟨γn, oc, i⟩ := x
    obtain ⟨hns', hci⟩ := hx
    cases oc with
    | some t =>
      obtain ⟨t1, t2, t3⟩ := t
      simp only [crOut]
      icases Hcr with ⟨%hn, -⟩
      rw [hb] at hn
      exact absurd hn.1 (by simp)
    | none =>
      simp only [crIno] at hci
      rw [hb] at hci
      cases hci
      simp only [crOut]
      icases Hcl with ⟨-, Hco⟩
      imod Hco $$ %() Hcr with Hl
      iunfold kbSyncI at Hsync
      icases HK with >HK
      imod Hsync $$ %Dl %D HK with ⟨HK, -⟩
      iunfold swpGen at Hs
      iunfold swpGen at Hs'
      imod ghostVar_update_halves (GF := GF) ((D, (⟨gd.k, gd.db, γn⟩ : Gen), false) : Data × Gen × Bool)
        γ.db.swp _ _ $$ Hs Hs' with ⟨Hs, Hs'⟩
      imod Hclose $$ [Hcn Hr' Hs' Hrec Hq' HK Hrest] with -
      · inext
        ileft
        iunfold cmtBodyLast
        iright; ileft
        iunfold cmtSwapL
        iframe Hcn Hr'
        iexists D, D, i1, (⟨gd.k, gd.db, γn⟩ : Gen)
        iframe Hq' HK Hrest
        ileft
        isplitl [Hs']
        · unfold swpGen; iexact Hs'
        iunfold dbSwapRec
        isplitr
        · ipureintro; exact hns'
        rw [onFs_eq]; iexact Hrec
      imodintro
      iunfold reopenQ
      iframe Hopn Hb Hq Hl
      isplitl [Hs]
      · unfold swpGen; iexact Hs
      ipureintro; rfl

/-- **Forward from the swap after the reopen, in crash mode** (`swap_advance`'s crash form; `finishDefrag`'s crash path
after `bolt.Open(dbp, …)` returned the database `db'` at the names `nm'` and the inode `i'`): the case holds `Open`'s
record at a generation carrying `nm'` (`swap_reopenK`, the swap's data at `(Dc, gdn, false)`). The history gets the new
generation `gd'`, the current generation is set to `some gd'` (the case's half, the two quarters), the case goes back
to live with the record joined at `gd'` (`dbCrashKeep_join`, the inode's `boltIno` from `Open`), the token whole, and the
swap's data retyped back to `swpTok`; the swapper gets the batch lock's database at `gd'` (`ownDBN`: bbolt's half from
`Open`, `dbRestS` at the new file, the swap's data whole) and `b.mu`'s guard's quarter at `some gd'`. -/
theorem swap_liveK [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (qn : Qp) (db' : Loc) (nm' : DBNames) (gdn : Gen) (i' : Fs.Ino) (Dc : Data)
    (hnm : gdn.names = nm') (hns : nm'.ns = γ.db.ns) (hlvl : nm'.lvl = γ.db.lvl) (hl0 : nm'.lvl = 0)
    (hpath : nm'.ns = dbNs nm'.path) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ dghostVar γ.opn (DFrac.own qn) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗
      swpGen γ.db (1 : Qp).half Dc gdn false ∗ recTok γ ∗ genHist γ.db ∗ bbolt.isBolt db' nm' ∗
      bbolt.boltState nm' (1 : Qp).half Dc ∗ inoCur γ.db (1 : Qp).half.half i' ∗ bbolt.boltIno nm' i' ∗
      bbolt.boltCloserQ nm' (1 : Qp).half ⊢
    |NC={⊤}=> ∃ gd' : Gen, ⌜gd'.db = db' ∧ gd'.names = nm'⌝ ∗ genAt γ.db gd'.k gd' ∗
      dghostVar γ.opn (DFrac.own qn) false ∗ ownDBN db' γ.db nm' Dc ∗
      genCur γ.db (1 : Qp).half.half (some gd') := by
  iintro ⟨#Hinv, Hopn, Hb, Hm, Hs, Hr, Hh, #Hdb, Hst, Hi, #Hino, Hcl⟩ Hnc
  unfold genHist
  icases Hh with ⟨%m, Hh⟩
  obtain ⟨k, hk⟩ := nat_key_fresh m
  imod ghost_map_insert_persist (GF := GF) k (⟨k, db', nm'⟩ : Gen) hk $$ Hh with ⟨Hh, #He⟩
  ihave #Ha : genAt γ.db k (⟨k, db', nm'⟩ : Gen) $$ []
  · unfold genAt
    rw [onFs_eq]
    iframe He Hdb
    ipureintro; exact ⟨rfl, hns, hlvl, hpath⟩
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hci⟩
  iinv Hci with Hbody Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hbody] with ⟨Hnc, Hbody⟩
  iunfold cmtBodyLast at Hbody
  icases Hbody with (⟨%Dc', %Dl, %i, -, Hk, -⟩ | Hsw | ⟨>#Hstp, -⟩)
  · ihave Hk := later_mono (dbCrashKeep_split γ.db i Dl Dc') $$ Hk
    icases Hk with ⟨%gd', >Hc', -⟩
    ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hb $Hc']
    exact absurd Hag (by simp)
  rotate_right
  · unfold bStopped
    icombine Hopn Hstp gives %Hcb
    exact absurd Hcb.2 (by decide)
  iunfold cmtSwapL at Hsw
  icases Hsw with ⟨>Hcn, >Hr', %Dc', %Dl, %i, %gd', >Hq, Hrec, HK, Hlast, Hfk, Hregs, Hdm⟩
  icases Hrec with (⟨>Hs', Hrec⟩ | ⟨>Hs', -⟩)
  rotate_right
  · icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨-, -, %hg⟩
    exact absurd hg.2.2 (by decide)
  icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨Hs, Hs', %hg⟩
  obtain ⟨rfl, rfl, -⟩ := hg
  ihave %hi : ⌜i' = i⌝ $$ [Hi Hq]
  · unfold inoCur
    icombine Hi Hq gives %hq
    ipureintro; exact hq.2
  subst hi
  imod genCur_set3 γ.db none none none (some (⟨k, db', nm'⟩ : Gen)) $$ [$Hcn $Hb $Hm] with ⟨Hcn, Hb, Hm⟩
  ihave Hsw : ghostVar (GF := GF) γ.db.swp 1 ((Dc, gdn, false) : Data × Gen × Bool) $$ [Hs Hs']
  · iapply (ghostVar_split_half (GF := GF) γ.db.swp 1 ((Dc, gdn, false) : Data × Gen × Bool)).2
    unfold swpGen
    iframe Hs Hs'
  imod ghostVar_retype γ.db.swp ((Dc, gdn, false) : Data × Gen × Bool) Dc $$ Hsw with Hsw
  ihave Hrt := recTok_join γ $$ [$Hr $Hr']
  imod Hclose $$ [Hcn Hrec Hq HK Hlast Hfk Hregs Hdm Hrt] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists Dc, Dl, i'
    iframe Hq HK Hlast Hfk Hregs Hrt Hdm
    iapply dbCrashKeep_join γ.db (⟨k, db', nm'⟩ : Gen) i' Dl Dc
    iframe Hcn
    isplitl [Hrec]
    · iapply dbSwapRec_names γ.db gdn (⟨k, db', nm'⟩ : Gen) i' Dl Dc hnm $$ Hrec
    rw [onFs_eq]; iexact Hino
  imodintro
  iframe Hnc
  iexists ⟨k, db', nm'⟩
  iframe Ha Hopn
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Hb Hst Hi Hcl Hh Hsw]
  · iapply ownDBN_mk db' γ.db ⟨k, db', nm'⟩ Dc Dc rfl
    iframe Hb Ha Hst
    isplitr [Hsw]
    · unfold dbRestS
      iexists i'
      iframe Hi Hino Hcl
      isplitr
      · ipureintro; exact hl0
      unfold genHist
      iexists _
      iexact Hh
    unfold swpTok; iexact Hsw
  iexact Hm

/-- **`swap_back_own` in the backend's mode** (#92 landing 2b-3, for 3b's catch-up error path): from what
`swap_enter_invM` gave, back to the batch lock's database at `gd`, `swap_back_own` in plain mode (bbolt's two halves
joined), `swap_back_ownK` in crash mode, under the crash token. -/
theorem swap_back_ownM [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (md : BMode HasLC.hasLC GF) (qn ql : Qp) (gd : Gen) (Dc : Data) :
    cmtInvMH γ P W Pk Pkh Pr md Hk ∗ dghostVar γ.opn (DFrac.own qn) false ∗ genAt γ.db gd.k gd ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗ swpHeld γ md gd Dc ∗
      bbolt.boltState gd.names (1 : Qp).half Dc ∗ dbRestS γ.db gd ∗ dfLentTok γ ql ∗
      bbolt.boltCloserQ gd.names (1 : Qp).half ⊢
    |NC={⊤}=> (dghostVar γ.opn (DFrac.own qn) false ∗ ownDBN gd.db γ.db gd.names Dc ∗
      genCurAt γ.db (1 : Qp).half.half.half gd.db ∗ dfGen γ gd.db ∗ dghostVar γ.opn (DFrac.own ql) false) := by
  cases md with
  | plain =>
    iintro ⟨#Hc, Hopn, #Ha, Hb, Hm, Hsh, Hst, Hr, Hlt, Hcl⟩
    iapply ncfupd_of_fupd
    icases cmtInvMH_plain γ P W Pk Pkh Pr Hk $$ Hc with ⟨#Hc, -⟩
    simp only [swpHeld]
    icases Hsh with ⟨Hs, Hst2⟩
    rw [onFs_eq]
    ihave Hst := (backend.boltState_halves gd.names Dc).2 $$ [$Hst $Hst2]
    iapply swap_back_own γ P W Pk qn ql gd Dc $$ [$Hc $Hopn $Ha $Hb $Hm $Hs $Hst $Hr $Hlt $Hcl]
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH, swpHeld]
    iintro ⟨#Hc, Hopn, #Ha, Hb, Hm, ⟨Hs, Hrt⟩, Hst, Hr, Hlt, Hcl⟩
    iapply swap_back_ownK γ P W Pk Pkh Pr Hk KB IC Out gic gout γt qn ql gd Dc $$
      [$Hc $Hopn $Ha $Hb $Hm $Hs $Hrt $Hst $Hr $Hlt $Hcl]

end laws

end backend
end EtcdGrove
end Perennial
