/- Lean-first (no Rocq counterpart).

**The data side of the first start's composition** (H7-d11, 2026-12-09; #92, the H7 lead's plan of 2026-12-09): the
fields of `BtFData` (`BootFirstComp.lean`, proving-2's) that the data helper's laws mention, and the laws' proofs over
them, ahead of the full instance (the open's rows, `R`, stay a parameter until the first open lands):
* `memberInvX` (T1 (a)): the member's persistent fact at the WAL store's payload `X` (`S.Pm`);
* `btfFx` (`S.Fx`) and `btfD0` (`S.D0`): the open's input, with its pre-image tie;
* `btfFx_pre` (`hPre`): the pre-image at the open's input;
* `dataDiscardUpd` ((A)/(B)/(C), coordinator-approved 2026-12-09, the borrowed form, mask-parametric): `wal.Discard`'s
  payload update, from a blank WAL back to `.none`, after the removal (`d.db = none`, nothing pending).

Defs tier: definitions and lemmas, no proof of a Go function. Outside theorem A's cone (nothing in it imports this). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFirstComp
@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Iris.ProofMode
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The member's persistent fact at the WAL store's payload `X`** (T1 (a), H7-d11 2026-12-09; `S.Pm`): `X` is the
store's lifecycle half (`compWalLife`) at the data store's names `g.γbn`, `g.γpn` and some member lifecycle name
`γwf`, and the member invariant over the components' exports at `dc`, `g`. Persistent (an `∃` over an `inv`). -/
def memberInvX (X : WalAbs → IProp GF) (C : CoupleCtx) (dc : DataN) (g : DataG) : IProp GF :=
  iprop(∃ (Cm : MemberCl) (id : w64) (γwf γt : GName),
    ⌜X = compWalLife γwf g.γbn g.γpn g.γwt⌝ ∗ memberInvR (compX Cm id dc g) C γwf dc.γf γt)

instance memberInvX_persistent (X : WalAbs → IProp GF) (C : CoupleCtx) (dc : DataN) (g : DataG) :
    Persistent (memberInvX (GF := GF) X C dc g) := by
  unfold memberInvX memberInvR; infer_instance

/-- **The open's data** (`S.D0`): the abstract backend, `none` read as `∅` (the database the open creates). -/
def btfD0 (d : DataAbs) : backend.Data := d.db.getD ∅

/-- ((iii), H7-d11 2026-12-09) **Code's side at the open's input**: `dataCodeF` without `dataJsTouchOnly` (the removal's
commit logs the unlink of `member/snap/db`, which touch-only excludes; nothing from the open's input on uses it). -/
def dataCodeFo (c : DataN) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop(ghostVar g.γa (1 : Qp).half d ∗
    ∃ (jd J i0 : Fs.Ino), dataView g (.first, J, i0) ∗ Fs.osPathS c.R c.dd (DFrac.own 1) jd ∗
      Fs.osCallPerm (Fs.callKey c.R c.dd) 1 ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗
      ∃ x : Fs.Ino × DirCl × DataSub × backend.Data, ⌜x.1 = jd⌝ ∗ ghostVar g.γdr (1 : Qp).half x)

theorem dataCodeF_o (c : DataN) (g : DataG) (d : DataAbs) : dataCodeF (GF := GF) c g d ⊢ dataCodeFo (GF := GF) c g d := by
  unfold dataCodeF dataCodeFo
  iintro ⟨Ha, %jd, %J, %i0, Hv, Hp, Hc, Hk, %x, %hx, Hr⟩
  iframe Ha
  iexists jd, J, i0
  iframe Hv Hp Hc Hk
  iexists x
  iframe Hr
  ipureintro; exact hx.2

/-- **The open's input** (`S.Fx`), at the data state `d`: the store, code's side at `first` (`dataCodeFo`), nothing
pending and the pre-image tie (no backend, or one before `wal.Create`'s: what the open may find, `bkPreImage`), and the
open's rows `R` (a parameter until the first open lands). -/
def btfFx (R : DataN → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) :
    IProp GF :=
  iprop(isDataStore dc cl g γt ∗ dataCodeFo dc g d ∗
    ⌜d.pend = none ∧ (d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D)⌝ ∗ R dc d)

/-- ((P), H7-d11 2026-12-09) **The backend file's side after the snapshot step** (`S.Fx0`): the store, code's side at
`first` at its row state `x` (`dataCodeFx`), nothing pending, the row past `member/snap`'s creation, and code's rows
`R0` at `x`. -/
def btfFx0 (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore dc cl g γt ∗ ∃ x : Fs.Ino × DirCl × DataSub × backend.Data, dataCodeFx dc g d x ∗
    ⌜d.pend = none ∧ ∃ (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino) (h : Fs.NamesH), x.2.2.1 = some (jm, cm, some (J, h))⌝ ∗
    R0 dc x d)

/-- ((P), H7-d11 2026-12-09; scaffolding until hSS (`bootFirstG.snap.law`, the snapshot step) and `dataBootF` produce
it, SCAFFOLD.md) **Code's removal rows** (named hypothesis of `dataRemoveF_holds`): at the row state `x` naming
`member/snap` at `J` with history `h`, code's rows `R0` give exactly `removeBackendDurably.spec`'s pre (the invariants,
the snapshot directory's path and call permission, code's half of its claim on `db`), and, from what the call returns
with `db` gone, the open's rows `R` at the removal's outcome `{d with db := none}`. -/
abbrev btfRmRows.law (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → DataAbs → IProp GF) : Prop :=
  ∀ (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino)
    (h : Fs.NamesH), x.2.2.1 = some (jm, cm, some (J, h)) →
    R0 dc x d ⊢ ∃ (dq : DFrac) (qc : Qp), Fs.osInv ∗ Fs.osSharedInv dc.R ∗
      Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J ∗ Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
      (∀ h' : Fs.NamesH, ⌜h'.cur !! go!"db" = none⌝ -∗ Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J -∗
        Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc -∗
        Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h' -∗ R dc { d with db := none })

/-- **`btfRmRows.law`'s literal witness, `R0`**: the rows themselves at the row's `(J, h)`. -/
def btfR0lit (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) : IProp GF :=
  match x.2.2.1 with
  | some (_, _, some (J, h)) => iprop(∃ (dq : DFrac) (qc : Qp), Fs.osInv ∗ Fs.osSharedInv dc.R ∗
      Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J ∗ Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h)
  | _ => iprop(False)

/-- **The literal witness, `R`** (`btfRmRows.law`'s and `btfKeep.law`'s): code's rows as before the removal (no WAL,
`hNoWal`), or no `db` and what the removal returns. -/
def btfRlit (dc : DataN) (d : DataAbs) : IProp GF :=
  iprop((∃ x : Fs.Ino × DirCl × DataSub × backend.Data, btfR0lit dc x d) ∨
    ⌜d.db = none⌝ ∗ ∃ (J : Fs.Ino) (h : Fs.NamesH) (dq : DFrac) (qc : Qp), ⌜h.cur !! go!"db" = none⌝ ∗
    Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J ∗ Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc ∗
    Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h)

/-- **`btfRmRows.law` is satisfiable** (non-vacuity, at the literal rows). -/
theorem btfRmRows_lit : btfRmRows.law (GF := GF) btfR0lit btfRlit := by
  intro dc x d jm cm J h hx
  simp only [btfR0lit, hx]
  iintro ⟨%dq, %qc, Hi, Hs, Hp, Hc, Hn⟩
  iexists dq, qc
  iframe Hi Hs Hp Hc Hn
  iintro %h' %hh Hp Hc Hn
  unfold btfRlit
  iright
  isplitr
  · ipureintro; rfl
  iexists J, h', dq, qc
  iframe Hp Hc Hn
  ipureintro; exact hh

/-- (H7-d11 2026-12-09; scaffolding until hSS produces `R0` and the open defines `R`, SCAFFOLD.md) **Code's rows with no
removal** (named hypothesis of `hNoWal_none`): with no WAL (`wal.Exist`'s `false`) the backend file stays, and code's
rows after the snapshot step are the open's. -/
abbrev btfKeep.law (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → DataAbs → IProp GF) : Prop :=
  ∀ (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs), R0 dc x d ⊢ R dc d

/-- **`btfKeep.law` is satisfiable** at the literal rows. -/
theorem btfKeep_lit : btfKeep.law (GF := GF) btfR0lit btfRlit := by
  intro dc x d
  unfold btfRlit
  iintro H
  ileft
  iexists x
  iexact H

theorem dataCodeFx_o (c : DataN) (g : DataG) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) :
    dataCodeFx (GF := GF) c g d x ⊢ dataCodeFo (GF := GF) c g d := by
  unfold dataCodeFx dataCodeFo
  iintro ⟨Ha, %jd, %J, %i0, Hv, Hp, Hc, Hk, %hx, Hr⟩
  iframe Ha
  iexists jd, J, i0
  iframe Hv Hp Hc Hk
  iexists x
  iframe Hr
  ipureintro; exact hx.2

open backend storage in
/-- (PENDING, H7-d11 2026-12-09; escalated by the H7 lead to the coordinator: proving-2, the tie at `walRWF`'s
incarnation; proving-3, the refutation at matching incarnations) **The WAL side's refutation of a named WAL at
`wal.Exist`'s checked `false` pin** (`hNoWal`'s `walNamed` arm at `.none`). Not vouched for as stated: `walNamed` is
persistent and per incarnation, and the tie names any `j`, not `walRWF`'s `i`. A hypothesis of `hNoWal_none` only.
(H7 2026-12-09: `γnm` threaded mechanically after γnm fix (A); stale against `hNoWal`'s new tie (`walNamedMark γnm`,
`ic.2 = 0`), which `walCheckedF_noMark` refutes: restating `hNoWal_none` over it is the data successor's task.) -/
abbrev hNoWalNamed.pending : Prop :=
  ∀ (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γnm γtw : GName) (i : Nat) (ic : w64 × w64),
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm w ∗ X w)) (token γtw) ∗
      walRWF γw γk γhw .none (some (i, true, ic)) ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(∃ i : Nat, WalFs.walNamed a.dir i)) ⊢ |NC={⊤}=> ⌜False⌝

open backend storage in
/-- (H7-d11 2026-12-09) **`hNoWal` at `.none`**, on `S.Fx0 = btfFx0 R0` and `S.Fx = btfFx R`: the tie's pure arm is
`btfFx`'s pre-image fact; its `walNamed` arm is refuted by `hNoWalNamed.pending`; code's side drops touch-only
(`dataCodeFx_o`) and its rows pass through (`btfKeep.law`). -/
theorem hNoWal_none (S : BtFData GF) (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → DataAbs → IProp GF)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = btfFx0 R0 dc cl g γt d)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = btfFx R dc cl g γt d)
    (hK : btfKeep.law R0 R) (hN : hNoWalNamed.pending (GF := GF)) :
    ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γnm γtw : GName) (d : DataAbs) (i : Nat)
      (ic : w64 × w64), dc.dd = cfg.DataDir' → a.dir = srvWalDirOf cfg.DataDir' →
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm w ∗ X w)) (token γtw) ∗
      S.Pm X cl.C dc g ∗
      (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(∃ i : Nat, WalFs.walNamed a.dir i))) ∗
      bootFs.walPartK cfg a ∗ walRWF γw γk γhw .none (some (i, true, ic)) ∗ S.Fx0 cfg dc cl g γt d ⊢
      |NC={⊤}=> (bootFs.walPartK cfg a ∗ walRWF γw γk γhw .none (some (i, true, ic)) ∗ S.Fx cfg dc cl g γt d) := by
  intro cfg dc cl g γt a X γw γk γhw γnm γtw d i ic hdd hdir
  rw [hFx0, hFx]
  unfold btfFx0 btfFx ncfupd
  iintro ⟨Hws, -, Htie, Hpart, Hrw, Hds, %x, Hcx, %hp, HR0⟩ Hnc
  icases Htie with (%ht | Hn)
  · imodintro
    isplitl [Hnc]
    · iexact Hnc
    isplitl [Hpart]
    · iexact Hpart
    isplitl [Hrw]
    · iexact Hrw
    isplitl [Hds]
    · iexact Hds
    isplitl [Hcx]
    · iapply dataCodeFx_o; iexact Hcx
    isplitr
    · ipureintro; exact ⟨hp.1, ht⟩
    iapply hK; iexact HR0
  · ihave Hf : iprop(|NC={⊤}=> ⌜False⌝) $$ [Hws Hrw Hn]
    · iapply (hN a X γw γk γhw γnm γtw i ic)
      isplitl [Hws]
      · iexact Hws
      isplitl [Hrw]
      · iexact Hrw
      · iexact Hn
    imod Hf $$ Hnc with ⟨-, %hf⟩
    exact hf.elim

/-- **`hPre`**: the pre-image at the open's input (`∅` at no backend, `bkPreImage`'s left arm). -/
theorem btfFx_pre (R : DataN → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) :
    btfFx R dc cl g γt d ⊢ ⌜bkImage.bkPreImage (btfD0 d)⌝ := by
  unfold btfFx
  iintro ⟨-, -, %h, -⟩
  ipureintro
  obtain ⟨-, h | ⟨D, hD, hp⟩⟩ := h
  · simp only [btfD0, h, Option.getD_none]; exact .inl rfl
  · simp only [btfD0, hD, Option.getD_some]; exact hp

local instance : Inhabited WalFresh := ⟨.none⟩
local instance : Inhabited DbFresh := ⟨.absent⟩

instance walSaved_timeless' (γw : GName) (md : WalMeta) :
    Timeless (Perennial.EtcdGrove.Robust.walSaved (GF := GF) γw md) := by
  unfold Perennial.EtcdGrove.Robust.walSaved; infer_instance

/-- The store's pending mark is one resource at every phase that is not pending. -/
theorem compPendK_notPend_eq (γpn γwt : GName) (k k' : WalFresh) (hk : ∀ md, k ≠ .pending md)
    (hk' : ∀ md, k' ≠ .pending md) : compPendK (GF := GF) γpn γwt k = compPendK γpn γwt k' := by
  cases k with
  | pending md => exact absurd rfl (hk md)
  | _ => cases k' with
    | pending md => exact absurd rfl (hk' md)
    | _ => rfl

/-- `dataBody_absent`, keeping its resources. -/
theorem dataBody_absent_keep (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (ph : Perennial.EtcdGrove.Robust.DataPh)
    (b : DbFresh) (hdb : d.db = none) (hp : d.pend = none) :
    dataBodyAt c cl g d ph ∗ dataFresh c.γf (1 : Qp).half b ⊢
      (dataBodyAt c cl g d ph ∗ dataFresh c.γf (1 : Qp).half b) ∗ ⌜b = .absent⌝ :=
  persistent_entails_left (dataBody_absent c cl g d ph b hdb hp)

/-- **`wal.Discard`'s payload update after the removal** ((A)/(B)/(C), the borrowed form, mask-parametric): at no backend
and nothing pending (the removal's post, `dataFirstLife_close`), the member's fact, the store, `notCrashed` and code's
half of the data state (borrowed from `S.Fx` and given back) move the WAL store's payload from a blank WAL back to `.none`:
the store's lifecycle half and the member's from `unsaved md` to `.none` (`walFresh_update`), the member's arm at the
data rep's stage, which is `absent` (`dataBody_absent`), where `phaseOk .none .absent` holds. The generation's marks
(`walUnbornG`, `compPendK`'s halves) do not move (`.none` and `.unsaved` are both not pending). Only the timeless parts
of the member invariant's content are taken out of their later (no credit). -/
theorem dataDiscardUpd (X : WalAbs → IProp GF) (C : CoupleCtx) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (E : CoPset) (hmE : ↑memberN ⊆ E) (hdE : ↑dataN ⊆ E)
    (hmd : ↑memberN ## (↑dataN : CoPset)) (hdb : d.db = none) (hp : d.pend = none) (md : WalMeta) :
    memberInvX X C dc g ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ isDataStore dc cl g γt -∗
      ghostVar g.γa (1 : Qp).half d -∗ X (.made md [] 0) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γa (1 : Qp).half d ∗ X .none := by
  unfold memberInvX memberInvR compX
  dsimp only
  iintro ⟨%Cm, %id, %γwf, %γt', %hX, #Hmi⟩ Hnc #Hds Hγ HX
  subst hX
  unfold compWalLife compWalLifeU
  icases HX with (⟨%k, %hk, Hwf, Hun, Hpk⟩ | ⟨%md', %hb, -, -⟩)
  · obtain rfl : k = .unsaved md := by simp only [WalAbs.fresh?, Option.some.injEq] at hk; exact hk.symm
    unfold isDataStore
    icases Hds with ⟨#Hinv, -⟩
    iinv Hinv with Hr Hclose
    imod Hr
    icases Hr with (Hr | ⟨Hcr, -⟩)
    · iunfold dataRep at Hr
      icases Hr with ⟨%d0, Hγ0, %ph, Hb⟩
      icases ghostVar_agree g.γa _ _ _ _ $$ Hγ Hγ0 with %hd
      subst hd
      iinv Hmi with Hm Hcm
      icases Hm with (⟨%k', %b, Hwm, Hdm, Hrest⟩ | ⟨%md2, Hs, -⟩ | ⟨Hcr, -⟩)
      · imod Hwm
        imod Hdm
        icases dataBody_absent_keep dc cl g d ph b hdb hp $$ [Hb Hdm] with ⟨⟨Hb, Hdm⟩, %hab⟩
        · isplitl [Hb]
          · iexact Hb
          · iexact Hdm
        subst hab
        imod Perennial.EtcdGrove.Robust.walFresh_update γwf _ _ .none $$ [Hwf Hwm] with ⟨Hwf, Hwm⟩
        · isplitl [Hwf]
          · iexact Hwf
          · iexact Hwm
        imod Hcm $$ [Hwm Hdm Hrest] with -
        · inext
          icases Hrest with ⟨-, -, Hu⟩
          ileft
          iexists WalFresh.none, DbFresh.absent
          isplitl [Hwm]
          · iexact Hwm
          isplitl [Hdm]
          · iexact Hdm
          isplitr [Hu]
          · ipureintro; simp [phaseOk]
          isplitr [Hu]
          · simp only [pendingCerts]; iempintro
          · iexact Hu
        imod Hclose $$ [Hγ0 Hb] with -
        · inext
          ileft
          iunfold dataRep
          iexists d
          isplitl [Hγ0]
          · iexact Hγ0
          iexists ph
          iexact Hb
        imodintro
        isplitl [Hnc]
        · iexact Hnc
        isplitl [Hγ]
        · iexact Hγ
        ileft
        iexists WalFresh.none
        isplitr
        · ipureintro; rfl
        isplitl [Hwf]
        · iexact Hwf
        isplitl [Hun]
        · iexact Hun
        rw [compPendK_notPend_eq g.γpn g.γwt WalFresh.none (.unsaved md) (by intro _ h; cases h) (by intro _ h; cases h)]
        iexact Hpk
      · imod Hs
        iexfalso
        unfold Perennial.EtcdGrove.Robust.walFresh Perennial.EtcdGrove.Robust.walSaved
        icases dghostVar_agree γwf _ _ _ _ $$ Hwf Hs with %h
        cases h
      · imod Hcr
        iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  · iexfalso; ipureintro; simp [WalAbs.born] at hb

/-- **`dataDiscardUpd` at `wal.Discard`'s commit mask** (B): `walAuMask \ ↑walStoreN`, given the member's and the
data store's namespaces inside it. -/
theorem dataDiscardUpd_disc (X : WalAbs → IProp GF) (C : CoupleCtx) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (hmE : ↑memberN ⊆ WalFs.walAuMask \ ↑walStoreN)
    (hdE : ↑dataN ⊆ WalFs.walAuMask \ ↑walStoreN)
    (hmd : ↑memberN ## (↑dataN : CoPset)) (hdb : d.db = none) (hp : d.pend = none) (md : WalMeta) :
    memberInvX X C dc g ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ isDataStore dc cl g γt -∗
      ghostVar g.γa (1 : Qp).half d -∗ X (.made md [] 0) ={WalFs.walAuMask \ ↑walStoreN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γa (1 : Qp).half d ∗ X .none :=
  dataDiscardUpd X C dc cl g γt d _ hmE hdE hmd hdb hp md


open Iris.Std Fs WalFs in
/-- A namespace `nroot.@s` with `s` none of the file extension's, the WAL's and the WAL store's is inside `wal.Discard`'s
commit mask `walAuMask \ ↑walStoreN`. -/
theorem nroot_sub_disc (s : String) (h1 : s ≠ "osfs") (h2 : s ≠ "osfsShared") (h3 : s ≠ "walfs")
    (h4 : s ≠ "robustWalStore") :
    (↑(nroot.@s) : CoPset) ⊆ walAuMask \ ↑walStoreN := by
  have h1' : (↑(nroot.@s) : CoPset) ## ↑osN := ndot_ne_disjoint nroot h1
  have e2 : (↑(nroot.@s) : CoPset) ## ↑osShN := ndot_ne_disjoint nroot h2
  have e3 : (↑(nroot.@s) : CoPset) ## ↑walN := ndot_ne_disjoint nroot h3
  have e4 : (↑(nroot.@s) : CoPset) ## ↑walStoreN := ndot_ne_disjoint nroot h4
  intro p hp
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1' p ⟨hp, hn⟩⟩, fun hn => e2 p ⟨hp, hn⟩⟩, fun hn => e3 p ⟨hp, hn⟩⟩,
    fun hn => e4 p ⟨hp, hn⟩⟩

open Iris.Std Fs WalFs in
/-- The member invariant's namespace is in `wal.Discard`'s commit mask (MR8′'s premise). -/
theorem memberN_sub_disc : (↑memberN : CoPset) ⊆ walAuMask \ ↑walStoreN :=
  nroot_sub_disc _ (by decide) (by decide) (by decide) (by decide)

open Iris.Std Fs WalFs in
/-- The data store's namespace is in `wal.Discard`'s commit mask. -/
theorem dataN_sub_disc : (↑dataN : CoPset) ⊆ walAuMask \ ↑walStoreN :=
  nroot_sub_disc _ (by decide) (by decide) (by decide) (by decide)

theorem memberN_disj_dataN : (↑memberN : CoPset) ## (↑dataN : CoPset) := ndot_ne_disjoint nroot (by decide)

/-- **`dataDiscardUpd` at `wal.Discard`'s commit mask**, its side conditions discharged. -/
theorem dataDiscardUpd_disc' (X : WalAbs → IProp GF) (C : CoupleCtx) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (hdb : d.db = none) (hp : d.pend = none) (md : WalMeta) :
    memberInvX X C dc g ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ isDataStore dc cl g γt -∗
      ghostVar g.γa (1 : Qp).half d -∗ X (.made md [] 0) ={WalFs.walAuMask \ ↑walStoreN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γa (1 : Qp).half d ∗ X .none :=
  dataDiscardUpd X C dc cl g γt d _ memberN_sub_disc dataN_sub_disc memberN_disj_dataN hdb hp md

/-- **`dataDiscardUpdF.law`** (MR10's text) for any data side whose `Pm` is `memberInvX` and whose `Fx` is `btfFx R`. -/
theorem dataDiscardUpdF_holds (S : BtFData GF) (R : DataN → DataAbs → IProp GF)
    (hPm : ∀ X C dc g, S.Pm X C dc g = memberInvX X C dc g)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = btfFx R dc cl g γt d) :
    dataDiscardUpdF.law S := by
  intro cfg X dc cl g γt d _ hdb
  simp only [hPm, hFx, btfDiscUpd]
  unfold btfFx dataCodeFo
  iintro #Hm %md Hnc ⟨#Hds, ⟨Hγ, Hrest⟩, %hpd, HR⟩ HX
  imod dataDiscardUpd_disc' X cl.C dc cl g γt d hdb hpd.1 md $$ Hm Hnc Hds Hγ HX with ⟨Hnc, Hγ, HX⟩
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  isplitr [HX]
  · isplitr
    · iexact Hds
    isplitl [Hγ Hrest]
    · isplitl [Hγ]
      · iexact Hγ
      · iexact Hrest
    isplitr
    · ipureintro; exact hpd
    · iexact HR
  · iexact HX

/-- (W1 rev., H7-d11 2026-12-09) **The removal's unlink, the abstract ghost step** (in `removeBackendDurably`'s AU at
the unlink, independent of the file-level claim): the data store's `.first` body at rest with a backend `D` moves to
the window state `{d with db := none, pend := some D}` (a crash may still find the file), its lifecycle tie and payload
kept at `d` (`dataFirstLife_lend`), with the half of the generation's not-written mark the WAL store lends at its
not-pending phase `k` (`compPendK_lend`: the body's window token goes to the store). The file rows (`dataDirs`,
`dataDbFirst`) are untouched here: the unlink's outcome on them is the claim-dependent step. -/
theorem dataFirst_unlinkAbs (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (D : backend.Data)
    (k : WalFresh) (hdb : d.db = some D) (hp : d.pend = none) (hnp : ∀ md, k ≠ .pending md) :
    dataBodyAt c cl g d .first ∗ compPendK g.γpn g.γwt k ⊢
      dataBodyAt c cl g { d with db := none, pend := some D } .first ∗ compPendK g.γpn g.γwt k := by
  have hd : ({ { d with db := none, pend := some D } with db := some D, pend := none } : DataAbs) = d := by
    cases d; simp_all
  have hsnB : ∀ m, dataSnapsB (GF := GF) c g m { d with db := none, pend := some D } = dataSnapsB c g m d := by
    intro m; cases d; rfl
  simp only [dataBodyAt]
  iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %htie, Hfr, Hl, ⟨%x, Hx, %hx⟩, Hdirs, Hdbf, Hsn, Hdb⟩, Hk⟩
  obtain ⟨hft, hgone, hsn⟩ := htie
  have hDd : D = Dd := by
    rcases hft with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hdb] at h1; exact h1
    · rw [hdb] at h1; cases h1
  iunfold dataFirstLife at Hl
  icases Hl with (⟨%hf, HKL, Ht⟩ | ⟨%D', %hw, -, -⟩)
  · ihave ⟨Hk, Hh⟩ := compPendK_lend g.γpn g.γwt k hnp $$ [Hk Ht]
    · isplitl [Hk]
      · iexact Hk
      · iexact Ht
    isplitr [Hk]
    · iexists blank, jd, cd, ms, n, Dd, b
      isplitr
      · ipureintro
        exact ⟨.inr ⟨rfl, by rw [hDd]⟩, fun _ _ _ => .inl rfl, hsn⟩
      isplitl [Hfr]
      · iexact Hfr
      isplitl [HKL Hh]
      · iunfold dataFirstLife
        iright
        iexists D
        isplitr
        · ipureintro; exact ⟨rfl, rfl, by rw [hd]; exact hf⟩
        rw [hd]
        isplitl [HKL]
        · iexact HKL
        · iexact Hh
      isplitl [Hx]
      · iexists x
        isplitl [Hx]
        · iexact Hx
        · ipureintro; exact ⟨hx.1, fun _ _ => by rw [hx.1]; exact Nat.zero_le _⟩
      isplitl [Hdirs]
      · iexact Hdirs
      isplitl [Hdbf]
      · iexact Hdbf
      isplitl [Hsn]
      · rw [hsnB]; iexact Hsn
      · iexact Hdb
    · iexact Hk
  · iexfalso; ipureintro; rw [hw.2.1] at hp; cases hp

/-- (W1 rev., H7-d11 2026-12-09) **The removal's return, the lifecycle step** (claim-independent): in the window
(`dataWinTie`), with both lifecycle halves at the window's stage `b` and the WAL store's pending mark at a not-pending
phase `k`, the lent half goes back to the store and the window token back to the rest arm (`compPendK_return`), the
lifecycle moves to `absent`, the abstract state to nothing pending, the payload is dropped. -/
theorem dataFirstLife_closeK (cl : DataCl GF) (g : DataG) (γf : GName) (d : DataAbs) (b : DbFresh) (D : backend.Data)
    (k : WalFresh) (hw : dataWinTie cl.C d b D) (hnp : ∀ md, k ≠ .pending md) :
    dataFirstLife cl g d b ∗ dataFresh γf (1 : Qp).half b ∗ dataFresh γf (1 : Qp).half b ∗ compPendK g.γpn g.γwt k ==∗
      dataFirstLife cl g { d with pend := none } .absent ∗ dataFresh γf (1 : Qp).half .absent ∗
        dataFresh γf (1 : Qp).half .absent ∗ compPendK g.γpn g.γwt k := by
  iintro ⟨Hl, Hf1, Hf2, Hk⟩
  iunfold dataFirstLife at Hl
  icases Hl with (⟨%hf, -, -⟩ | ⟨%D', %hw', -, Hh⟩)
  · iexfalso; ipureintro
    obtain ⟨h1, h2, -⟩ := hw
    cases b with
    | absent => rw [hf.2] at h2; cases h2
    | stage _ => have := hf.1; rw [h1] at this; cases this
  · ihave ⟨Hk, Ht⟩ := compPendK_return g.γpn g.γwt k hnp $$ [Hk Hh]
    · isplitl [Hk]
      · iexact Hk
      · iexact Hh
    unfold dataFresh
    imod dghostVar_update_halves (some DbFresh.absent : Option DbFresh) γf _ _ $$ Hf1 Hf2 with ⟨Hf1, Hf2⟩
    imodintro
    isplitl [Ht]
    · iunfold dataFirstLife
      ileft
      isplitr
      · ipureintro; exact ⟨hw'.1, rfl⟩
      isplitr [Ht]
      · iapply dataKBLeft_gone cl (by simp [hw'.1])
      · iexact Ht
    isplitl [Hf1]
    · iexact Hf1
    isplitl [Hf2]
    · iexact Hf2
    · iexact Hk

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
