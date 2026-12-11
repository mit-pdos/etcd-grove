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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalOps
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
`γwf`, and the member invariant over the components' exports at `dc`, `g` (F12 T6: and the WAL store's names `γnm`,
`γhw`, `γds`, for the unsaved WAL's tie). Persistent (an `∃` over an `inv`). -/
def memberInvX (X : WalAbs → IProp GF) (cl : DataCl GF) (dc : DataN) (g : DataG) (γnm γhw γds : GName) : IProp GF :=
  iprop(∃ (Cm : MemberCl) (id : w64) (γwf γt γrl : GName) (KBs : IProp GF),
    -- (hKBnone (C′), E #84 7591413896) the tie's shot side, timeless, and the client's reset at the removal; (#92
    -- KBshoot, E #92 7609354561) and `wal.Create`'s shot into it (`DataClF.KBshoot`, spent by `btfCreShoot`)
    ⌜Timeless KBs ∧ (cl.KBown ∗ KBs ⊢ |==> (cl.KBnone ∗ cl.KBown)) ∧ (cl.KBnone ⊢ |==> KBs)⌝ ∗
    ⌜X = compWalLife γwf g.γbn g.γpn g.γwt⌝ ∗
    memberInvR (compX Cm id dc g γrl) cl.C cl.KBnone KBs γwf dc.γf γt γnm γhw γds)

instance memberInvX_persistent (X : WalAbs → IProp GF) (cl : DataCl GF) (dc : DataN) (g : DataG) (γnm γhw γds : GName) :
    Persistent (memberInvX (GF := GF) X cl dc g γnm γhw γds) := by
  unfold memberInvX memberInvR; infer_instance

/-- **The member's fact with its snapshot location** (`btfDataC`'s `Pm`): `memberInvX`, and the member's snapshot
location is the data store's `dc.γd` (the map `compX.unborn` holds is at `dc.γd`, so the snapshot step can hand it out
there, `compX_takeSnapMapG`'s `hd`). Persistent. -/
def memberInvXs (X : WalAbs → IProp GF) (cl : DataCl GF) (dc : DataN) (g : DataG) (γnm γhw γds : GName) : IProp GF :=
  iprop(∃ (Cm : MemberCl) (id : w64) (γwf γt γrl : GName) (KBs : IProp GF),
    ⌜Timeless KBs ∧ (cl.KBown ∗ KBs ⊢ |==> (cl.KBnone ∗ cl.KBown)) ∧ (cl.KBnone ⊢ |==> KBs)⌝ ∗
    ⌜X = compWalLife γwf g.γbn g.γpn g.γwt ∧ Cm.γ.snapLoc id = some dc.γd⌝ ∗
      memberInvR (compX Cm id dc g γrl) cl.C cl.KBnone KBs γwf dc.γf γt γnm γhw γds)

instance memberInvXs_persistent (X : WalAbs → IProp GF) (cl : DataCl GF) (dc : DataN) (g : DataG)
    (γnm γhw γds : GName) : Persistent (memberInvXs (GF := GF) X cl dc g γnm γhw γds) := by
  unfold memberInvXs memberInvR; infer_instance

/-- `memberInvXs` forgets its tie. -/
theorem memberInvXs_x (X : WalAbs → IProp GF) (cl : DataCl GF) (dc : DataN) (g : DataG) (γnm γhw γds : GName) :
    memberInvXs (GF := GF) X cl dc g γnm γhw γds ⊢ memberInvX X cl dc g γnm γhw γds := by
  unfold memberInvXs memberInvX
  iintro ⟨%Cm, %id, %γwf, %γt, %γrl, %KBs, %hK, %h, Hm⟩
  iexists Cm, id, γwf, γt, γrl, KBs
  iframe Hm
  ipureintro; exact ⟨hK, h.1⟩

/-- **The open's data** (`S.D0`): the abstract backend, `none` read as `∅` (the database the open creates). -/
def btfD0 (d : DataAbs) : backend.Data := d.db.getD ∅

/-- ((iii), H7-d11 2026-12-09) **Code's side at the open's input**: `dataCodeF` without `dataJsTouchOnly` (the removal's
commit logs the unlink of `member/snap/db`, which touch-only excludes; nothing from the open's input on uses it).
(D30, #92 7611183093) Some share of the data directory's call permission, not the whole: `dataHalfKA` (code's after the
snapshot step) holds another. -/
def dataCodeFo (c : DataN) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop(ghostVar g.γa (1 : Qp).half d ∗
    ∃ (jd J i0 : Fs.Ino), dataView g (.first, J, i0) ∗ Fs.osPathS c.R c.dd (DFrac.own 1) jd ∗
      (∃ q : Qp, Fs.osCallPerm (Fs.callKey c.R c.dd) q) ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗
      ∃ x : Fs.Ino × DirCl × DataSub × backend.Data, ⌜x.1 = jd⌝ ∗ ghostVar g.γdr (1 : Qp).half x)

/-- **The open's input** (`S.Fx`), at the data state `d`: the store, code's side at `first` (`dataCodeFo`), nothing
pending and the pre-image tie (no backend, or one before `wal.Create`'s: what the open may find, `bkPreImage`), and the
open's rows `R` (a parameter until the first open lands). -/
def btfFx (R : DataN → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) :
    IProp GF :=
  iprop(isDataStore dc cl g γt ∗ dataCodeFo dc g d ∗
    ⌜d.pend = none ∧ (d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D)⌝ ∗ R dc d ∗
    ∃ γk : GName, dataPin g.γps γk)

/-- (D30, #92 7611183093) **Code's side after the snapshot step, at its row state `x`**: `dataCodeFx` without code's
halves of the directories' claims (`dataRowC`: after the snapshot step they are `dataHalfKA`'s, `bootFirstG.snap.law`'s
post) and at some share of the data directory's call permission (`dataHalfKA` holds another). -/
def dataCodeFx0 (c : DataN) (g : DataG) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) : IProp GF :=
  iprop(ghostVar g.γa (1 : Qp).half d ∗
    ∃ (jd J i0 : Fs.Ino), dataView g (.first, J, i0) ∗ Fs.osPathS c.R c.dd (DFrac.own 1) jd ∗
      (∃ q : Qp, Fs.osCallPerm (Fs.callKey c.R c.dd) q) ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗
      ⌜dataJsTouchOnly x ∧ x.1 = jd⌝ ∗ ghostVar g.γdr (1 : Qp).half x)

/-- `dataCodeFx` splits into `dataCodeFx0` and code's halves of the claims (`dataRowC`). -/
theorem dataCodeFx_x0 (c : DataN) (g : DataG) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) :
    dataCodeFx (GF := GF) c g d x ⊢ dataCodeFx0 (GF := GF) c g d x ∗ dataRowC x := by
  unfold dataCodeFx dataCodeFx0
  iintro ⟨Ha, %jd, %J, %i0, Hv, Hp, Hc, Hk, %hx, Hr, Hrc⟩
  iframe Hrc Ha
  iexists jd, J, i0
  iframe Hv Hp Hk Hr
  isplitl [Hc]
  · iexists 1; iexact Hc
  ipureintro; exact ⟨hx.1, hx.2.1⟩

/-- ((P), H7-d11 2026-12-09) **The backend file's side after the snapshot step** (`S.Fx0`): the store, code's side at
`first` at its row state `x` (`dataCodeFx`), nothing pending, the row past `member/snap`'s creation, and code's rows
`R0` at `x`. -/
def btfFx0 (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore dc cl g γt ∗ ∃ x : Fs.Ino × DirCl × DataSub × backend.Data, dataCodeFx0 dc g d x ∗
    ⌜d.pend = none ∧ ∃ (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino) (h : Fs.NamesH), x.2.2.1 = some (jm, cm, some (J, h))⌝ ∗
    R0 dc x d ∗ ∃ γk : GName, dataPin g.γps γk)

/-- ((P), H7-d11 2026-12-09; scaffolding until hSS (`bootFirstG.snap.law`, the snapshot step) and `dataBootF` produce
it, SCAFFOLD.md) **Code's removal rows** (named hypothesis of `dataRemoveF_holds`): at the row state `x` naming
`member/snap` at `J` with history `h`, code's rows `R0` give exactly `removeBackendDurably.spec`'s pre (the invariants,
the snapshot directory's path and call permission, code's half of its claim on `db`), and, from what the call returns
with `db` gone, the open's rows `R` at the removal's outcome `{d with db := none}`. -/
abbrev btfRmRows.law (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → DataAbs → IProp GF) : Prop :=
  ∀ (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino)
    (h : Fs.NamesH), x.2.2.1 = some (jm, cm, some (J, h)) →
    R0 dc x d ⊢ ∃ (dq : DFrac) (qc : Qp),
      -- (H7-data2 2026-12-09) the spec's pure premises: the data directory fits, `db` names nothing or a file
      ⌜Fs.DirFits dc.dd ∧ (h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i))⌝ ∗
      Fs.osInv ∗ Fs.osSharedInv dc.R ∗
      Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J ∗ Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
      (∀ h' : Fs.NamesH, ⌜h'.cur !! go!"db" = none⌝ -∗ Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J -∗
        Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc -∗
        Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h' -∗ R dc { d with db := none })

/-- **`btfRmRows.law`'s literal witness, `R0`**: the rows themselves at the row's `(J, h)`. -/
def btfR0lit (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) : IProp GF :=
  match x.2.2.1 with
  | some (_, _, some (J, h)) => iprop(∃ (dq : DFrac) (qc : Qp),
      ⌜Fs.DirFits dc.dd ∧ (h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i))⌝ ∗
      Fs.osInv ∗ Fs.osSharedInv dc.R ∗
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
  iintro ⟨%dq, %qc, %hf, Hi, Hs, Hp, Hc, Hn⟩
  iexists dq, qc
  isplitr
  · ipureintro; exact hf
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
    dataCodeFx0 (GF := GF) c g d x ⊢ dataCodeFo (GF := GF) c g d := by
  unfold dataCodeFx0 dataCodeFo
  iintro ⟨Ha, %jd, %J, %i0, Hv, Hp, Hc, Hk, %hx, Hr⟩
  iframe Ha
  iexists jd, J, i0
  iframe Hv Hp Hc Hk
  iexists x
  iframe Hr
  ipureintro; exact hx.2

open backend storage in
/-- (H7-d11 2026-12-09; restated by H7-data2 2026-12-09 at `hNoWal`'s current text, `BootFirstComp.lean`) **`hNoWal`**,
on `S.Fx0 = btfFx0 R0` and `S.Fx = btfFx R`: the tie's pure arm is `btfFx`'s pre-image fact; its WAL arm, the store's
named mark, is refuted at `wal.Exist`'s checked pin (`ic.2 = 0`) by `walCheckedF_noMark` (at either of `Exist`'s states
`w'`); code's side drops touch-only (`dataCodeFx_o`) and its rows pass through (`btfKeep.law`). The WAL package's
`Assumptions` instance is `walCheckedF_noMark`'s section variable. -/
theorem hNoWal_none [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] (S : BtFData GF) (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → DataAbs → IProp GF)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = btfFx0 R0 dc cl g γt d)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = btfFx R dc cl g γt d)
    (hK : btfKeep.law R0 R) :
    ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (d : DataAbs) (w' : WalAbs)
      (i : Nat) (ic : w64 × w64), dc.dd = cfg.DataDir' → a.dir = srvWalDirOf cfg.DataDir' →
      (w' = .none ∨ ∃ md, w' = .made md [] 0) →
      ic.2 = W64 0 →
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      S.Pm X cl dc g γnm γhw γds ∗
      (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
        iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i)) ∗
      bootFs.walPartK cfg a ∗ walRWF γw γk γhw γhw2 w' (some (i, true, ic)) ∗ S.Fx0 cfg dc cl g γt d ⊢
      |NC={⊤}=> (bootFs.walPartK cfg a ∗ walRWF γw γk γhw γhw2 w' (some (i, true, ic)) ∗ S.Fx cfg dc cl g γt d) := by
  intro cfg dc cl g γt a X γw γk γhw γhw2 γnm γds γtw d w' i ic hdd hdir hw' hic
  rw [hFx0, hFx]
  unfold btfFx0 btfFx ncfupd
  iintro ⟨Hws, -, Htie, Hpart, Hrw, Hds, %x, Hcx, %hp, HR0, %γp, #Hpin⟩ Hnc
  icases Htie with (%ht | ⟨%j, Hmk⟩)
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
    isplitl [HR0]
    · iapply hK; iexact HR0
    iexists γp; iexact Hpin
  · ihave Hf : iprop(|={⊤}=> False) $$ [Hws Hrw Hmk Hnc]
    · iapply (walCheckedF_noMark a X (token γtw) γw γk γhw γhw2 γnm γds w' i ic j ⊤ CoPset.subseteq_top hic)
      iframe Hws Hrw Hmk Hnc
    imod Hf
    iexfalso
    iexact Hf

/-- **`hPre`**: the pre-image at the open's input (`∅` at no backend, `bkPreImage`'s left arm). -/
theorem btfFx_pre (R : DataN → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) :
    btfFx R dc cl g γt d ⊢ ⌜bkImage.bkPreImage (btfD0 d)⌝ := by
  unfold btfFx
  iintro ⟨-, -, %h, -⟩
  ipureintro
  obtain ⟨-, h | ⟨D, hD, hp⟩⟩ := h
  · simp only [btfD0, h, Option.getD_none]; exact .inl rfl
  · simp only [btfD0, hD, Option.getD_some]; exact hp

/-- (H7-data2 2026-12-09) **The data side's open mode** (`S.mf`, the no-WAL path's create open): `dataMd` at the store's
certificate and output at the open's inputs `fo` (#92 D28 (2), saved at `fo.gic`/`fo.gout`) and the first start's open token `g.γfo`
(`DataFirstOpen.dataMdG`'s value, stated here over `DataRestartOpen.dataMd`, which this file imports). -/
def btfMf (_cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (_dc : DataN) (cl : DataCl GF) (g : DataG)
    (_γt : GName) (fo : DataFO GF) : backend.BModeF HasLC.hasLC GF :=
  dataMd g cl fo.IC fo.Out fo.gic fo.gout g.γfo

/-- **`hmd`** at `btfMf`: the mode's tag is the opened inode. -/
theorem btfMf_tagOf (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (fo : DataFO GF) (i : Fs.Ino) : ((btfMf cfg dc cl g γt fo).at i).tagOf = some i :=
  dataMd_tagOf g cl fo.IC fo.Out fo.gic fo.gout g.γfo i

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

theorem walFresh_agreeK (γ : GName) (q1 q2 : Qp) (k1 k2 : WalFresh) :
    ⊢ Perennial.EtcdGrove.Robust.walFresh (GF := GF) γ q1 k1 -∗ Perennial.EtcdGrove.Robust.walFresh γ q2 k2 -∗
      ⌜k1 = k2⌝ := by
  iintro H1 H2
  unfold Perennial.EtcdGrove.Robust.walFresh
  icases dghostVar_agree γ _ _ _ _ $$ H1 H2 with %h
  ipureintro; exact WalPhase.fresh.inj h

/-- (hKBnone (C′)) **The member invariant's tie is timeless** at timeless KB sides (the marks are ghost one-shots). -/
theorem phaseTie_compX_timeless (Cm : MemberCl) (id : w64) (dc : DataN) (g : DataG) (γrl : GName) (C : CoupleCtx)
    (KBn KBs : IProp GF) [Timeless KBn] [Timeless KBs] (γnm γhw : GName) (s : Bool) (k : WalFresh) (b : DbFresh) :
    Timeless (phaseTie (compX (GF := GF) Cm id dc g γrl) C KBn KBs γnm γhw s k b) := by
  cases k <;> simp only [phaseTie, compX] <;> infer_instance

/-- **`wal.Discard`'s payload update after the removal** ((A)/(B)/(C), the borrowed form, mask-parametric): at no backend
and nothing pending (the removal's post, `dataFirstLife_close`), the member's fact, the store, `notCrashed` and code's
half of the data state (borrowed from `S.Fx` and given back) move the WAL store's payload from a blank WAL back to `.none`:
the store's lifecycle half and the member's from `unsaved md` to `.none` (`walFresh_update`), the member's arm at the
data rep's stage, which is `absent` (`dataBody_absent`), where `phaseOk .none .absent` holds. The generation's marks
(`walUnbornG`, `compPendK`'s halves) do not move (`.none` and `.unsaved` are both not pending). Only the timeless parts
of the member invariant's content are taken out of their later (no credit). -/
theorem dataDiscardUpd (X : WalAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt γnm γhw γds : GName) (d : DataAbs) (E : CoPset) (hmE : ↑memberN ⊆ E) (hdE : ↑dataN ⊆ E)
    (hmd : ↑memberN ## (↑dataN : CoPset)) (hdb : d.db = none) (hp : d.pend = none) (md : WalMeta) :
    memberInvX X cl dc g γnm γhw γds ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ isDataStore dc cl g γt -∗
      ghostVar g.γa (1 : Qp).half d -∗ X (.made md [] 0) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γa (1 : Qp).half d ∗ X .none := by
  unfold memberInvX memberInvR compX
  dsimp only
  iintro ⟨%Cm, %id, %γwf, %γt', %γrl, %KBs, %hKB, %hX, #Hmi⟩ Hnc #Hds Hγ HX
  obtain ⟨hKBt, hKBr, -⟩ := hKB
  haveI := hKBt
  haveI := cl.hKNt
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
      icases Hm with (⟨%k', %b, %s, Hwm, Hdm, Hrest⟩ | ⟨%md2, Hs, -⟩ | ⟨Hcr, -⟩)
      · imod Hwm
        imod Hdm
        icases dataBody_absent_keep dc cl g d ph b hdb hp $$ [Hb Hdm] with ⟨⟨Hb, Hdm⟩, %hab⟩
        · isplitl [Hb]
          · iexact Hb
          · iexact Hdm
        subst hab
        -- (hKBnone (C′)) the tie at the unsaved WAL gives the witness back: as it is, or re-armed from the shot side
        -- and the owner side the store keeps at no backend (`dataBody_absent_own`, the reset premise)
        icases walFresh_agreeK γwf _ _ _ _ $$ Hwf Hwm with %hkk
        subst hkk
        icases Hrest with ⟨Hph, Hrs, Hti, Hpc0, Hu⟩
        have ht := phaseTie_compX_timeless Cm id dc g γrl cl.C cl.KBnone KBs γnm γhw s (.unsaved md) .absent
        simp only [compX] at ht
        haveI := ht
        imod Hti
        isimp only [phaseTie] at Hti
        ihave HKn : iprop(|==> (dataBodyAt dc cl g d ph ∗ cl.KBnone)) $$ [Hb Hti]
        · icases Hti with (⟨-, -, HKs⟩ | ⟨-, HKs⟩ | ⟨-, HKn⟩)
          · iapply dataBody_absent_own dc cl g d ph cl.KBnone hdb hp
            iframe Hb
            iintro Ho
            iapply hKBr
            iframe Ho HKs
          · iapply dataBody_absent_own dc cl g d ph cl.KBnone hdb hp
            iframe Hb
            iintro Ho
            iapply hKBr
            iframe Ho HKs
          · imodintro
            iframe Hb HKn
        imod HKn with ⟨Hb, HKn⟩
        imod Perennial.EtcdGrove.Robust.walFresh_update γwf _ _ .none $$ [Hwf Hwm] with ⟨Hwf, Hwm⟩
        · isplitl [Hwf]
          · iexact Hwf
          · iexact Hwm
        imod Hcm $$ [Hwm Hdm Hrs Hu HKn] with -
        · inext
          ileft
          iexists WalFresh.none, DbFresh.absent, s
          isplitl [Hwm]
          · iexact Hwm
          isplitl [Hdm]
          · iexact Hdm
          isplitr [Hrs Hu HKn]
          · ipureintro; simp [phaseOk]
          isplitl [Hrs]
          · iexact Hrs
          isplitl [HKn]
          · simp only [phaseTie]; iexact HKn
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
        · iapply compUnbornK_notPend _ (.unsaved md) WalFresh.none (by intro _ h; cases h) $$ Hun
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
theorem dataDiscardUpd_disc (X : WalAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt γnm γhw γds : GName) (d : DataAbs) (hmE : ↑memberN ⊆ WalFs.walAuMask \ ↑walStoreN)
    (hdE : ↑dataN ⊆ WalFs.walAuMask \ ↑walStoreN)
    (hmd : ↑memberN ## (↑dataN : CoPset)) (hdb : d.db = none) (hp : d.pend = none) (md : WalMeta) :
    memberInvX X cl dc g γnm γhw γds ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ isDataStore dc cl g γt -∗
      ghostVar g.γa (1 : Qp).half d -∗ X (.made md [] 0) ={WalFs.walAuMask \ ↑walStoreN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γa (1 : Qp).half d ∗ X .none :=
  dataDiscardUpd X dc cl g γt γnm γhw γds d _ hmE hdE hmd hdb hp md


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
theorem dataDiscardUpd_disc' (X : WalAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt γnm γhw γds : GName) (d : DataAbs) (hdb : d.db = none) (hp : d.pend = none) (md : WalMeta) :
    memberInvX X cl dc g γnm γhw γds ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ isDataStore dc cl g γt -∗
      ghostVar g.γa (1 : Qp).half d -∗ X (.made md [] 0) ={WalFs.walAuMask \ ↑walStoreN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γa (1 : Qp).half d ∗ X .none :=
  dataDiscardUpd X dc cl g γt γnm γhw γds d _ memberN_sub_disc dataN_sub_disc memberN_disj_dataN hdb hp md

/-- **`dataDiscardUpdF.law`** (MR10's text) for any data side whose `Pm` is `memberInvX` and whose `Fx` is `btfFx R`. -/
theorem dataDiscardUpdF_holds (S : BtFData GF) (R : DataN → DataAbs → IProp GF)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = btfFx R dc cl g γt d) :
    dataDiscardUpdF.law S := by
  intro cfg X dc cl g γt γnm γhw γds d _ hdb
  simp only [hPm, hFx, btfDiscUpd]
  unfold btfFx dataCodeFo
  iintro #Hm %md Hnc ⟨#Hds, ⟨Hγ, Hrest⟩, %hpd, HR, Hpin⟩ HX
  imod dataDiscardUpd_disc' X dc cl g γt γnm γhw γds d hdb hpd.1 md $$ Hm Hnc Hds Hγ HX with ⟨Hnc, Hγ, HX⟩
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
    isplitl [HR]
    · iexact HR
    · iexact Hpin
  · iexact HX

/-- (W1 rev., H7-d11 2026-12-09) **The removal's unlink, the abstract ghost step** (in `removeBackendDurably`'s AU at
the unlink, independent of the file-level claim): the data store's `.first` body at rest with a backend `D` moves to
the window state `{d with db := none, pend := some D}` (a crash may still find the file), its lifecycle tie and payload
kept at `d` (`dataFirstLife_lend`), with the half of the generation's not-written mark the WAL store lends at its
not-pending phase `k` (`compPendK_lend`: the body's window token goes to the store). The file rows (`dataDirs`,
`dataDbFirst`) are untouched here: the unlink's outcome on them is the claim-dependent step. -/
theorem dataFirst_unlinkAbs (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (D : backend.Data)
    (k : WalFresh) (xr : Fs.Ino × DirCl × DataSub × backend.Data) (hdb : d.db = some D) (hp : d.pend = none)
    (hnp : ∀ md, k ≠ .pending md) :
    dataBodyAt c cl g d .first ∗ ghostVar g.γdr (1 : Qp).half xr ∗ compPendK g.γpn g.γwt k ⊢
      dataBodyAt c cl g { d with db := none, pend := some D } .first ∗ ghostVar g.γdr (1 : Qp).half xr ∗
        compPendK g.γpn g.γwt k := by
  have hd : ({ { d with db := none, pend := some D } with db := some D, pend := none } : DataAbs) = d := by
    cases d; simp_all
  simp only [dataBodyAt]
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, Hl, ⟨%x, Hx, %hx⟩, Hdirs, Hdbf, Hsn, Hdb⟩ | HL), Hr, Hk⟩
  rotate_left
  · iexfalso; iapply dataFirstLeft_rowC c cl g d xr
    isplitl [HL]; · iexact HL
    iexact Hr
  iframe Hr
  obtain ⟨hft, hgone, hmk⟩ := htie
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
    · ileft
      iexists blank, jd, cd, ms, n, Dd, b, w
      isplitr
      · ipureintro
        exact ⟨.inr ⟨rfl, by rw [hDd]⟩, fun _ _ _ => .inl rfl, hmk⟩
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
      · iexact Hsn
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
  icases Hl with (⟨%hf, -, -⟩ | ⟨%D', %hw', HKL, Hh⟩)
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
    isplitl [Ht HKL]
    · iunfold dataFirstLife
      ileft
      isplitr
      · ipureintro; exact ⟨hw'.1, rfl⟩
      isplitr [Ht]
      · iapply dataKBLeftU_out cl g (.inr (by simp [hw'.1])) $$ HKL
      · iexact Ht
    isplitl [Hf1]
    · iexact Hf1
    isplitl [Hf2]
    · iexact Hf2
    · iexact Hk


/-! ### `removeBackendDurably`'s unlink on the fresh data store (H7-data2, 2026-12-09; `dataRemoveF.law`'s step 1)

The removal's claim on `member/snap/db` at `.only [db]` (route (A)'s claim; the main tree's `rmOutH` is at `.except []`,
`SrvKeepDbOff.lean`), the body's half of it lent to the unlink (`dataFirst_rmLend`), and the `osAUnc` itself
(`dataRmAU`), the data store and the WAL store opened inside it. -/

section rmClaim
open Fs

/-- The row's claim on `js` after the unlink's outcome `o` (`rmFileOutN`'s `claimOut` at `.only [db]`). -/
def rmOutHo (js i : Ino) (hs : NamesH) : Option (Nat × Nat) → NamesH
  | none => hs
  | some (x, s) => hs.log x (rmFileEnt js go!"db" i s) (restrictN (.only [go!"db"]) (GMap.delete go!"db" hs.cur))

theorem rmOutHo_valAfter (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) (K : Nat → Prop) (b : GoString) :
    (rmOutHo js i hs o).valAfter js K b = hs.valAfter js K b ∨
      (b = go!"db" ∧ (rmOutHo js i hs o).valAfter js K b = none) := by
  rcases o with _ | ⟨x, s⟩
  · left; rfl
  simp only [rmOutHo]
  by_cases hw : (rmFileEnt js go!"db" i s).op.Writes js b
  · have hb : b = go!"db" := by
      rcases hw with hw | ⟨j0, b0, hw⟩
      · simp [rmFileEnt, MetaOp.slots] at hw; exact hw
      · simp [rmFileEnt] at hw
    subst hb
    by_cases hK : K x
    · right; refine ⟨rfl, ?_⟩
      rw [NamesH.valAfter_log_last' _ _ _ _ _ _ _ hK hw, restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
      exact GMap.lookup_delete_eq _ _
    · left; exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hK h.1)
  · left; exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hw h.2)

theorem rmOutHo_ents (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) :
    ∀ xe ∈ hs.ents, xe ∈ (rmOutHo js i hs o).ents := by
  intro xe hxe
  rcases o with _ | ⟨x, s⟩
  · exact hxe
  · simp [rmOutHo, NamesH.log, hxe]

theorem rmOutHo_ents_new (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) :
    ∀ xe ∈ (rmOutHo js i hs o).ents, xe ∈ hs.ents ∨ xe.2.1.op = .remove js go!"db" (.file i) := by
  intro xe hxe
  rcases o with _ | ⟨x, s⟩
  · exact .inl hxe
  simp only [rmOutHo, NamesH.log, List.mem_append, List.mem_singleton] at hxe
  rcases hxe with hxe | rfl
  · exact .inl hxe
  · exact .inr rfl

theorem dbDurOk_rmOutO (js i : Ino) (hs : NamesH) (n : Nat) (o : Option (Nat × Nat))
    (hok : dbDurOk js hs n) : dbDurOk js (rmOutHo js i hs o) n := by
  right
  intro xe hxe _ hn
  rcases rmOutHo_ents_new js i hs o xe hxe with hold | hop
  · rcases hok with hb | hu
    · exact absurd (hb xe hold ‹_›) (by omega)
    · exact hu xe hold ‹_› hn
  · exact ⟨i, hop⟩

theorem dbTie_rmOutO (js i : Ino) (hs : NamesH) (n : Nat) (o : Option (Nat × Nat)) (st : CState)
    (ht : dbTie js hs n st) : dbTie js (rmOutHo js i hs o) n st := by
  intro K hK i' hv
  have hK' : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y :=
    fun y e E hm hy => hK y e E (rmOutHo_ents js i hs o _ hm) hy
  rcases rmOutHo_valAfter js i hs o K go!"db" with he | ⟨-, he⟩
  · rw [he] at hv; exact ht K hK' i' hv
  · rw [he] at hv; cases hv

/-- ((b′), d26b 2026-12-11) **The unlink keeps the made directories' durability** (`dataMkDur`): only `db` moves, in
`member/snap`, which `dataMkDur` does not read. -/
theorem dataMkDur_rmOut (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js i : Ino) (hs : NamesH)
    (n : Nat) (o : Option (Nat × Nat))
    (hH : dataMkDur jd cd (some (jm, cm, some (js, hs))) n) :
    dataMkDur jd cd (some (jm, cm, some (js, rmOutHo js i hs o))) n := by
  intro K hK jm' cm' js' hs' hms
  have hK' : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hm hy
    simp only [dataHs, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · rw [hc] at hm
      exact hK (rmOutHo js i hs o) (by simp [dataHs]) y e E (rmOutHo_ents js i hs o _ hm) hy
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl, -⟩ := hms
  exact hH K hK' jm cm js hs rfl

/-- **The unlink keeps route (A)'s shape** (`dataLeftHA`): `db` moves, to nothing, which `dataLeftPA` admits. -/
theorem dataLeftHA_rmOut (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js i : Ino) (hs : NamesH)
    (n : Nat) (blank : Bool) (o : Option (Nat × Nat))
    (hH : dataLeftHA jd cd (some (jm, cm, some (js, hs))) n blank) :
    dataLeftHA jd cd (some (jm, cm, some (js, rmOutHo js i hs o))) n blank := by
  intro K hK
  have hK' : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hm hy
    simp only [dataHs, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · rw [hc] at hm
      exact hK (rmOutHo js i hs o) (by simp [dataHs]) y e E (rmOutHo_ents js i hs o _ hm) hy
  obtain ⟨h1, h2, h3⟩ := hH K hK'
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm', cm', ss, hms, hjm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl⟩ := hms
  refine .inr ⟨jm, cm, _, rfl, hjm, h4, h5, ?_⟩
  rcases h6 with h6 | ⟨js', hs', hss, hjs, h9⟩
  · exact .inl h6
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  refine .inr ⟨js, _, rfl, hjs, ?_⟩
  rcases rmOutHo_valAfter js i hs o K go!"db" with he | ⟨-, he⟩
  · rw [he]; exact h9
  · exact .inl he

/-- The unlink's claim at `.only [db]`, as `rmOutHo` names it. -/
theorem rmFileOutN_claimO [go.BasicIntoValInj] (js i : Ino) (hs : NamesH) (dq : DFrac) (o : Option (Nat × Nat)) :
    rmFileOutN (GF := GF) js (.only [go!"db"]) go!"db" i hs dq o ⊢
      osNames js (.only [go!"db"]) dq (rmOutHo js i hs o) := by
  unfold rmFileOutN
  rcases o with _ | ⟨x, s⟩
  · iintro ⟨-, H⟩; simp only [claimOut, rmOutHo]; iexact H
  · iintro ⟨-, H⟩; simp only [claimOut, rmOutHo]; iexact H

/-- The unlink moves the `db` row's claim (`.only [db]`). -/
theorem dbKeepF_rmOutO (js i : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data)
    (o : Option (Nat × Nat)) :
    dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank D ⊢
      dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js (rmOutHo js i hs o) n blank D := by
  unfold dbKeepF
  iintro ⟨%γk, %st, Hv, Hi, Hok, %ht, Hth⟩
  iexists γk, st
  iframe Hv Hi Hok Hth
  ipureintro; exact dbTie_rmOutO js i hs n o st ht

end rmClaim

/-- **The abstract state after the removal's unlink**: with a backend `D`, the window (`db` gone, `D` pending); with
none, unchanged. -/
def rmWin (d : DataAbs) : DataAbs :=
  match d.db with
  | some D => { d with db := none, pend := some D }
  | none => d

theorem rmWin_none {d : DataAbs} (hd : d.db = none) : rmWin d = d := by
  unfold rmWin; rw [hd]

theorem rmWin_some {d : DataAbs} {D : backend.Data} (hd : d.db = some D) :
    rmWin d = { d with db := none, pend := some D } := by
  unfold rmWin; rw [hd]

theorem rmWin_db (d : DataAbs) : (rmWin d).db = none := by
  rcases hd : d.db with _ | D
  · rw [rmWin_none hd]; exact hd
  · rw [rmWin_some hd]

theorem rmWin_back {d : DataAbs} {D : backend.Data} (hd : d.db = some D) (hp : d.pend = none) :
    ({ { d with db := none, pend := some D } with db := some D, pend := none } : DataAbs) = d := by
  rcases d with ⟨db, pd⟩
  simp only at hd hp
  subst hd hp
  rfl

/-- A phase the store's fresh state names is not born. -/
theorem walAbs_fresh_not_born {w : WalAbs} {k : WalFresh} (hk : w.fresh? = some k) : ¬ w.born := by
  intro hb
  obtain ⟨md, c, H, m, rfl⟩ := WalAbs.born_made hb
  simp [WalAbs.fresh?] at hk

open Fs in
/-- (H7-data2 2026-12-09; `dataRemoveF.law`'s step 1, the claim split (a)'s body half) **The body's half of the `db`
claim, lent for the unlink**: the `.first` body at `d` (nothing pending) and code's half of `γdr` at the row state `x`
(naming `member/snap` at `J` with history `h`) agree, so the body's half of `(J, .only [db])` is at `h`; it is given out,
with the abort (the claim back, the body unchanged) and the commit: the unlink's outcome `o` back in the rows
(`rmOutHo`), both halves of `γdr` at it, and the abstract state at `rmWin d` (with a backend `D`, the window
`dataFirst_unlinkAbs` opens, lending the WAL store's second pending half at its not-pending phase `k`). -/
theorem dataFirst_rmLend (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs)
    (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH) (i : Ino) (k : WalFresh)
    (γk : GName) (hx : x.2.2.1 = some (jm, cm, some (J, h))) (hp : d.pend = none) (hnp : ∀ md, k ≠ .pending md) :
    dataPin g.γps γk ∗ dataBodyAt c cl g d .first ∗ ghostVar g.γdr (1 : Qp).half x ⊢
      osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ ghostVar g.γdr (1 : Qp).half x ∗
      ((osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h -∗ dataBodyAt c cl g d .first) ∧
       (∀ o : Option (Nat × Nat), osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) (rmOutHo J i h o) -∗
          ghostVar g.γdr (1 : Qp).half x -∗ compPendK g.γpn g.γwt k ==∗
          dataBodyAt c cl g (rmWin d) .first ∗ compPendK g.γpn g.γwt k ∗
          ghostVar g.γdr (1 : Qp).half (x.1, x.2.1, (some (jm, cm, some (J, rmOutHo J i h o)) : DataSub), x.2.2.2))) := by
  simp only [dataBodyAt]
  iintro ⟨#Hpin, (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, Hl, Hfl, Hdirs, Hdbf, Hsn, Hdb⟩ | HL), Hx⟩
  rotate_left
  · iexfalso; iapply dataFirstLeft_rowC c cl g d x
    isplitl [HL]; · iexact HL
    iexact Hx
  -- code's pin: past the window (`w = false`)
  icases dataSnapsW_pinned c g γk _ _ $$ [Hpin Hsn] with ⟨%hwm, Hsn⟩
  · iframe Hpin Hsn
  obtain rfl := dataWin_false hwm
  ihave Hdirs := (dataDirsF_false c g blank jd cd ms n Dd).1 $$ Hdirs
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hn, Hdr, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  subst x
  simp only at hx
  subst ms
  isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte] at Hsr
  icases Hsr with ⟨Hcm, Hsr⟩
  isplitl [Hsr]
  · iexact Hsr
  isplitl [Hx]
  · iexact Hx
  isplit
  · -- abort: the claim back, the body unchanged
    iintro Hsr
    ileft
    iexists blank, jd, cd, (some (jm, cm, some (J, h)) : DataSub), n, Dd, b, false
    isplitr
    · ipureintro; exact htie
    isplitl [Hfr]
    · iexact Hfr
    isplitl [Hl]
    · iexact Hl
    isplitl [Hfl]
    · iexact Hfl
    isplitl [Hcd Hcm Hsr Hn Hdr]
    · iapply (dataDirsF_false c g blank jd cd _ _ _).2
      iunfold dataDirs
      isplitr
      · ipureintro; exact hdirs
      isplitl [Hcd]
      · iexact Hcd
      isplitl [Hcm Hsr]
      · simp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
        isplitl [Hcm]
        · iexact Hcm
        · iexact Hsr
      isplitl [Hn]
      · iexact Hn
      isplitl [Hdr]
      · iexact Hdr
      · ipureintro; exact hmt
    isplitl [Hdbf]
    · iexact Hdbf
    isplitl [Hsn]
    · iapply dataSnapsW_of_B; iexact Hsn
    · iexact Hdb
  · -- commit: the outcome in the rows, the abstract state at `rmWin d`
    iintro %o Hsr Hx Hk
    isimp only [dataDbFirstF, dataDbFirst] at Hdbf
    icases Hdbf with ⟨%hok, Hkf, Hγk, Hv⟩
    imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (J, rmOutHo J i h o)) : DataSub), Dd)) g.γdr _ _
      $$ Hx Hdr with ⟨Hx, Hdr⟩
    obtain ⟨hft, hgone, hmk⟩ := htie
    -- the abstract step: at a backend `D`, the window (the lifecycle's token for the store's lent half)
    ihave Hlk : iprop(dataFirstLife cl g (rmWin d) b ∗ compPendK g.γpn g.γwt k) $$ [Hl Hk]
    · rcases hd : d.db with _ | D
      · rw [rmWin_none hd]
        isplitl [Hl]
        · iexact Hl
        · iexact Hk
      · rw [rmWin_some hd]
        iunfold dataFirstLife at Hl
        icases Hl with (⟨%hf, HKL, Ht⟩ | ⟨%D', %hw, -, -⟩)
        · ihave ⟨Hk, Hh⟩ := compPendK_lend g.γpn g.γwt k hnp $$ [Hk Ht]
          · isplitl [Hk]
            · iexact Hk
            · iexact Ht
          isplitr [Hk]
          · iunfold dataFirstLife
            iright
            iexists D
            isplitr
            · ipureintro; exact ⟨rfl, rfl, by rw [rmWin_back hd hp]; exact hf⟩
            rw [rmWin_back hd hp]
            isplitl [HKL]
            · iexact HKL
            · iexact Hh
          · iexact Hk
        · iexfalso; ipureintro; rw [hw.2.1] at hp; cases hp
    icases Hlk with ⟨Hl, Hk⟩
    have hft' : dataFirstTie (rmWin d) Dd := by
      rcases hd : d.db with _ | D
      · rw [rmWin_none hd]; exact hft
      · rw [rmWin_some hd]
        unfold dataFirstTie at hft ⊢
        rcases hft with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [hd] at h1; simp only [Option.getD_some] at h1; subst h1; exact Or.inr ⟨rfl, rfl⟩
        · rw [hd] at h1; cases h1
    imodintro
    isplitl [Hfr Hl Hfl Hcd Hcm Hsr Hn Hdr Hkf Hγk Hv Hsn Hdb]
    · ileft
      iexists blank, jd, cd, (some (jm, cm, some (J, rmOutHo J i h o)) : DataSub), n, Dd, b, false
      isplitr
      · ipureintro
        exact ⟨hft', fun _ _ _ => .inl (by simp only [rmWin_db, Option.getD_none]),
          fun _ _ => dataMkDur_rmOut jd cd jm cm J i h n o (hmk rfl rfl)⟩
      isplitl [Hfr]
      · iexact Hfr
      isplitl [Hl]
      · iexact Hl
      isplitl [Hfl]
      · icases Hfl with ⟨%y, Hy, %hy⟩
        iexists y
        isplitl [Hy]
        · iexact Hy
        · ipureintro; exact ⟨hy.1, fun _ _ => by rw [hy.1]; exact Nat.zero_le _⟩
      isplitl [Hcd Hcm Hsr Hn Hdr]
      · iapply (dataDirsF_false c g blank jd cd _ _ _).2
        iunfold dataDirs
        isplitr
        · ipureintro
          exact ⟨hdirs.1, hdirs.2.1, hdirs.2.2.1, hdirs.2.2.2.1,
            dataLeftHA_rmOut jd cd jm cm J i h n blank o hdirs.2.2.2.2⟩
        isplitl [Hcd]
        · iexact Hcd
        isplitl [Hcm Hsr]
        · simp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
          isplitl [Hcm]
          · iexact Hcm
          · iexact Hsr
        isplitl [Hn]
        · iexact Hn
        isplitl [Hdr]
        · iexact Hdr
        · ipureintro; exact dataMsTie_hs hmt
      isplitl [Hkf Hγk Hv]
      · simp only [dataDbFirstF, dataDbFirst]
        isplitr
        · ipureintro; exact dbDurOk_rmOutO J i h n o hok
        isplitl [Hkf]
        · iapply dbKeepFS_retie (G := hG.goose_globalGS) (L := hG.goose_localGS) J h (rmOutHo J i h o) n blank Dd
            (fun st ht => dbTie_rmOutO J i h n o st ht) $$ Hkf
        isplitl [Hγk]
        · iexact Hγk
        · iexact Hv
      isplitl [Hsn]
      · simp only [dataSnapsW, DataSub.snapMade, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        iexact Hsn
      · iexact Hdb
    isplitl [Hk]
    · iexact Hk
    · iexact Hx

open Iris.Std Fs in
theorem rmDataN_sub : (↑dataN : CoPset) ⊆ osAuMask := by
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

open Iris.Std Fs in
theorem rmWalStoreN_sub : (↑walStoreN : CoPset) ⊆ osAuMask \ ↑dataN := by
  have e1 : (↑walStoreN : CoPset) ## ↑osN := ndot_ne_disjoint nroot (by decide)
  have e2 : (↑walStoreN : CoPset) ## ↑osShN := ndot_ne_disjoint nroot (by decide)
  have e3 : (↑walStoreN : CoPset) ## ↑dataN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
    fun hn => e1 q ⟨hq, hn⟩⟩, fun hn => e2 q ⟨hq, hn⟩⟩, fun hn => e3 q ⟨hq, hn⟩⟩

open Fs in
/-- (H7-data2 2026-12-09; `dataRemoveF.law`'s step 1) **The unlink's `osAUnc`** (`removeBackendDurably.spec`'s, at
`r := ½` of `(J, .only [db])` at `h`): code's halves of the data state `d` (nothing pending), of the view at `first`,
of `γdr` at `x` (naming `member/snap` at `J` with `h`) and of the WAL store's state `w` (at a phase `k` not pending,
`Wu`'s lens), with the data store and the WAL store (its payload the member's `compWalLife`), give the `osAUnc`: both
stores opened inside (`osAuMask`), the body's half lent (`dataFirst_rmLend`); at the commit `Q o` is code's halves with
the state at `rmWin d` and `γdr` at the outcome. -/
theorem dataRmAU [go.BasicIntoValInj] (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs)
    (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (J J0 i0 : Ino) (h : NamesH) (i : Ino)
    (a : WalA GF) (γwf γw γk γhw γhw2 γnm γds γtw : GName) (w : WalAbs) (k : WalFresh) (γp : GName)
    (hx : x.2.2.1 = some (jm, cm, some (J, h))) (hp : d.pend = none)
    (hk : w.fresh? = some k) (hnp : ∀ md, k ≠ .pending md) :
    ⊢ dataPin g.γps γp -∗ isDataStore c cl g γt -∗
      walStore (L := hG.goose_localGS) walStoreN γw
        (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ compWalLife γwf g.γbn g.γpn g.γwt w)) (token γtw) -∗
      ghostVar g.γa (1 : Qp).half d -∗ dataView g (.first, J0, i0) -∗ ghostVar g.γdr (1 : Qp).half x -∗
      ghostVar γw (1 : Qp).half w -∗
      osAUnc (L := hG.goose_localGS) (osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h)
        (rmFileOutN J (.only [go!"db"]) go!"db" i h (DFrac.own (1 : Qp).half))
        (fun o => iprop(ghostVar g.γa (1 : Qp).half (rmWin d) ∗ dataView g (.first, J0, i0) ∗
          ghostVar g.γdr (1 : Qp).half (x.1, x.2.1, (some (jm, cm, some (J, rmOutHo J i h o)) : DataSub), x.2.2.2) ∗
          ghostVar γw (1 : Qp).half w)) := by
  iintro #Hpin #Hds #Hws Ha Hv Hx Hw
  iapply osAUnc_coiter _ _ _
    (iprop(ghostVar g.γa (1 : Qp).half d ∗ dataView g (.first, J0, i0) ∗ ghostVar g.γdr (1 : Qp).half x ∗
      ghostVar γw (1 : Qp).half w)) osAuMask $$ [] [Ha Hv Hx Hw]
  rotate_left
  · isplitl [Ha]
    · iexact Ha
    isplitl [Hv]
    · iexact Hv
    isplitl [Hx]
    · iexact Hx
    · iexact Hw
  iintro !> ⟨Ha, Hv, Hx, Hw⟩
  unfold osAUncPre
  iintro Hnc
  iunfold isDataStore at Hds
  icases Hds with ⟨#Hinv, -⟩
  imod inv_acc rmDataN_sub $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d0, Ha0, %ph, Hb⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Ha0 with %hd
  subst d0
  icases dataBody_view c cl g d ph $$ Hb with ⟨%v, %hv, Hv0, Hvb⟩
  icases dataView_agree g _ _ $$ Hv Hv0 with %hvv
  ihave Hb := Hvb $$ Hv0
  subst v
  simp only at hv
  subst ph
  unfold walStore
  imod inv_acc rmWalStoreN_sub $$ Hws with ⟨Hwi, Hwcl⟩
  imod Hwi with (⟨%w0, Hw0, Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hw0 with %hw0
  subst w0
  iunfold compWalLife at HX
  icases HX with (HX | ⟨%md, %hb, -, -⟩)
  rotate_left
  · iexfalso; ipureintro; exact walAbs_fresh_not_born hk hb
  iunfold compWalLifeU at HX
  icases HX with ⟨%k', %hk', Hwf, Hun, Hpk⟩
  have hkk : k' = k := by rw [hk] at hk'; exact (Option.some.inj hk').symm
  subst k'
  icases dataFirst_rmLend c cl g d x jm cm J h i k γp hx hp hnp $$ [Hb Hx] with ⟨Hsr, Hx, Hback⟩
  · isplitr
    · iexact Hpin
    isplitl [Hb]
    · iexact Hb
    · iexact Hx
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplitl [Hsr]
  · iexact Hsr
  isplitl [Hnc]
  · iexact Hnc
  isplit
  · iintro Hsr
    icases Hback with ⟨Hab, -⟩
    imod Hclose with -
    ihave Hb := Hab $$ Hsr
    imod Hwcl $$ [Hw0 Hrep Hwf Hun Hpk] with -
    · inext
      ileft
      iexists w
      try dsimp only
      isplitl [Hw0]
      · iexact Hw0
      isplitl [Hrep]
      · iexact Hrep
      iunfold compWalLife
      ileft
      iunfold compWalLifeU
      iexists k
      isplitr
      · ipureintro; exact hk'
      isplitl [Hwf]
      · iexact Hwf
      isplitl [Hun]
      · iexact Hun
      · iexact Hpk
    imod Hcl $$ [Ha0 Hb] with -
    · inext
      ileft
      iunfold dataRep
      iexists d
      isplitl [Ha0]
      · iexact Ha0
      iexists DataPh.first
      iexact Hb
    imodintro
    try dsimp only
    isplitl [Ha]
    · iexact Ha
    isplitl [Hv]
    · iexact Hv
    isplitl [Hx]
    · iexact Hx
    · iexact Hw
  · iintro %o Ho
    icases Hback with ⟨-, Hco⟩
    imod Hclose with -
    ihave Hsr := rmFileOutN_claimO J i h (DFrac.own (1 : Qp).half) o $$ Ho
    imod Hco $$ %o Hsr Hx Hpk with ⟨Hb, Hpk, Hx⟩
    imod ghostVar_update_halves (rmWin d) g.γa _ _ $$ Ha Ha0 with ⟨Ha, Ha0⟩
    imod Hwcl $$ [Hw0 Hrep Hwf Hun Hpk] with -
    · inext
      ileft
      iexists w
      try dsimp only
      isplitl [Hw0]
      · iexact Hw0
      isplitl [Hrep]
      · iexact Hrep
      iunfold compWalLife
      ileft
      iunfold compWalLifeU
      iexists k
      isplitr
      · ipureintro; exact hk'
      isplitl [Hwf]
      · iexact Hwf
      isplitl [Hun]
      · iexact Hun
      · iexact Hpk
    imod Hcl $$ [Ha0 Hb] with -
    · inext
      ileft
      iunfold dataRep
      iexists (rmWin d)
      isplitl [Ha0]
      · iexact Ha0
      iexists DataPh.first
      iexact Hb
    imodintro
    dsimp only
    isplitl [Ha]
    · iexact Ha
    isplitl [Hv]
    · iexact Hv
    isplitl [Hx]
    · iexact Hx
    · iexact Hw


/-! ### The removal's close, after the directory's sync (H7-data2, 2026-12-09; `dataRemoveF.law`'s step 2) -/

/-- (F3, route (A)) **`blank := false` and a larger bound keep route (A)'s shape** (`dataLeftH_blankOff` at
`dataLeftPA`). -/
theorem dataLeftHA_blankOff (jd : Fs.Ino) (cd : DirCl) (ms : DataSub) (n n' : Nat) (blank : Bool) (hn : n ≤ n')
    (hH : dataLeftHA jd cd ms n blank) : dataLeftHA jd cd ms n' false := by
  intro K hK
  obtain ⟨h1, h2, h3⟩ := hH K (fun c hc y e E hm hy => hK c hc y e E hm (by omega))
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨h3, -⟩ | ⟨jm, cm, ss, hms, hjm, h4, h5, h6⟩
  · exact .inl ⟨h3, rfl⟩
  refine .inr ⟨jm, cm, ss, hms, hjm, h4, h5, ?_⟩
  rcases h6 with ⟨h6, -⟩ | h6
  · exact .inl ⟨h6, rfl⟩
  · exact .inr h6

/-- `dbDurOk` at a larger bound. -/
theorem dbDurOk_mono {js : Fs.Ino} {hs : Fs.NamesH} {n n' : Nat} (hn : n ≤ n') (h : dbDurOk js hs n) :
    dbDurOk js hs n' := by
  rcases h with hb | hu
  · exact .inl fun xe hxe hw => Nat.lt_of_lt_of_le (hb xe hxe hw) hn
  · exact .inr fun xe hxe hw hle => hu xe hxe hw (Nat.le_trans hn hle)

open Fs in
/-- **A committed unlink leaves no `db`**: at a crash keeping the claim's entries below `N`, past the unlink's index
`x`, `db` names nothing. -/
theorem rmOutHo_gone (js i : Ino) (hs : NamesH) (x s N : Nat) (hx : x < N) (K : Nat → Prop)
    (hK : ∀ y e E, (y, e, E) ∈ (rmOutHo js i hs (some (x, s))).ents → y < N → K y) :
    (rmOutHo js i hs (some (x, s))).valAfter js K go!"db" = none := by
  have hKx : K x := hK x (rmFileEnt js go!"db" i s) (restrictN (.only [go!"db"]) (GMap.delete go!"db" hs.cur))
    (by simp [rmOutHo, NamesH.log]) hx
  have hw : (rmFileEnt js go!"db" i s).op.Writes js go!"db" := .inl (by simp [rmFileEnt, MetaOp.slots])
  simp only [rmOutHo]
  rw [NamesH.valAfter_log_last' _ _ _ _ _ _ _ hKx hw, restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
  exact GMap.lookup_delete_eq _ _

/-- (H7-data2 2026-12-09) **The removal's close, the lifecycle**: from the body's lifecycle at rest or in the window,
both halves (the body's at `b`, the member's at `bm`) to `absent` at no backend and nothing pending; the window's lent
half back to the WAL store (`compPendK_return`). -/
theorem dataFirstLife_closeAll (cl : DataCl GF) (g : DataG) (γf : GName) (d1 : DataAbs) (b bm : DbFresh)
    (k : WalFresh) (hnp : ∀ md, k ≠ .pending md) :
    dataFirstLife cl g d1 b ∗ compPendK g.γpn g.γwt k ∗ dataFresh γf (1 : Qp).half b ∗
        dataFresh γf (1 : Qp).half bm ==∗
      dataFirstLife cl g { d1 with db := none, pend := none } .absent ∗ compPendK g.γpn g.γwt k ∗
        dataFresh γf (1 : Qp).half .absent ∗ dataFresh γf (1 : Qp).half .absent := by
  iintro ⟨Hl, Hk, Hfr, Hm⟩
  ihave Hkt : iprop(compPendK g.γpn g.γwt k ∗ token g.γwt ∗
      dataKBLeftU cl g { d1 with db := none, pend := none }) $$ [Hl Hk]
  · iunfold dataFirstLife at Hl
    icases Hl with (⟨-, HKL, Ht⟩ | ⟨%D', -, HKL, Hh⟩)
    · iframe Hk Ht
      iapply dataKBLeftU_out cl g (.inr rfl) $$ HKL
    · ihave ⟨Hk, Ht⟩ := compPendK_return g.γpn g.γwt k hnp $$ [Hk Hh]
      · isplitl [Hk]
        · iexact Hk
        · iexact Hh
      iframe Hk Ht
      iapply dataKBLeftU_out cl g (.inr rfl) $$ HKL
  icases Hkt with ⟨Hk, Ht, Ho⟩
  unfold dataFresh
  imod dghostVar_update_halves (some DbFresh.absent : Option DbFresh) γf _ _ $$ Hfr Hm with ⟨Hfr, Hm⟩
  imodintro
  isplitl [Ht Ho]
  · iunfold dataFirstLife
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr [Ht]
    · iexact Ho
    · iexact Ht
  isplitl [Hk]
  · iexact Hk
  isplitl [Hfr]
  · iexact Hfr
  · iexact Hm

open Fs in
/-- (H7-data2 2026-12-09; `dataRemoveF.law`'s step 2) **The removal's close in the body**: the `.first` body at `d1`
and code's half of `γdr` at `x1` (naming `member/snap` at `J` with `h1`, where no crash keeping the entries below the
committed `N` finds `db`: `hnone`) move to no backend and nothing pending, `{d1 with db := none, pend := none}`: the
rows at `blank = false`, the bound `max n N`, a fresh `db` row at `∅` (`dbKeepF_blankOff`), both halves of `γdr` at
`∅`; the lifecycle (the body's half and the member's, `bm`) to `absent`, the window's lent half back to the WAL store
(`compPendK_return`) where the window is open. -/
theorem dataFirst_closeRm (c : DataN) (cl : DataCl GF) (g : DataG) (d1 : DataAbs)
    (x1 : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (J : Ino) (h1 : NamesH) (N : Nat)
    (k : WalFresh) (bm : DbFresh) (γk : GName)
    (hx : x1.2.2.1 = some (jm, cm, some (J, h1))) (hnp : ∀ md, k ≠ .pending md)
    (hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h1.ents → y < N → K y) → h1.valAfter J K go!"db" = none) :
    dataPin g.γps γk ∗ dataBodyAt c cl g d1 .first ∗ ghostVar g.γdr (1 : Qp).half x1 ∗ osCommitLb N ∗ dataFresh c.γf (1 : Qp).half bm ∗
        compPendK g.γpn g.γwt k ==∗
      dataBodyAt c cl g { d1 with db := none, pend := none } .first ∗
        ghostVar g.γdr (1 : Qp).half (x1.1, x1.2.1, x1.2.2.1, (∅ : backend.Data)) ∗ compPendK g.γpn g.γwt k ∗
        dataFresh c.γf (1 : Qp).half .absent := by
  simp only [dataBodyAt]
  iintro ⟨#Hpin, (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, Hl, Hfl, Hdirs, Hdbf, Hsn, Hdb⟩ | HL), Hx, #HN,
    Hm, Hk⟩
  rotate_left
  · iexfalso; iapply dataFirstLeft_rowC c cl g d1 x1
    isplitl [HL]; · iexact HL
    iexact Hx
  -- code's pin: past the window (`w = false`)
  icases dataSnapsW_pinned c g γk _ _ $$ [Hpin Hsn] with ⟨%hwm, Hsn⟩
  · iframe Hpin Hsn
  obtain rfl := dataWin_false hwm
  ihave Hdirs := (dataDirsF_false c g blank jd cd ms n Dd).1 $$ Hdirs
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, #Hn, Hdr, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  subst x1
  simp only at hx
  subst ms
  isimp only [dataDbFirstF, dataDbFirst] at Hdbf
  icases Hdbf with ⟨%hok, -, Hγk, Hv⟩
  imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (J, h1)) : DataSub), (∅ : backend.Data))) g.γdr _ _
    $$ Hx Hdr with ⟨Hx, Hdr⟩
  have hnone' : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h1.ents → y < max n N → K y) →
      h1.valAfter J K go!"db" = none :=
    fun K hK => hnone K (fun y e E hm hy => hK y e E hm (Nat.lt_of_lt_of_le hy (Nat.le_max_right n N)))
  imod dbKeepF_blankOff J h1 (max n N) hnone' with Hkf
  -- the lifecycle: both halves to `absent`; the window's lent half back
  imod dataFirstLife_closeAll cl g c.γf d1 b bm k hnp $$ [Hl Hk Hfr Hm] with ⟨Hl, Hk, Hfr, Hm⟩
  · isplitl [Hl]
    · iexact Hl
    isplitl [Hk]
    · iexact Hk
    isplitl [Hfr]
    · iexact Hfr
    · iexact Hm
  imodintro
  isplitl [Hfr Hl Hfl Hcd Hsr Hdr Hkf Hγk Hv Hsn Hdb]
  · ileft
    iexists false, jd, cd, (some (jm, cm, some (J, h1)) : DataSub), max n N, (∅ : backend.Data), DbFresh.absent, false
    isplitr
    · ipureintro
      exact ⟨.inl ⟨rfl, .inl rfl⟩, fun _ _ _ => .inl rfl, fun _ _ => dataMkDur_mono (Nat.le_max_left n N) (htie.2.2 rfl rfl)⟩
    isplitl [Hfr]
    · iexact Hfr
    isplitl [Hl]
    · iexact Hl
    isplitl [Hfl]
    · icases Hfl with ⟨%y, Hy, %hy⟩
      iexists y
      isplitl [Hy]
      · iexact Hy
      · ipureintro; exact ⟨hy.1, fun _ _ => by rw [hy.1]; exact Nat.zero_le _⟩
    isplitl [Hcd Hsr Hdr]
    · iapply (dataDirsF_false c g false jd cd _ _ _).2
      iunfold dataDirs
      isplitr
      · ipureintro
        exact ⟨hdirs.1, hdirs.2.1, hdirs.2.2.1, hdirs.2.2.2.1,
          dataLeftHA_blankOff jd cd _ n _ blank (Nat.le_max_left n N) hdirs.2.2.2.2⟩
      isplitl [Hcd]
      · iexact Hcd
      isplitl [Hsr]
      · iexact Hsr
      isplitr [Hdr]
      · rcases Nat.le_total n N with hle | hle
        · rw [Nat.max_eq_right hle]; iexact HN
        · rw [Nat.max_eq_left hle]; iexact Hn
      isplitl [Hdr]
      · iexact Hdr
      · ipureintro; exact hmt
    isplitl [Hkf Hγk Hv]
    · simp only [dataDbFirstF, dataDbFirst]
      isplitr
      · ipureintro; exact dbDurOk_mono (Nat.le_max_left n N) hok
      isplitl [Hkf]
      · iapply dbKeepFS_of_false (G := hG.goose_globalGS) (L := hG.goose_localGS) $$ Hkf
      isplitl [Hγk]
      · iexact Hγk
      · iexact Hv
    isplitl [Hsn]
    · simp only [dataSnapsW, DataSub.snapMade, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      iexact Hsn
    · iexact Hdb
  isplitl [Hx]
  · iexact Hx
  isplitl [Hk]
  · iexact Hk
  · iexact Hm

open Iris.Std in
theorem closeWalStoreN_sub : (↑walStoreN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN := by
  have e : (↑walStoreN : CoPset) ## ↑dataN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => e q ⟨hq, hn⟩⟩

open Iris.Std in
theorem closeMemberN_sub : (↑memberN : CoPset) ⊆ ((⊤ : CoPset) \ ↑dataN) \ ↑walStoreN := by
  have e1 : (↑memberN : CoPset) ## ↑dataN := ndot_ne_disjoint nroot (by decide)
  have e2 : (↑memberN : CoPset) ## ↑walStoreN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => e1 q ⟨hq, hn⟩⟩,
    fun hn => e2 q ⟨hq, hn⟩⟩

open Fs in
/-- (H7-data2 2026-12-09; `dataRemoveF.law`'s step 2) **The removal's close at the stores**: after the sync, code's
halves (the data state `d1`, the view at `first`, `γdr` at `x1` with `hnone` at the committed `N`, the WAL store's
state `w` at a phase `k` not pending) with the member's fact, the data store and the WAL store give, in one update at
`⊤`: the data state at `{d1 with db := none, pend := none}` (`dataFirst_closeRm`, both halves of the data state
updated), the member's lifecycle half at `absent` (`phaseOk` at the not-pending `k`, `phaseOk_absent_notPend`), the
WAL store's pending half back; code's `γdr` at `∅`. -/
theorem dataCloseRm (X : WalAbs → IProp GF) (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d1 : DataAbs)
    (x1 : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (J J0 i0 : Ino) (h1 : NamesH) (N : Nat)
    (a : WalA GF) (γw γk γhw γhw2 γnm γds γtw : GName) (w : WalAbs) (k : WalFresh) (γp : GName)
    (hx : x1.2.2.1 = some (jm, cm, some (J, h1))) (hk : w.fresh? = some k) (hnp : ∀ md, k ≠ .pending md)
    (hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h1.ents → y < N → K y) → h1.valAfter J K go!"db" = none) :
    memberInvX X cl c g γnm γhw γds ⊢ dataPin g.γps γp -∗ isDataStore c cl g γt -∗
      walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ ghostVar g.γa (1 : Qp).half d1 -∗
      dataView g (.first, J0, i0) -∗ ghostVar g.γdr (1 : Qp).half x1 -∗ osCommitLb N -∗
      ghostVar γw (1 : Qp).half w ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        ghostVar g.γa (1 : Qp).half { d1 with db := none, pend := none } ∗ dataView g (.first, J0, i0) ∗
        ghostVar g.γdr (1 : Qp).half (x1.1, x1.2.1, x1.2.2.1, (∅ : backend.Data)) ∗ ghostVar γw (1 : Qp).half w ∗
        walRmShot γds := by
  unfold memberInvX memberInvR compX
  dsimp only
  iintro ⟨%Cm, %id, %γwf, %γt', %γrl, %KBs, %hKB, %hX, #Hmi⟩ #Hpin #Hds #Hws Hnc Ha Hv Hx #HN Hw
  obtain ⟨hKBt, hKBr, -⟩ := hKB
  haveI := hKBt
  haveI := cl.hKNt
  subst hX
  iunfold isDataStore at Hds
  icases Hds with ⟨#Hinv, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d0, Ha0, %ph, Hb⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Ha0 with %hd
  subst d0
  icases dataBody_view c cl g d1 ph $$ Hb with ⟨%v, %hv, Hv0, Hvb⟩
  icases dataView_agree g _ _ $$ Hv Hv0 with %hvv
  ihave Hb := Hvb $$ Hv0
  subst v
  simp only at hv
  subst ph
  unfold walStore
  imod inv_acc closeWalStoreN_sub $$ Hws with ⟨Hwi, Hwcl⟩
  imod Hwi with (⟨%w0, Hw0, Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hw0 with %hw0
  subst w0
  iunfold compWalLife at HX
  icases HX with (HX | ⟨%md, %hb, -, -⟩)
  rotate_left
  · iexfalso; ipureintro; exact walAbs_fresh_not_born hk hb
  iunfold compWalLifeU at HX
  icases HX with ⟨%k', %hk', Hwf, Hun, Hpk⟩
  have hkk : k' = k := by rw [hk] at hk'; exact (Option.some.inj hk').symm
  subst k'
  imod inv_acc closeMemberN_sub $$ Hmi with ⟨Hm, Hmcl⟩
  icases Hm with (⟨%km, %bm, %s, Hwm, Hdm, Hrest⟩ | ⟨%md2, Hs, -⟩ | ⟨Hcr, -⟩)
  rotate_left
  · imod Hs
    iexfalso
    unfold Perennial.EtcdGrove.Robust.walFresh Perennial.EtcdGrove.Robust.walSaved
    icases dghostVar_agree γwf _ _ _ _ $$ Hwf Hs with %h
    cases h
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod Hwm
  imod Hdm
  icases walFresh_agreeK γwf _ _ _ _ $$ Hwm Hwf with %hkm
  subst km
  imod dataFirst_closeRm c cl g d1 x1 jm cm J h1 N k bm γp hx hnp hnone $$ [Hb Hx Hdm Hpk] with ⟨Hb, Hx, Hpk, Hdm⟩
  · isplitr
    · iexact Hpin
    isplitl [Hb]
    · iexact Hb
    isplitl [Hx]
    · iexact Hx
    isplitr
    · iexact HN
    isplitl [Hdm]
    · iexact Hdm
    · iexact Hpk
  imod ghostVar_update_halves { d1 with db := none, pend := none } g.γa _ _ $$ Ha Ha0 with ⟨Ha, Ha0⟩
  -- (F12 T6, F2) the backend removed: the generation's flag shot, the unsaved WAL's tie at `phaseOk .none .absent`
  icases Hrest with ⟨-, Hrs, Hti, Hpc, Hu⟩
  imod Hrs
  imod Perennial.EtcdGrove.Robust.walRmB_shoot γds s $$ Hrs with ⟨Hrs, #Hshot⟩
  -- (hKBnone (C′), E #84 7591413896) the tie at the removed backend: the `wal.Create` witness, as it was or re-armed
  -- from the shot side and the owner side the body now keeps at no backend (`dataBody_absent_own`, the reset premise)
  have ht := phaseTie_compX_timeless Cm id c g γrl cl.C cl.KBnone KBs γnm γhw s k bm
  simp only [compX] at ht
  haveI := ht
  imod Hti
  ihave HT : iprop(|==> (dataBodyAt c cl g { d1 with db := none, pend := none } .first ∗
      phaseTie (compX Cm id c g γrl) cl.C cl.KBnone KBs γnm γhw true k DbFresh.absent)) $$ [Hb Hti]
  · cases k with
    | none =>
      isimp only [phaseTie] at Hti
      imodintro
      iframe Hb
      simp only [phaseTie]; iexact Hti
    | pending md => exact absurd rfl (hnp md)
    | unsaved md =>
      isimp only [phaseTie] at Hti
      ihave HKn : iprop(|==> (dataBodyAt c cl g { d1 with db := none, pend := none } .first ∗ cl.KBnone)) $$ [Hb Hti]
      · icases Hti with (⟨-, -, HKs⟩ | ⟨-, HKs⟩ | ⟨-, HKn⟩)
        · iapply dataBody_absent_own c cl g _ .first cl.KBnone rfl rfl
          iframe Hb
          iintro Ho
          iapply hKBr
          iframe Ho HKs
        · iapply dataBody_absent_own c cl g _ .first cl.KBnone rfl rfl
          iframe Hb
          iintro Ho
          iapply hKBr
          iframe Ho HKs
        · imodintro
          iframe Hb HKn
      imod HKn with ⟨Hb, HKn⟩
      imodintro
      iframe Hb
      simp only [phaseTie]
      iright; iright
      iframe HKn
      ipureintro; simp [phaseOk]
  imod HT with ⟨Hb, Hti⟩
  imod Hmcl $$ [Hwm Hdm Hrs Hpc Hu Hti] with -
  · inext
    ileft
    iexists k, DbFresh.absent, true
    isplitl [Hwm]
    · iexact Hwm
    isplitl [Hdm]
    · iexact Hdm
    isplitr [Hrs Hpc Hu Hti]
    · ipureintro; exact phaseOk_absent_notPend cl.C k hnp
    isplitl [Hrs]
    · iexact Hrs
    isplitl [Hti]
    · isimp only [compX] at Hti; iexact Hti
    isplitl [Hpc]
    · iexact Hpc
    · iexact Hu
  imod Hwcl $$ [Hw0 Hrep Hwf Hun Hpk] with -
  · inext
    ileft
    iexists w
    try dsimp only
    isplitl [Hw0]
    · iexact Hw0
    isplitl [Hrep]
    · iexact Hrep
    iunfold compWalLife
    ileft
    iunfold compWalLifeU
    iexists k
    isplitr
    · ipureintro; exact hk'
    isplitl [Hwf]
    · iexact Hwf
    isplitl [Hun]
    · iexact Hun
    · iexact Hpk
  imod Hcl $$ [Ha0 Hb] with -
  · inext
    ileft
    iunfold dataRep
    iexists { d1 with db := none, pend := none }
    isplitl [Ha0]
    · iexact Ha0
    iexists DataPh.first
    iexact Hb
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  isplitl [Ha]
  · iexact Ha
  isplitl [Hv]
  · iexact Hv
  isplitl [Hx]
  · iexact Hx
  isplitl [Hw]
  · iexact Hw
  · iexact Hshot


/-! ### The assembly (H7-data2, 2026-12-09; `dataRemoveF.law`'s step 3) -/

open Fs in
/-- `valAfter` of a name depends on the kept set only at the entries writing it (`E/BootFirstKRm.lean`'s
`valAfter_congr_writes`, outside this file's cone). -/
theorem valAfter_congr_writesO (h : NamesH) (j : Ino) (K K' : Nat → Prop) (b : GoString)
    (hK : ∀ xe ∈ h.ents, xe.2.1.op.Writes j b → (K xe.1 ↔ K' xe.1)) : h.valAfter j K b = h.valAfter j K' b := by
  classical
  unfold NamesH.valAfter
  have e : h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) =
      h.ents.filter (fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) :=
    List.filter_congr (fun xe hxe => by
      by_cases hw : xe.2.1.op.Writes j b
      · simp only [hK xe hxe hw]
      · simp only [hw, and_false])
  rw [e]

theorem rmClose_eq {d : DataAbs} (hp : d.pend = none) :
    ({ rmWin d with db := none, pend := none } : DataAbs) = { d with db := none } := by
  rcases d with ⟨db, pd⟩
  simp only at hp
  subst hp
  cases db <;> rfl

theorem noRm_eq {d : DataAbs} (hp : d.pend = none) :
    ({ d with db := none, pend := none } : DataAbs) = { d with db := none } := by
  rcases d with ⟨db, pd⟩
  simp only at hp
  subst hp
  rfl

open Fs in
/-- **The open's input after the removal**: code's halves at `{d with db := none}` and the open's rows there. -/
theorem btfFx_close (R : DataN → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (jd J0 i0 : Ino) (x' : Ino × DirCl × DataSub × backend.Data) (hpn : d.pend = none)
    (hxj : x'.1 = jd) :
    isDataStore dc cl g γt ∗ ghostVar g.γa (1 : Qp).half { d with db := none } ∗ dataView g (.first, J0, i0) ∗
        osPathS dc.R dc.dd (DFrac.own 1) jd ∗ (∃ q : Qp, osCallPerm (callKey dc.R dc.dd) q) ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ghostVar g.γdr (1 : Qp).half x' ∗
        R dc { d with db := none } ∗ (∃ γp : GName, dataPin g.γps γp) ⊢
      ∃ d' : DataAbs, ⌜d'.db = none⌝ ∗ btfFx R dc cl g γt d' := by
  iintro ⟨#Hds, Ha, Hv, Hp, Hc, Hk, Hx, HR, Hpin⟩
  iexists { d with db := none }
  isplitr
  · ipureintro; rfl
  unfold btfFx dataCodeFo
  isplitr
  · iexact Hds
  isplitl [Ha Hv Hp Hc Hk Hx]
  · isplitl [Ha]
    · iexact Ha
    iexists jd, J0, i0
    isplitl [Hv]
    · iexact Hv
    isplitl [Hp]
    · iexact Hp
    isplitl [Hc]
    · iexact Hc
    isplitl [Hk]
    · iexact Hk
    iexists x'
    isplitr
    · ipureintro; exact hxj
    · iexact Hx
  isplitr
  · ipureintro; exact ⟨hpn, .inl rfl⟩
  isplitl [HR]
  · iexact HR
  · iexact Hpin

open Fs in
/-- (H7-data2 2026-12-09) **`dataRemoveF.law`** (MR8′'s text) for the data side whose `Pm` is `memberInvX`, `Fx0`
`btfFx0 R0` and `Fx` `btfFx R`, over code's removal rows (`btfRmRows.law`), `Wu`'s lens (`walUnsavedLensF.law`),
`removeBackendDurably.spec` and no file-system error (`hne`: the deployment's, `etcdFsNoErr`; it rules out the spec's
`nil` after an unlink that is not durable, or not done, which only a file-system fault allows). `db` names nothing:
no unlink, the close at the bound `0` (code's claim writes no `db`, `dataJsTouchOnly`). `db` names a file: the unlink's
`osAUnc` (`dataRmAU`), then the close at the sync's bound (`dataCloseRm`); the open's input at `{d with db := none}`. -/
theorem dataRemoveF_holds [go.BasicIntoValInj] (S : BtFData GF) (T : BtFWal GF)
    (R0 : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (R : DataN → DataAbs → IProp GF)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = btfFx0 R0 dc cl g γt d)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = btfFx R dc cl g γt d)
    (hRm : btfRmRows.law R0 R) (hL : walUnsavedLensF.law T)
    (hspec : removeBackendDurably.spec (GF := GF) (hG := hG)) (hne : FsNoErr) :
    dataRemoveF.law S T := by
  intro cfg a X hXt γw γk γhw γhw2 γnm γds γtw dc cl g γt d hadir hwd hdd
  simp only [hPm, hFx0, hFx]
  iintro %Φ ⟨#Hpkg, #Hz, #Hws, #Hpm, Hwu, Hfx0⟩ HΦ
  ihave Hxe : iprop(⌜∃ γwf, X = compWalLife γwf g.γbn g.γpn g.γwt⌝) $$ []
  · iunfold memberInvX at Hpm
    icases Hpm with ⟨%Cm, %id, %γwf, %γt', %γrl, %KBs, -, %hX, -⟩
    ipureintro; exact ⟨γwf, hX⟩
  icases Hxe with %hXe
  obtain ⟨γwf, hXe⟩ := hXe
  subst hXe
  iunfold btfFx0 at Hfx0
  icases Hfx0 with ⟨#Hds, %x, Hcx, %hp, HR0, %γp, #Hpin⟩
  obtain ⟨hpn, jm, cm, J, h, hx⟩ := hp
  icases hRm dc x d jm cm J h hx $$ HR0 with ⟨%dq, %qc, %hf, #Hos, #Hsi, HpJ, Hperm, Hn, Hback⟩
  obtain ⟨hfit, hdbf⟩ := hf
  iunfold dataCodeFx0 at Hcx
  icases Hcx with ⟨Ha, %jd, %J0, %i0, Hv, HpD, HcD, Hγk, %hxj, Hx⟩
  icases hL cfg a (compWalLife γwf g.γbn g.γpn g.γwt) γw γk γhw γhw2 γnm γds γtw hadir hwd $$ Hwu
    with ⟨%w, Hw, %hwk, HwBack⟩
  obtain ⟨k, hk, hnp⟩ : ∃ k : WalFresh, w.fresh? = some k ∧ ∀ md, k ≠ .pending md := by
    rcases hwk with hw | ⟨md, hw⟩
    · exact ⟨_, hw, fun _ h => by cases h⟩
    · exact ⟨_, hw, fun _ h => by cases h⟩
  have hmem : (NameSet.only [go!"db"]).Mem go!"db" := by simp [NameSet.Mem]
  have hS := hspec cfg dc.R J (.only [go!"db"]) dq qc (1 : Qp).half (1 : Qp).half h
  rw [← hdd] at hS
  have hne' : FsNoErrOn (backendPathsOf dc.dd) := hne.on
  iapply wp_ncfupd_post _ _ rfl
  rcases hdbf with hdb | ⟨i, hi⟩
  · -- `db` names nothing: no unlink
    wp_apply (hS (fun _ => iprop(True)) hmem (Qp.half_add_half 1) hfit) $$ [HpJ Hperm Hn]
      as %err ⟨Hz', HpJ, Hperm, %herr, Hpost⟩
    · iframe Hz Hos Hsi HpJ Hperm Hn
      ileft; ipureintro; exact hdb
    have he : err = interface.nil := herr.resolve_right (fun hh => hh hne')
    icases Hpost with (⟨-, Hn⟩ | ⟨%i', %o, %hi', -, -, -⟩)
    rotate_left
    · rw [hdb] at hi'; cases hi'
    iintro Hnc
    imod osNames_histCoh dc.R J (.only [go!"db"]) _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hcoh⟩
    imod osCommitLb_zero with #H0
    have hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h.ents → y < 0 → K y) →
        h.valAfter J K go!"db" = none := by
      intro K _
      rw [valAfter_congr_writesO h J K (fun _ => True) go!"db"
        (fun xe hxe hw => (hxj.1 jm cm J h hx xe hxe go!"db" (by decide) hw).elim),
        hcoh.2 _ (fun _ _ => trivial) _ hmem, hdb]
    imod dataCloseRm (compWalLife γwf g.γbn g.γpn g.γwt) dc cl g γt d x jm cm J J0 i0 h 0 a γw γk γhw γhw2 γnm γds γtw w k
      γp hx hk hnp hnone $$ Hpm Hpin Hds Hws Hnc Ha Hv Hx H0 Hw with ⟨Hnc, Ha, Hv, Hx, Hw, #Hshot⟩
    rw [noRm_eq hpn]
    ihave HR := Hback $$ %h %hdb HpJ Hperm Hn
    imodintro
    isplitl [Hnc]
    · iexact Hnc
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact he
    isplitl [HwBack Hw]
    · iapply HwBack; iexact Hw
    isplitr
    · iexact Hshot
    iapply btfFx_close R dc cl g γt d jd J0 i0 (x.1, x.2.1, x.2.2.1, (∅ : backend.Data)) hpn hxj.2
    isplitr
    · iexact Hds
    isplitl [Ha]
    · iexact Ha
    isplitl [Hv]
    · iexact Hv
    isplitl [HpD]
    · iexact HpD
    isplitl [HcD]
    · iexact HcD
    isplitl [Hγk]
    · iexact Hγk
    isplitl [Hx]
    · iexact Hx
    isplitl [HR]
    · iexact HR
    · iexists γp; iexact Hpin
  · -- `db` names the file `i`: the lent unlink, then the close at the sync's bound
    ihave Hau := dataRmAU dc cl g γt d x jm cm J J0 i0 h i a γwf γw γk γhw γhw2 γnm γds γtw w k γp hx hpn hk hnp
      $$ Hpin Hds Hws Ha Hv Hx Hw
    wp_apply (hS _ hmem (Qp.half_add_half 1) hfit) $$ [HpJ Hperm Hn Hau]
      as %err ⟨Hz', HpJ, Hperm, %herr, Hpost⟩
    · iframe Hz Hos Hsi HpJ Hperm Hn
      iright; iexists i; iframe Hau; ipureintro; exact hi
    have he : err = interface.nil := herr.resolve_right (fun hh => hh hne')
    icases Hpost with (⟨%h0, -⟩ | ⟨%i', %o, %hi', ⟨Ha, Hv, Hx, Hw⟩, Hout, Hb⟩)
    · rw [hi] at h0; cases h0
    rw [hi] at hi'
    cases hi'
    ihave Hb := Hb $$ %hne'
    icases Hb with ⟨%n, #Hn', %ho⟩
    obtain ⟨y, s, rfl, hy⟩ := ho
    ihave Hn := rmFileOutN_claimO J i h _ _ $$ Hout
    have hcur : (rmOutHo J i h (some (y, s))).cur !! go!"db" = none := by
      simp only [rmOutHo, NamesH.log]
      rw [restrictN_lookup _ _ _ hmem]
      exact GMap.lookup_delete_eq _ _
    iintro Hnc
    imod dataCloseRm (compWalLife γwf g.γbn g.γpn g.γwt) dc cl g γt (rmWin d)
      (x.1, x.2.1, (some (jm, cm, some (J, rmOutHo J i h (some (y, s)))) : DataSub), x.2.2.2) jm cm J J0 i0
      (rmOutHo J i h (some (y, s))) n a γw γk γhw γhw2 γnm γds γtw w k γp rfl hk hnp (rmOutHo_gone J i h y s n hy)
      $$ Hpm Hpin Hds Hws Hnc Ha Hv Hx Hn' Hw with ⟨Hnc, Ha, Hv, Hx, Hw, #Hshot⟩
    rw [rmClose_eq hpn]
    ihave HR := Hback $$ %(rmOutHo J i h (some (y, s))) %hcur HpJ Hperm Hn
    imodintro
    isplitl [Hnc]
    · iexact Hnc
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact he
    isplitl [HwBack Hw]
    · iapply HwBack; iexact Hw
    isplitr
    · iexact Hshot
    iapply btfFx_close R dc cl g γt d jd J0 i0
      (x.1, x.2.1, (some (jm, cm, some (J, rmOutHo J i h (some (y, s)))) : DataSub), (∅ : backend.Data)) hpn hxj.2
    isplitr
    · iexact Hds
    isplitl [Ha]
    · iexact Ha
    isplitl [Hv]
    · iexact Hv
    isplitl [HpD]
    · iexact HpD
    isplitl [HcD]
    · iexact HcD
    isplitl [Hγk]
    · iexact Hγk
    isplitl [Hx]
    · iexact Hx
    isplitl [HR]
    · iexact HR
    · iexists γp; iexact Hpin


open Fs in
/-- (H7-data2 2026-12-09) **`dataRemoveF_holds` at the deployment's premise**: `hne` from `backend.FsNoErrAll`, the
premise `bootFirstS_holds'` already takes (`hnf`, `etcdFsNoErr`), as its `hfe` is derived: no new premise up the chain. -/
theorem dataRemoveF_holds_nf [go.BasicIntoValInj] (S : BtFData GF) (T : BtFWal GF)
    (R0 : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (R : DataN → DataAbs → IProp GF)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = btfFx0 R0 dc cl g γt d)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = btfFx R dc cl g γt d)
    (hRm : btfRmRows.law R0 R) (hL : walUnsavedLensF.law T)
    (hspec : removeBackendDurably.spec (GF := GF) (hG := hG)) (hnf : backend.FsNoErrAll) :
    dataRemoveF.law S T :=
  dataRemoveF_holds S T R0 R hPm hFx0 hFx hRm hL hspec
    (by obtain ⟨Sio, h1, h2, h3, h4⟩ := hnf.ok; exact ⟨Sio, h1, h3, h4, h2⟩)


/-! ### The Torn steps' data frame (H7-data2, 2026-12-09; `walTornDataBridge.law`) -/

/-- (H7-data2 2026-12-09) **The data side's frame on the `haveWAL` paths** (`S.Fxh` and `S.Fxh2`, one frame: the
directory probe touches no data): `wp_tornLentG`'s backend part at the record `bkl` (`walTornBk`) and the leftovers
`L`. Both paths that use it (`walTornF.law`, `walHaveErrF.law`) end in `Fatal`, so nothing after the probe needs more
than `walTornBk`; the leftovers are dropped there. -/
def btfTornFx (L : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs →
    Loc → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (bkl : Loc) : IProp GF :=
  iprop(walTornBk cfg bkl ∗ L cfg dc cl g γt d bkl)

/-- (H7-data2 2026-12-09) **`walTornDataBridge.law`** at a data side whose `Fxh` and `Fxh2` are both `btfTornFx L`:
(i) is the identity, (ii) drops the leftovers. What remains of the data side's Torn steps is the backend step
(`walTornF.law`'s first conjunct, `walTornF_holds`' `hHB`): `bootstrapBackend(cfg, true)` from `Fx0` gives
`btfTornFx L`, `walTornBk` at the first start's commit bound (`walFresh`'s commit `0`). -/
theorem walTornDataBridge_holds (S : BtFData GF)
    (L : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF)
    (hFxh : ∀ cfg dc cl g γt d bkl, S.Fxh cfg dc cl g γt d bkl = btfTornFx L cfg dc cl g γt d bkl)
    (hFxh2 : ∀ cfg dc cl g γt d bkl, S.Fxh2 cfg dc cl g γt d bkl = btfTornFx L cfg dc cl g γt d bkl) :
    walTornDataBridge.law S := by
  intro cfg dc cl g γt d bkl _
  rw [hFxh, hFxh2]
  unfold btfTornFx
  refine ⟨?_, ?_⟩
  · iintro H
    iexact H
  · iintro ⟨H, -⟩
    iexact H


open Fs in
/-- (H7-data2 2026-12-09; H7's ruling, option (2); ledger "`walTornBk` shrunk to what precedes the Fatal") **The data
side's backend step on the torn `haveWAL` path** (OPEN named law: a hypothesis, never an axiom; **unproved, not known
false**). `walTornF.law`'s first conjunct (`hHB`) at the data side `Fx0 = btfFx0 R0`, `Fxh = btfTornFx L`, the WAL side
`Wh = Wh1 = walWh` passed through (the open's `ValidSnapshotEntries` and `recoverSnapshot` read the WAL files, lent and
returned): `bootstrapBackend(cfg, true)` errs, or gives the record and its snapshot (`walTornBk`) and the leftovers.
True in real runs: both success arms of `bootstrapBackend.specRestartAtM` (nt = false) give `bkl ↦ bk` and an
`ownSnapCC` of `bk.snapshot'` (at the files' base pair, or at a pair `s` above it for torn files), which is
`walTornBk`. It stands for: the `.first` open lend (a store arm lending the whole `db` claim to a crash-mode open, the
D7/D8-style gaps DataRestartOpen lists, scheduled with them); `specRestartAtM`'s other premises (`bootCfgOk` beyond
the flag, the write-back budget, `dbOpensOk`, `D ≠ ∅`, which a torn WAL's pending phase gives through `dbLive`,
`snapOpensOk`, the snap directory's torn input and revival take). (data2-torn × tornwin stage 2, (A); E #92 7590120115) `walWh` also
holds the unnamed WAL at tornwin's `(2, 0)` probe; the law stays satisfiable there: that WAL reads as nothing saved
(`walNoSaveD`), as area D's named blank does, and the backend step passes `walWh` through without reading its arm. -/
abbrev btfTornOpen.law [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (R0 : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (L : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF) :
    Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → dc.dd = cfg.DataDir' →
    cfg.UnsafeNoFsync' = false →
    bootFirstG.haveBackend.law cfg iprop(walWh cfg a X γw γk γhw γhw2 γnm γds γtw ∗ btfFx0 R0 dc cl g γt d)
      (fun bkl => iprop(walWh cfg a X γw γk γhw γhw2 γnm γds γtw ∗ btfTornFx L cfg dc cl g γt d bkl))

open Fs in
/-- (H7-data2 2026-12-09) **`hHB` from `btfTornOpen.law`** at a data side whose `Fx0` is `btfFx0 R0` and `Fxh`
`btfTornFx L`, and a WAL side whose `Wh`, `Wh1` are `walWh`: `walTornF_holds`' backend step. -/
theorem walTornHB_of_open [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] (S : BtFData GF) (T : BtFWal GF)
    (R0 : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (L : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF)
    (hWh : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw, T.Wh cfg a X γw γk γhw γhw2 γnm γds γtw = walWh cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hWh1 : ∀ cfg a X γw γk γhw γhw2 γnm γds γtw bkl, T.Wh1 cfg a X γw γk γhw γhw2 γnm γds γtw bkl = walWh cfg a X γw γk γhw γhw2 γnm γds γtw)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = btfFx0 R0 dc cl g γt d)
    (hFxh : ∀ cfg dc cl g γt d bkl, S.Fxh cfg dc cl g γt d bkl = btfTornFx L cfg dc cl g γt d bkl)
    (hO : btfTornOpen.law R0 L) :
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
      [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
      (d : DataAbs),
      a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → dc.dd = cfg.DataDir' →
      cfg.UnsafeNoFsync' = false →
      bootFirstG.haveBackend.law cfg iprop(T.Wh cfg a X γw γk γhw γhw2 γnm γds γtw ∗ S.Fx0 cfg dc cl g γt d)
        (fun bkl => iprop(T.Wh1 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh cfg dc cl g γt d bkl)) := by
  intro cfg a X _ γw γk γhw γhw2 γnm γds γtw dc cl g γt d had hwd hdd hU
  simp only [hWh, hWh1, hFx0, hFxh]
  exact hO cfg a X γw γk γhw γhw2 γnm γds γtw dc cl g γt d had hwd hdd hU

open Fs in
/-- (H7-data2 2026-12-09) **`bootFirstS_holds` at the data side `btfFx0 R0`/`btfFx R`/`memberInvX`**: `hRm` is no
longer a hypothesis. It is `dataRemoveF_holds_nf`, over code's removal rows (`btfRmRows.law`), `Wu`'s lens
(`walUnsavedLensF.law`), `removeBackendDurably.spec` and the same `hnf` (`backend.FsNoErrAll`) `bootFirstS_holds`
takes. -/
theorem bootFirstS_holds_btf [go.BasicIntoValInj] (S : BtFData GF) (T : BtFWal GF)
    (R0 : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (R : DataN → DataAbs → IProp GF)
    (hC : ∀ [MemStorReg GF], bootFirstG.callees (GF := GF) (hG := hG))
    (hS : BtFData.ok (GF := GF) S)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = btfFx0 R0 dc cl g γt d)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = btfFx R dc cl g γt d)
    (hRmRows : btfRmRows.law R0 R) (hL : walUnsavedLensF.law T)
    (hspec : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hDU : dataDiscardUpdF.law (GF := GF) S)
    (hEx : walExistF.law (GF := GF) T) (hUn : walUnsavedF.law (GF := GF) T)
    (hTorn : walTornF.law (GF := GF) S T) (hHErr : walHaveErrF.law (GF := GF) S T)
    (hDis : walDiscardF.law (GF := GF) T) (hnf : backend.FsNoErrAll) :
    bootFirstK.law (GF := GF) (hG := hG) (fun R' cfg U γ id N dir cs => bootFirstS S T R' cfg U γ id N dir cs) :=
  bootFirstS_holds S T hC hS (dataRemoveF_holds_nf S T R0 R hPm hFx0 hFx hRmRows hL hspec hnf) hDU hEx hUn hTorn
    hHErr hDis hnf

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
