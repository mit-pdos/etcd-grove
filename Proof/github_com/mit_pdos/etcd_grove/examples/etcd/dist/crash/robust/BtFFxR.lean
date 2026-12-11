/- Lean-first (no Rocq counterpart).

**The data side's laws at the open's input `btfFxR`** (#92, the d4-hSC lead's plan of 2026-12-10; etcd-grove-d4 hSC
helper btfs): bopen's `btfFxR R` (`BtFOpenDefs.lean`: code's side at its row state `x`, the open's rows `R` at `x`, the
member's fact) in place of `btfFx R`, so that the open's rows are stated at the row `γdr` names. `btfKeepR.law` and
`btfRmRowsR.law` restate `btfKeep.law`/`btfRmRows.law` at `x`-indexed rows (the removal's rows at the row after the
unlink: `member/snap`'s claim on `db` at its new history, the backend's data `∅`); `hNoWal_noneR`,
`dataDiscardUpdF_holdsR`, `dataRemoveF_holdsR` are `BtFDataDefs.lean`'s proofs at `btfFxR`.

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFOpenDefs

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

/-- **Code's removal rows at `x`-indexed open rows** (`btfRmRows.law` with `R` at the row after the unlink: `member/snap`'s
claim on `db` at its history `h'`, the backend's data `∅`). -/
abbrev btfRmRowsR.law (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) : Prop :=
  ∀ (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino)
    (h : Fs.NamesH), x.2.2.1 = some (jm, cm, some (J, h)) →
    R0 dc x d ⊢ ∃ (dq : DFrac) (qc : Qp),
      ⌜Fs.DirFits dc.dd ∧ (h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i))⌝ ∗
      Fs.osInv ∗ Fs.osSharedInv dc.R ∗
      Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J ∗ Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
      (∀ h' : Fs.NamesH, ⌜h'.cur !! go!"db" = none⌝ -∗ Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J -∗
        Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc -∗
        Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h' -∗
        R dc ((x.1, x.2.1, (some (jm, cm, some (J, h'))), (∅ : backend.Data)) : Fs.Ino × DirCl × DataSub × backend.Data)
          { d with db := none })

/-- **Code's rows with no removal, at `x`**: the rows after the snapshot step are the open's, at the same row. -/
abbrev btfKeepR.law (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) : Prop :=
  ∀ (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs), R0 dc x d ⊢ R dc x d

open Fs in
/-- **The open's input after the removal**, at `btfFxR`: code's halves at `{d with db := none}` and the row `x'`, the
open's rows there, the member's fact. -/
theorem btfFxR_close (R : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (dc : DataN)
    (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (jd J0 i0 : Ino) (x' : Ino × DirCl × DataSub × backend.Data) (hpn : d.pend = none)
    (hxj : x'.1 = jd) :
    isDataStore dc cl g γt ∗ ghostVar g.γa (1 : Qp).half { d with db := none } ∗ dataView g (.first, J0, i0) ∗
        osPathS dc.R dc.dd (DFrac.own 1) jd ∗ (∃ q : Qp, osCallPerm (callKey dc.R dc.dd) q) ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ghostVar g.γdr (1 : Qp).half x' ∗
        R dc x' { d with db := none } ∗
        (∃ (X : WalAbs → IProp GF) (γnm γhw γds : GName), memberInvX X cl dc g γnm γhw γds) ∗
        (∃ γp : GName, dataPin g.γps γp) ∗ cl.Rk0 ⊢
      ∃ d' : DataAbs, ⌜d'.db = none⌝ ∗ (btfFxR R dc cl g γt d' ∗ btfRkOut cl g d') := by
  iintro ⟨#Hds, Ha, Hv, Hp, Hc, Hk, Hx, HR, Hmi, Hpin, Hrk⟩
  iexists { d with db := none }
  isplitr
  · ipureintro; rfl
  ihave Hrk := (btfRkOut_none cl g { d with db := none } rfl).2 $$ Hrk
  iframe Hrk
  unfold btfFxR dataCodeFoR
  isplitr
  · iexact Hds
  iexists x'
  isplitl [Ha Hv Hp Hc Hk Hx]
  · iframe Ha
    iexists jd, J0, i0
    iframe Hv Hp Hc Hk Hx
    ipureintro; exact hxj
  isplitr
  · ipureintro; exact ⟨hpn, .inl rfl⟩
  iframe HR Hmi Hpin

open backend storage in
/-- (H7-d11 2026-12-09; restated by H7-data2 2026-12-09 at `hNoWal`'s current text, `BootFirstComp.lean`) **`hNoWal`**,
on `S.Fx0 = btfFx0 R0` and `S.Fx = btfFx R`: the tie's pure arm is `btfFx`'s pre-image fact; its WAL arm, the store's
named mark, is refuted at `wal.Exist`'s checked pin (`ic.2 = 0`) by `walCheckedF_noMark` (at either of `Exist`'s states
`w'`); code's side drops touch-only (`dataCodeFx_o`) and its rows pass through (`btfKeep.law`). The WAL package's
`Assumptions` instance is `walCheckedF_noMark`'s section variable. -/
theorem hNoWal_noneR [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] (S : BtFData GF) (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = btfFx0 R0 dc cl g γt d)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = btfFxR R dc cl g γt d)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds)
    (hK : btfKeepR.law R0 R) :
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
  rw [hFx0, hFx, hPm]
  unfold btfFx0 btfFxR ncfupd
  iintro ⟨Hws, #Hpm, Htie, Hpart, Hrw, Hds, %x, Hcx, %hp, HR0, %γp, #Hpin⟩ Hnc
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
    iexists x
    isplitl [Hcx]
    · iapply dataCodeFx_oR; iexact Hcx
    isplitr
    · ipureintro; exact ⟨hp.1, ht⟩
    isplitl [HR0]
    · iapply hK; iexact HR0
    isplitr
    · iexists X, γnm, γhw, γds
      iexact Hpm
    iexists γp; iexact Hpin
  · ihave Hf : iprop(|={⊤}=> False) $$ [Hws Hrw Hmk Hnc]
    · iapply (walCheckedF_noMark a X (token γtw) γw γk γhw γhw2 γnm γds w' i ic j ⊤ CoPset.subseteq_top hic)
      iframe Hws Hrw Hmk Hnc
    imod Hf
    iexfalso
    iexact Hf


/-- **`dataDiscardUpdF.law`** (MR10's text) for any data side whose `Pm` is `memberInvX` and whose `Fx` is `btfFxR R`
with code's first payload's input `btfRkOut` (at no backend, `cl.Rk0`, which the store's owner side borrowed at
`wal.Discard` needs, `dataBody_absent_own`). -/
theorem dataDiscardUpdF_holdsR (S : BtFData GF) (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds)
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = iprop(btfFxR R dc cl g γt d ∗ btfRkOut cl g d)) :
    dataDiscardUpdF.law S := by
  intro cfg X dc cl g γt γnm γhw γds d _ hdb
  simp only [hPm, hFx, btfDiscUpd]
  unfold btfFxR dataCodeFoR
  iintro #Hm %md Hnc ⟨⟨#Hds, %x, ⟨Hγ, Hrest⟩, %hpd, HR, Hmi, Hpin⟩, Hrk⟩ HX
  ihave Hrk := (btfRkOut_none cl g d hdb).1 $$ Hrk
  imod dataDiscardUpd_disc' X dc cl g γt γnm γhw γds d hdb hpd.1 md $$ Hm Hnc Hds Hγ HX Hrk with ⟨Hnc, Hγ, HX, Hrk⟩
  ihave Hrk := (btfRkOut_none cl g d hdb).2 $$ Hrk
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  isplitr [HX]
  · iframe Hrk
    isplitr
    · iexact Hds
    iexists x
    isplitl [Hγ Hrest]
    · isplitl [Hγ]
      · iexact Hγ
      · iexact Hrest
    isplitr
    · ipureintro; exact hpd
    isplitl [HR]
    · iexact HR
    isplitl [Hmi]
    · iexact Hmi
    · iexact Hpin
  · iexact HX


open Fs in
/-- (H7-data2 2026-12-09) **`dataRemoveF.law`** (MR8′'s text) for the data side whose `Pm` is `memberInvX`, `Fx0`
`btfFx0 R0` and `Fx` `btfFx R`, over code's removal rows (`btfRmRows.law`), `Wu`'s lens (`walUnsavedLensF.law`),
`removeBackendDurably.spec` and no file-system error (`hne`: the deployment's, `etcdFsNoErr`; it rules out the spec's
`nil` after an unlink that is not durable, or not done, which only a file-system fault allows). `db` names nothing:
no unlink, the close at `dataCodeFx0`'s committed bound `n` (the claim coherent, `h.next ≤ n`). `db` names a file: the unlink's
`osAUnc` (`dataRmAU`), then the close at the sync's bound (`dataCloseRm`); the open's input at `{d with db := none}`. -/
theorem dataRemoveF_holdsR [go.BasicIntoValInj] (S : BtFData GF) (T : BtFWal GF)
    (R0 : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = iprop(btfFx0 R0 dc cl g γt d ∗ cl.Rk0))
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = iprop(btfFxR R dc cl g γt d ∗ btfRkOut cl g d))
    (hRm : btfRmRowsR.law R0 R) (hL : walUnsavedLensF.law T)
    (hspec : removeBackendDurably.spec (GF := GF) (hG := hG)) (hne : FsNoErr) :
    dataRemoveF.law S T := by
  intro cfg a X hXt γw γk γhw γhw2 γnm γds γtw dc cl g γt d hadir hwd hdd
  simp only [hPm, hFx0, hFx]
  iintro %Φ ⟨#Hpkg, #Hz, #Hws, #Hpm, Hwu, Hfx0, Hrk⟩ HΦ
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
  icases Hcx with ⟨Ha, %jd, %J0, %i0, Hv, HpD, HcD, Hγk, %hxj, ⟨%nb, Hnb, %hnb⟩, Hx⟩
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
    have hbn : h.next ≤ nb := hnb jm cm J h hx
    have hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h.ents → y < nb → K y) →
        h.valAfter J K go!"db" = none := by
      intro K hK
      rw [hcoh.2 K (fun xe hxe => hK xe.1 xe.2.1 xe.2.2 hxe (Nat.lt_of_lt_of_le (hcoh.1 xe hxe) hbn)) _ hmem, hdb]
    imod dataCloseRm (compWalLife γwf g.γbn g.γpn g.γwt) dc cl g γt d x jm cm J J0 i0 h nb a γw γk γhw γhw2 γnm γds γtw w k
      γp hx hk hnp hnone $$ Hpm Hpin Hds Hws Hnc Ha Hv Hx Hnb Hw Hrk with ⟨Hnc, Ha, Hv, Hx, Hw, #Hshot, Hrk⟩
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
    rw [← hx]
    iapply btfFxR_close R dc cl g γt d jd J0 i0 (x.1, x.2.1, x.2.2.1, (∅ : backend.Data)) hpn hxj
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
    isplitr
    · iexists (compWalLife γwf g.γbn g.γpn g.γwt), γnm, γhw, γds
      iexact Hpm
    isplitl [Hpin]
    · iexists γp; iexact Hpin
    iexact Hrk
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
      $$ Hpm Hpin Hds Hws Hnc Ha Hv Hx Hn' Hw Hrk with ⟨Hnc, Ha, Hv, Hx, Hw, #Hshot, Hrk⟩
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
    iapply btfFxR_close R dc cl g γt d jd J0 i0
      (x.1, x.2.1, (some (jm, cm, some (J, rmOutHo J i h (some (y, s)))) : DataSub), (∅ : backend.Data)) hpn hxj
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
    isplitr
    · iexists (compWalLife γwf g.γbn g.γpn g.γwt), γnm, γhw, γds
      iexact Hpm
    isplitl [Hpin]
    · iexists γp; iexact Hpin
    iexact Hrk


open Fs in
/-- (H7-data2 2026-12-09) **`dataRemoveF_holds` at the deployment's premise**: `hne` from `backend.FsNoErrAll`, the
premise `bootFirstS_holds'` already takes (`hnf`, `etcdFsNoErr`), as its `hfe` is derived: no new premise up the chain. -/
theorem dataRemoveF_holds_nfR [go.BasicIntoValInj] (S : BtFData GF) (T : BtFWal GF)
    (R0 : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (hPm : ∀ X C dc g γnm γhw γds, S.Pm X C dc g γnm γhw γds = memberInvX X C dc g γnm γhw γds)
    (hFx0 : ∀ cfg dc cl g γt d, S.Fx0 cfg dc cl g γt d = iprop(btfFx0 R0 dc cl g γt d ∗ cl.Rk0))
    (hFx : ∀ cfg dc cl g γt d, S.Fx cfg dc cl g γt d = iprop(btfFxR R dc cl g γt d ∗ btfRkOut cl g d))
    (hRm : btfRmRowsR.law R0 R) (hL : walUnsavedLensF.law T)
    (hspec : removeBackendDurably.spec (GF := GF) (hG := hG)) (hnf : backend.FsNoErrAll) :
    dataRemoveF.law S T :=
  dataRemoveF_holdsR S T R0 R hPm hFx0 hFx hRm hL hspec
    (by obtain ⟨Sio, h1, h2, h3, h4⟩ := hnf.ok; exact ⟨Sio, h1, h3, h4, h2⟩)


end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
