/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; H7-discard2 task 3, 2026-12-09).** The fresh store's torn WAL, lent:
WT-1's `haveWAL` path (`Unsaved`'s `(false, nil)` at a blank `.made` WAL, so at an incarnation `i` recorded torn,
`walTornI`) runs `IsDirWriteable` and `bootstrapWALFromSnapshot` on the WAL the store's content holds. Their lent
forms (`wp_tornLentG`, `wal.ValidSnapshotEntries.tornLawF.law`) take rows lent at a namespace (`srvFilesLent`); here
the store lends them:

- `walTWt`/`walTRows`/`walTRowsP`: code's witness at the probed value `(i, [t], true, ic)` (`ic.1 ≠ 1`), the content
  with the store's name part and the torn record, nothing persistent;
- `walPhC_tornView`, `walTRows_view`: the torn record refutes the clean arm (`walCleanI_not_torn`), so the content is
  area D's files (`walFilesKN`);
- `walTRows_unl`, `walTRows_drop`, `walRowUnl_mono`: the lens facts `wp_tornLentG` and `tornLawF` take;
- `walStoreLentF`: the store at `walStoreN` lends the rows (`srvFilesLent`);
- `walTornAU`, `walDirWritableAU`: `IsDirWriteable` over the store's update (`bootstrapWalDirWriteable.wp_filesLent`'s
  proof, its update given, since area D's history is blank and `walRowAt` asks for one that is not);
- `walAreaFreshAK_split`: the fresh area's pieces as the lent forms' `walFilesH ∗ walAreaHeld a 1`, and back;
- `walTornBk`: `wp_tornLentG`'s backend part at the first start's empty contents (`walFresh`).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshDiscard
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartBoot
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TouchLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbeLent

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **Code's witness at the torn probe** (the lent rows' `Wt`; the phase unused). -/
def walTWt (γw γk γhw : GName) (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64) (_o : WalPh) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half (WalAbs.made md [] 0) ∗ walHdlP γhw ∗
    ghostVar γk (1 : Qp).half.half (i, [t], true, ic))

/-- **The torn probe's rows**: the store's content and name part at the probed value, and the torn record. -/
def walTRows (a : WalA GF) (γnm : GName) (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64) (_o : WalPh) :
    IProp GF :=
  iprop(walPhC a (i, [t], true, ic) (WalAbs.made md [] 0) ∗ walNmC a γnm (i, [t], true, ic) (WalAbs.made md [] 0) ∗
    WalFs.walTornI (W := a.W) a.dir i)

/-- **The torn probe's persistent rows**: none. -/
def walTRowsP (_o : WalPh) : IProp GF := iprop(⌜True⌝)

/-- **A probed content at a torn incarnation is area D's files** (`ic.1 ≠ 1`): `walRestDN`'s files, or
`walRestAtN`'s area-D arm, its clean arm refuted by the torn record; and the content back from any such files. -/
theorem walPhC_tornView (a : WalA GF) (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64) (hic : ic.1 ≠ W64 1) :
    walPhC a (i, [t], true, ic) (WalAbs.made md [] 0) ∗ WalFs.walTornI (W := a.W) a.dir i ⊢
      ∃ (σ : StorContents) (id cid : w64), walFilesKN a id cid i σ ∗ ⌜md = walMetaEnc id cid⌝ ∗
        (∀ (σ' : StorContents) (id' cid' : w64), walFilesKN a id' cid' i σ' -∗ ⌜md = walMetaEnc id' cid'⌝ -∗
          walPhC a (i, [t], true, ic) (WalAbs.made md [] 0)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  simp only [walPhC, walProbeC]
  rw [if_neg hic]
  by_cases h2 : ic.2 = W64 2
  · rw [if_pos h2]
    simp only [walRestDN]
    iintro ⟨⟨-, %σ, %id, %cid, Hk, %hmd⟩, -⟩
    iexists σ, id, cid
    isplitl [Hk]
    · iexact Hk
    isplitr
    · ipureintro; exact hmd
    iintro %σ' %id' %cid' Hk %hmd'
    isplitr
    · ipureintro; trivial
    iexists σ', id', cid'
    isplitl [Hk]
    · iexact Hk
    ipureintro; exact hmd'
  · rw [if_neg h2]
    simp only [walRestAtN, walNilAtN]
    iintro ⟨⟨-, (⟨%d, Hd, #Hcl, %hd⟩ | ⟨%σ, %id, %cid, Hk, %hmd⟩)⟩, #Ht⟩
    · iexfalso
      ihave #Hno := WalFs.walCleanI_not_torn a.dir i $$ Hcl
      iapply Hno
      iexact Ht
    · iexists σ, id, cid
      isplitl [Hk]
      · iexact Hk
      isplitr
      · ipureintro; exact hmd
      iintro %σ' %id' %cid' Hk %hmd'
      isplitr
      · ipureintro; trivial
      iright
      iexists σ', id', cid'
      isplitl [Hk]
      · iexact Hk
      ipureintro; exact hmd'

/-- **The torn probe's rows hold area D's WAL** at `i`: its durable state, the files' facts (nothing in the server's
history, nothing cut or purged, named) and the metadata's ids; and the rows back at any state with those facts. -/
theorem walTRows_view (a : WalA GF) (γnm : GName) (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh)
    (hic : ic.1 ≠ W64 1) :
    walTRows a γnm md i t ic o ⊢ ∃ (id cid : w64) (σ : StorContents) (d : WalDur),
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walDiskAtI a.dir i d ∗
        ⌜walFilesFactsC id cid σ [] d ∧ d.cut = 0 ∧ d.pur = 0 ∧ d.named = true ∧ md = walMetaEnc id cid⌝ ∗
        (∀ d' : WalDur, WalFs.walDiskAtI a.dir i d' -∗
          ⌜walFilesFactsC id cid σ [] d' ∧ d'.cut = 0 ∧ d'.pur = 0 ∧ d'.named = true⌝ -∗
          walTRows a γnm md i t ic o))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walTRows
  iintro ⟨Hc, Hm, #Ht⟩
  icases walPhC_tornView a md i t ic hic $$ [Hc] with ⟨%σ, %id, %cid, Hk, %hmd, Hback⟩
  · isplitl [Hc]
    · iexact Hc
    iexact Ht
  unfold walFilesKN
  icases Hk with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  iexists id, cid, σ, d
  isplitl [Hd]
  · iexact Hd
  isplitr
  · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hmd⟩
  iintro %d' Hd' %hf'
  isplitl [Hd' Hback]
  · iapply Hback $$ %σ %id %cid [Hd'] %hmd
    iexists d'
    iframe Hd' Hn Hsy
    ipureintro; exact hf'
  isplitl [Hm]
  · iexact Hm
  iexact Ht

/-- **The files' facts at other ids of the same metadata, at the empty history's contents.** -/
theorem walFilesFactsC_reid {id cid id' cid' : w64} {σ : StorContents} {d : WalDur}
    (h : walFilesFactsC id' cid' σ [] d) (he : walMetaEnc id' cid' = walMetaEnc id cid) :
    walFilesFactsC id cid EtcdGrove.walFresh [] d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, walRead_nil, h3, h4, h5, h6.trans he, h7, h8⟩

/-- **The lens `walRowUnl` at a weaker fact.** -/
theorem walRowUnl_mono {Ph : Type} (RowsT : Ph → IProp GF) (a : WalA GF) (iw : Nat) (P P' : WalDur → Prop) (o : Ph)
    (h : ∀ d, P d → P' d) (hr : walRowUnl RowsT a iw P o) : walRowUnl RowsT a iw P' o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl at hr ⊢
  iintro HT
  ihave ⟨%d, Hd, %hd, Hback⟩ := hr $$ HT
  iexists d
  isplitl [Hd]
  · iexact Hd
  isplitr
  · ipureintro; exact h d hd
  iexact Hback

/-- **The torn probe's rows read no `unl`** (`walRowUnl`, the lens `wp_tornLentG` and `tornLawF` take), at the ids
`md` encodes and the empty history's contents. -/
theorem walTRows_unl (a : WalA GF) (γnm : GName) (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh)
    (id cid : w64) (hic : ic.1 ≠ W64 1) (hmd : md = walMetaEnc id cid) :
    walRowUnl (walTRows a γnm md i t ic) a i
      (fun d => walFilesFactsC id cid EtcdGrove.walFresh [] d ∧ d.cut = 0 ∧ d.pur = 0) o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl
  iintro HT
  icases walTRows_view a γnm md i t ic o hic $$ HT with ⟨%id', %cid', %σ, %d, Hd, %hf, Hback⟩
  obtain ⟨hfc, hc, hp, hn, hmd'⟩ := hf
  iexists d
  isplitl [Hd]
  · iexact Hd
  isplitr
  · ipureintro; exact ⟨walFilesFactsC_reid hfc (hmd'.symm.trans hmd), hc, hp⟩
  iintro %u Hd
  have hf' : walFilesFactsC id' cid' σ [] { d with unl := u } ∧ ({ d with unl := u } : WalDur).cut = 0 ∧
      ({ d with unl := u } : WalDur).pur = 0 ∧ ({ d with unl := u } : WalDur).named = true :=
    ⟨hfc, hc, hp, hn⟩
  iapply Hback $$ %({ d with unl := u } : WalDur) Hd %hf'

/-- **The torn probe's rows hold its WAL sized and empty in the server's history, and take it back** (`walRowDrop` at
the empty history: no drop is pending, so the commit puts back the same state). -/
theorem walTRows_drop (a : WalA GF) (γnm : GName) (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh)
    (hic : ic.1 ≠ W64 1) :
    walRowDrop (walTRows a γnm md i t ic) a i [] o o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have hX : walDropOps (walPendDrop ([] : WalHist)) = [] := by
    first
      | rfl
      | simp [walPendDrop, walDropOps]
      | decide
  unfold walRowDrop
  rw [hX]
  simp only [List.append_nil]
  iintro HT
  icases walTRows_view a γnm md i t ic o hic $$ HT with ⟨%id', %cid', %σ, %d, Hd, %hf, Hback⟩
  obtain ⟨hfc, hc, hp, hn, -⟩ := hf
  have hf' : walFilesFactsC id' cid' σ [] d ∧ d.cut = 0 ∧ d.pur = 0 ∧ d.named = true := ⟨hfc, hc, hp, hn⟩
  iexists d
  isplitl [Hd]
  · iexact Hd
  isplitr
  · ipureintro; exact ⟨hfc.2.2.2.2.2.2.1, hfc.1⟩
  isplit
  · iintro Hd
    iapply Hback $$ %d Hd %hf'
  · iintro Hd
    iapply Hback $$ %d Hd %hf'

/-- **The store lends the torn probe's rows** at `walStoreN` (`srvFilesLent`): opening it at code's witness gives the
content and name part (`walStoreF_accW`), with the torn record beside; the take-back closes it at the same value. -/
theorem walStoreLentF (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γtw : GName)
    (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64)
    (hfr : ∃ k : WalFresh, (WalAbs.made md [] 0).fresh? = some k) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm w ∗ X w)) (token γtw) ⊢
      WalFs.walTornI (W := a.W) a.dir i -∗
      srvFilesLent walStoreN (walTWt γw γk γhw md i t ic) (walTRows a γnm md i t ic) walTRowsP := by
  iintro #Hs #Ht
  unfold srvFilesLent
  iintro !> %E %o %hE Hw Hnc
  iunfold walTWt at Hw
  icases Hw with ⟨Hg, Hp, Hk⟩
  imod walStoreF_accW a X (token γtw) γw γk γhw γnm (WalAbs.made md [] 0) (i, [t], true, ic) E hE hfr (by simp)
    $$ [Hs Hg Hp Hk Hnc] with ⟨Hnc, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hk Hnc
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  isplitl [Hc Hm]
  · iunfold walTRows
    isplitl [Hc]
    · iexact Hc
    isplitl [Hm]
    · iexact Hm
    iexact Ht
  isplitr [HX Hcl]
  · iunfold walTRowsP
    inext
    imodintro
    ipureintro; trivial
  iintro %o' %ho HT -
  iunfold walTRows at HT
  icases HT with ⟨Hc, Hm, -⟩
  imod Hcl $$ %(i, [t], true, ic) %(WalAbs.made md [] 0) %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
  imodintro
  iunfold walTWt
  isplitl [Hg]
  · iexact Hg
  isplitl [Hp]
  · iexact Hp
  iexact Hk

/-- **The store's update at the torn probe** (crash-aware, as `walRowAt_auNc`'s): it opens the store at code's
witness, reads area D's WAL at `i` and puts the content back unchanged; its commit says a WAL is there and gives the
witness back. -/
theorem walTornAU (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γtw : GName)
    (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh) (hic : ic.1 ≠ W64 1)
    (hfr : ∃ k : WalFresh, (WalAbs.made md [] 0).fresh? = some k) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm w ∗ X w)) (token γtw) ⊢
      WalFs.walTornI a.dir i -∗ walTWt γw γk γhw md i t ic o -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir i x }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir i x, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜x ≠ none⌝ ∗
          walTWt γw γk γhw md i t ic o }>) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hs #Ht Hw Hnc
  iauintro
  unfold atomic_acc
  iunfold walTWt at Hw
  icases Hw with ⟨Hg, Hp, Hk⟩
  imod walStoreF_accW a X (token γtw) γw γk γhw γnm (WalAbs.made md [] 0) (i, [t], true, ic) WalFs.walAuMask
    walStoreN_sub_walAuMask hfr (by simp) $$ [Hs Hg Hp Hk Hnc] with ⟨Hnc, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hk Hnc
  ihave HT : walTRows a γnm md i t ic o $$ [Hc Hm]
  · iunfold walTRows
    isplitl [Hc]
    · iexact Hc
    isplitl [Hm]
    · iexact Hm
    iexact Ht
  icases walTRows_view a γnm md i t ic o hic $$ HT with ⟨%id, %cid, %σ, %d, Hd, %hf, Hback⟩
  have hf' : walFilesFactsC id cid σ [] d ∧ d.cut = 0 ∧ d.pur = 0 ∧ d.named = true :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (some d)
  iunfold WalFs.walDiskAtI at Hd
  iframe Hd
  isplit
  · iintro Hd
    imod Hclose with -
    ihave HT := Hback $$ %d [Hd] %hf'
    · iunfold WalFs.walDiskAtI; iexact Hd
    iunfold walTRows at HT
    icases HT with ⟨Hc, Hm, -⟩
    imod Hcl $$ %(i, [t], true, ic) %(WalAbs.made md [] 0) %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
    imodintro
    iframe Hnc
    iunfold walTWt
    iframe Hg Hp Hk
  · iintro Hd
    imod Hclose with -
    ihave HT := Hback $$ %d [Hd] %hf'
    · iunfold WalFs.walDiskAtI; iexact Hd
    iunfold walTRows at HT
    icases HT with ⟨Hc, Hm, -⟩
    imod Hcl $$ %(i, [t], true, ic) %(WalAbs.made md [] 0) %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
    imodintro
    iframe Hnc
    isplitr
    · ipureintro; simp
    iunfold walTWt
    iframe Hg Hp Hk

/-- **`fileutil.IsDirWriteable(a.dir)` over a given update** (`bootstrapWalDirWriteable.wp_filesLent`'s proof, its
update `walRowAt_auNc`'s replaced by any crash-aware update committing with a WAL there and giving `Pw`): `Pw`, the
lock token and the half permission, and the area's share back. -/
theorem walDirWritableAU
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG))
    [go.BasicIntoValInj] (a : WalA GF) (iw : Nat) (qp : Qp) (Pw : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
          AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir iw x }> @ WalFs.walAuMask, ∅
            <{ WalFs.walDirIsI a.dir iw x, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜x ≠ none⌝ ∗
              Pw }>)) ∗
        walFilesH a ∗ walAreaHeld a qp }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #a.dir))
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ Pw ∗ walFilesH a ∗ walAreaHeld a qp }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hau, Hh, Harea⟩ HΦ
  iunfold walFilesH at Hh
  icases Hh with ⟨Htok, Hc⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp, %har⟩
  obtain ⟨hia, hca, hfit⟩ := har
  iapply wp_ncfupd_post _ _ rfl
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod WalFs.walTouch_pin walSrvMr a.R a.jr a.r a.dir go!"wal" iw (fun _ => Pw) hia
    $$ Hao Hres Htok Hau Hnc with ⟨Hnc, #Hos, #Hsi, %J, %X, %hJ, %q, %I, %hbX, Hp, Hq, HLd, #HL, Ht, Hrel⟩
  imodintro
  iframe Hnc
  wp_apply (hW a.dir a.R J (DFrac.own q) (.except X) WalFs.qQuarter ((1 : Qp).half + WalFs.qQuarter) (1 : Qp).half
      hJ (WalFs.walTouchLd a.dir I J X) (by have := hfit.1; omega) hbX WalFs.touch_quarter_three)
    $$ [Hp Hc Hq HLd Ht] as %err ⟨#He, Hp, Hc, %hJ', Hq, HLd, Ht, -⟩
  · iframe; iframe #
  iintro Hnc
  imod Hrel $$ %hJ' Hp Hq HLd Ht Hnc with ⟨Hnc, Hres, Htok, %x, Hw⟩
  imodintro
  iframe Hnc
  iapply HΦ
  isplitr [Hw Htok Hc Hpath Hres Hcp]
  · iexact He
  isplitl [Hw]
  · iexact Hw
  isplitl [Htok Hc]
  · iunfold walFilesH
    iframe Htok Hc
  iunfold walAreaHeld
  iframe Hao Hpath Hres Hcp
  ipureintro; exact ⟨hia, hca, hfit⟩

/-- **The metadata's ids, read off the store's content** at the torn probe (the content is area D's files, of
metadata `walMetaEnc id cid`), the store closed again at the same value. -/
theorem walTornIds (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γtw : GName)
    (md : WalMeta) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh) (hic : ic.1 ≠ W64 1)
    (hfr : ∃ k : WalFresh, (WalAbs.made md [] 0).fresh? = some k) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm w ∗ X w)) (token γtw) ∗
      WalFs.walTornI (W := a.W) a.dir i ∗ walTWt γw γk γhw md i t ic o ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢
      |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walTWt γw γk γhw md i t ic o ∗
        ⌜∃ id cid : w64, md = walMetaEnc id cid⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨#Hs, #Ht, Hw, Hnc⟩
  iunfold walTWt at Hw
  icases Hw with ⟨Hg, Hp, Hk⟩
  imod walStoreF_accW a X (token γtw) γw γk γhw γnm (WalAbs.made md [] 0) (i, [t], true, ic) ⊤
    (fun _ _ => CoPset.mem_full) hfr (by simp) $$ [Hs Hg Hp Hk Hnc] with ⟨Hnc, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hk Hnc
  icases walPhC_tornView a md i t ic hic $$ [Hc] with ⟨%σ, %id, %cid, Hf, %hmd, Hback⟩
  · isplitl [Hc]
    · iexact Hc
    iexact Ht
  ihave Hc := Hback $$ %σ %id %cid Hf %hmd
  imod Hcl $$ %(i, [t], true, ic) %(WalAbs.made md [] 0) %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
  imodintro
  iframe Hnc
  isplitl [Hg Hp Hk]
  · iunfold walTWt
    iframe Hg Hp Hk
  ipureintro; exact ⟨id, cid, hmd⟩

/-- **The fresh area's pieces as the lent forms' `walFilesH ∗ walAreaHeld a 1`** (the root's whole call permission
split into its half and the WAL directory's half, one key: `walArea_permJoin`'s), and back. -/
theorem walAreaFreshAK_split (a : WalA GF) (dir : GoString) :
    walAreaFreshAK a dir ⊢ walFilesH a ∗ walAreaHeld a 1 ∗ (walFilesH a -∗ walAreaHeld a 1 -∗ walAreaFreshAK a dir) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walAreaFreshAK
  iintro ⟨%hp, #Ho, #Hd, Hp, Hr, Hc, Hu⟩
  have hia := hp.2.1
  icases Fs.osPathS_callKey (L := hG.goose_localGS) _ _ _ _ $$ Hp with ⟨Hp, %hkc⟩
  have hk : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  icases (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).1 $$ Hc with ⟨Hc, Hc2⟩
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk.symm $$ Hc2
  isplitl [Hu Hc2]
  · iunfold walFilesH
    isplitl [Hu]
    · iexact Hu
    iexact Hc2
  isplitl [Hp Hr Hc]
  · iapply walAreaHeld_intro a 1 hia hp.2.2.1
    isplitr
    · iexact Ho
    isplitl [Hp]
    · iexact Hp
    isplitl [Hr]
    · iexact Hr
    iexact Hc
  iintro Hh Hheld
  iunfold walFilesH at Hh
  icases Hh with ⟨Hu, Hc2⟩
  iunfold walAreaHeld at Hheld
  icases Hheld with ⟨-, Hp, Hr, Hc, -⟩
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk $$ Hc2
  ihave Hc := (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).2 $$ [Hc Hc2]
  · isplitl [Hc]
    · iexact Hc
    iexact Hc2
  isplitr
  · ipureintro; exact hp
  iframe Ho Hd Hp Hr Hc Hu

end rows

section bk
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **`bootstrapWALFromSnapshot.wp_tornLentG`'s backend part** at the record `bp`, at the first start's empty
contents (`walFresh`): the configuration's flags, the bootstrapped backend's record and snapshot, its metadata
backend with the commit's view, and the consistent index with its raft term. What the data side's frame after the
directory probe gives (`walTornDataBridge.law`). -/
def walTornBk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) : IProp GF :=
  iprop(∃ (bdq : DFrac) (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (E : CoPset)
      (View : MetaCI → IProp GF) (RT BL : IProp GF) (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF)
      (rt : w64),
    ⌜cfg.ForceNewCluster' = false ∧ cfg.UnsafeNoFsync' = false ∧
      bb.ci' = interface.mkOk (go.GoType.PointerType consistentIndex.ty) #ci⌝ ∗
    bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ isMetaBackend bb.be' E View RT BL ∗ RT ∗
    □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜uint.nat m.1 ≤ uint.nat EtcdGrove.walFresh.hs.Commit'⌝ ∗
      (View m ={E,⊤}=∗ True)) ∗
    isCI ci γ P ∗ ciRaftTerm γ rt ∗
    □ (∀ k : w64, ∀ t : w64, P k t rt -∗ P k t (rtMax rt EtcdGrove.walFresh.hs.Term')))

end bk

end Robust
end EtcdGrove
end Perennial
