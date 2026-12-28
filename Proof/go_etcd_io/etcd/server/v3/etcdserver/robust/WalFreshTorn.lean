/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component; H7-discard2 task 3, 2026-12-09).** The fresh store's torn WAL, lent:
WT-1's `haveWAL` path (`Unsaved`'s `(false, nil)` at a blank `.made` WAL, so at an incarnation `i` recorded torn,
`walTornI`) runs `IsDirWriteable` and `bootstrapWALFromSnapshot` on the WAL the store's content holds. Their lent
forms (`wp_proofTornLentG`, `wal.ValidSnapshotEntries.tornLawF.law`) take rows lent at a namespace (`srvFilesLent`); here
the store lends them:

- `walTWt`/`walTRows`/`walTRowsP`: code's witness at the probed value `(i, [t], true, ic)` (`ic.1 ≠ 1`), the content
  with the store's name part and the torn record, nothing persistent;
- `walPhC_tornView`, `walTRows_view`: the torn record refutes the clean arm (`walCleanI_not_torn`), so the content is
  area D's files (`walFilesKN`);
- `walTRows_unl`, `walRowUnl_mono`: the lens facts `wp_proofTornLentG` and `tornLawF` take;
- `walStoreLentF`: the store at `walStoreN` lends the rows (`srvFilesLent`);
- `walTornAU`, `walDirWritableAU`: `IsDirWriteable` over the store's update (`bootstrapWalDirWriteable.wp_filesLent`'s
  proof, its update given, since area D's history is blank and `walRowAt` asks for one that is not);
- `walAreaFreshAK_split`: the fresh area's pieces as the lent forms' `walFilesH ∗ walAreaHeld a 1`, and back;
- `walTornBk`: `wp_proofTornLentG`'s backend part at the first start's empty contents (`walFresh`).

Defs tier: definitions and lemmas only.
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshDiscard
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartBoot
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TouchLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbeLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalNoSaveCrash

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
def walTWt (γw γk γhw : GName) (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64) (_o : WalPh) : IProp GF :=
  iprop(ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗
    ghostVar γk (1 : Qp).half.half (i, [t], true, ic))

/-- **The torn probe's rows**: the store's content and name part at the probed value, and the torn record. -/
def walTRows (a : WalA GF) (γnm γds : GName) (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64) (_o : WalPh) :
    IProp GF :=
  iprop(walPhC a (i, [t], true, ic) w ∗ walNmC a γnm γds (i, [t], true, ic) w ∗
    WalFs.walTornI (W := a.W) a.dir i)

/-- **The torn probe's persistent rows**: none. -/
def walTRowsP (_o : WalPh) : IProp GF := iprop(⌜True⌝)

/-- (data2-torn × tornwin stage 2, (A); E #92 7590120115) **The torn probe's two arms**, at `ic.1 ≠ 1`: area D's blank
`.made md [] 0`, or the unnamed WAL at `.none` that tornwin's `(2, 0)` probe holds, its ids in the probe's op
(`.drop ⟨id, cid, 0⟩`, tornwin's (A1) option 1, d4 #92 7590348098). -/
abbrev walTArm (w : WalAbs) (t : WalOp) (ic : w64 × w64) : Prop :=
  ic.1 ≠ W64 1 ∧ ((∃ md, w = .made md [] 0) ∨
    (w = .none ∧ ic = (W64 2, W64 0) ∧ ∃ id cid : w64, t = .drop ⟨id, cid, W64 0⟩))

/-- **The ids the torn probe's WAL is pinned at**: area D's metadata (`md = walMetaEnc id cid`), or the `(2, 0)`
probe's op. -/
abbrev walTIds (w : WalAbs) (t : WalOp) (id cid : w64) : Prop :=
  (∃ md, w = .made md [] 0 ∧ md = walMetaEnc id cid) ∨ (w = .none ∧ t = .drop ⟨id, cid, W64 0⟩)

/-- **Two pins of the same arm encode the same metadata.** -/
theorem walTIds_enc {w : WalAbs} {t : WalOp} {id cid id' cid' : w64} (h : walTIds w t id cid)
    (h' : walTIds w t id' cid') : walMetaEnc id' cid' = walMetaEnc id cid := by
  rcases h with ⟨md, hw, hm⟩ | ⟨hw, ht⟩ <;> rcases h' with ⟨md', hw', hm'⟩ | ⟨hw', ht'⟩
  · rw [hw] at hw'
    cases hw'
    exact hm'.symm.trans hm
  · rw [hw] at hw'; cases hw'
  · rw [hw] at hw'; cases hw'
  · rw [ht] at ht'
    cases ht'
    rfl

/-- **What the take-back keeps of the files**: the fields `walNoSaveD` and the name read (only `unl` may move:
`walRowUnl`, or nothing: `walRowDrop`). -/
abbrev walTKeep (d d' : WalDur) : Prop :=
  d'.named = d.named ∧ d'.H = d.H ∧ d'.metadata = d.metadata ∧ d'.sized = d.sized

/-- **At the `(2, 0)` probe the key's op records the unnamed WAL's ids** (tornwin's (A1) option 1, d4 #92
7590348098: the store's content there is `walUnnPT a i t w`, which says so), read with code's witness, the store
closed again unchanged. -/
theorem walStoreF_unnOp (a : WalA GF) (Q : WalAbs → IProp GF) [∀ w, Timeless (Q w)] (tok : IProp GF) [Timeless tok]
    (γw γk γhw γnm γds : GName) (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64)
    (hfr : ∃ k : WalFresh, w.fresh? = some k) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ Q w)) tok ∗
      ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗ ghostVar γk (1 : Qp).half.half (i, [t], true, ic) ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ |={⊤}=>
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar γw (1 : Qp).half w ∗ walHdlP γhw ∗
      ghostVar γk (1 : Qp).half.half (i, [t], true, ic) ∗
      ⌜ic = (W64 2, W64 0) → ∃ id cid : w64, t = .drop ⟨id, cid, W64 0⟩⌝ := by
  iintro ⟨#Hs, Hg, Hp, Hk, Hnc⟩
  imod walStoreF_acc a Q tok γw γk γhw γnm γds w (i, [t], true, ic) ⊤ (fun _ _ => CoPset.mem_full) hfr (by simp)
    $$ [Hs Hg Hp Hk Hnc] with ⟨Hnc, Hg, Hp, Hk, Hc, Hclose⟩
  · iframe Hs Hg Hp Hk Hnc
  by_cases h : ic = (W64 2, W64 0)
  · subst h
    simp only [walPhC]
    rw [walProbeC_true20]
    iunfold walUnnPT at Hc
    icases Hc with ⟨%id, %cid, %ht, Hc⟩
    imod Hclose $$ [Hc] with -
    · iunfold walUnnPT
      iexists id, cid
      isplitr
      · ipureintro; exact ht
      iexact Hc
    imodintro
    iframe Hnc Hg Hp Hk
    ipureintro; intro _; exact ⟨id, cid, ht⟩
  · imod Hclose $$ Hc with -
    imodintro
    iframe Hnc Hg Hp Hk
    ipureintro; intro h'; exact absurd h' h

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
  by_cases h2' : ic.1 = W64 2
  · -- (#92 tornwin stage 2) the `(2, 0)` probe holds `.none`, not this `.made` state
    rw [if_pos h2']
    simp only [walUnnPT, walUnnP]
    iintro ⟨⟨%id, %cid, -, %hw, -⟩, -⟩
    cases hw
  rw [if_neg h2']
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

/-- (Ledger 2026-12-12, 85580907bf) **A server history that wrote nothing, from the raw one.** -/
theorem srvHist_nz_of_nzH {H : List (WalOpG WalEnt)} (h : WalFs.walNzH H = []) : walNz (walSrvHist H) = [] := by
  unfold walNz walSrvHist
  unfold WalFs.walNzH at h
  rw [List.filter_eq_nil_iff] at h ⊢
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨o2, ⟨o1, ho1, rfl⟩, rfl⟩ := ho
  have := h _ ho1
  cases o1 with
  | save hs es => simpa [walWrites, WalFs.walZeroB, hsEmptyP, WalOpG.toM, walOpMapE] using this
  | snap m al => simp [WalFs.walZeroB] at this
  | drop hs => simp [WalFs.walZeroB] at this

/-- **A history that wrote nothing folds every prefix to the fresh contents.** -/
theorem walFold_zero : ∀ (Z : WalHist), walNz Z = [] → ∀ n, walFoldChkFrom EtcdGrove.walFresh (Z.take n) = some EtcdGrove.walFresh
  | [], _, n => by simp [walFoldChkFrom]
  | o :: Z, hz, n => by
    unfold walNz at hz
    rw [List.filter_eq_nil_iff] at hz
    obtain ⟨hs, rfl, he⟩ := walWrites_false (by simpa using hz o List.mem_cons_self)
    have hz' : walNz Z = [] := by
      unfold walNz; rw [List.filter_eq_nil_iff]; exact fun a ha => hz a (List.mem_cons_of_mem _ ha)
    cases n with
    | zero => simp [walFoldChkFrom]
    | succ n =>
      simp only [List.take_succ_cons, walFoldChkFrom, List.foldlM_nil, phsNext_empty _ _ he]
      exact walFold_zero Z hz' n

theorem walLive_zero : ∀ (Z : WalHist), walNz Z = [] → (walLive Z).filter (walKeep 0) = Z ∧ ∀ c,
    (walLive Z).filter (walKeep c) = Z
  | [], _ => by simp [walLive]
  | o :: Z, hz => by
    unfold walNz at hz
    rw [List.filter_eq_nil_iff] at hz
    obtain ⟨hs, rfl, -⟩ := walWrites_false (by simpa using hz o List.mem_cons_self)
    have hz' : walNz Z = [] := by
      unfold walNz; rw [List.filter_eq_nil_iff]; exact fun a ha => hz a (List.mem_cons_of_mem _ ha)
    have ih := walLive_zero Z hz'
    exact ⟨by simp [walLive, List.filter_cons, walKeep, ih.1], fun c => by simp [walLive, List.filter_cons, walKeep, ih.2 c]⟩

/-- (Ledger 2026-12-12, 85580907bf) **A WAL that wrote nothing meets a restart's facts at `walFresh`**, at its server
history (which wrote nothing): `walFilesFactsC_noSave` at a history of `Save`s of nothing. -/
theorem walFilesFactsC_noWrite {d : WalDur} (hd : walNoWriteD d) :
    ∃ id cid : w64, walFilesFactsC id cid EtcdGrove.walFresh (walSrvHist d.H) d ∧ walNz (walSrvHist d.H) = [] ∧
      d.cut = 0 ∧ d.pur = 0 := by
  obtain ⟨hH, hc, ⟨id, cid, hm⟩, hsz, hp⟩ := hd
  have hz := srvHist_nz_of_nzH hH
  have hmem : ∀ o ∈ walSrvHist d.H, walWrites o = false := by
    unfold walNz at hz; rw [List.filter_eq_nil_iff] at hz; exact fun o ho => by simpa using hz o ho
  refine ⟨id, cid, ⟨rfl, ?_, ?_, ?_, ?_, hm, hsz, ?_, ?_⟩, hz, hc, hp⟩
  · rw [← walRead_walNz, hz]; exact walRead_nil_fresh
  · unfold walCommitLe
    rw [(walLive_zero _ hz).2]
    intro n τ' h
    rw [walFold_zero _ hz n] at h
    cases h
    simp [EtcdGrove.walFresh, StorContents.last, StorContents.commit, StorContents.b]
  · intro j hj
    obtain ⟨hs, he, hse⟩ := walWrites_false (hmem _ (List.getElem_mem hj))
    simp only [he]
    exact Or.inl hse
  · unfold walIdxLe
    refine ⟨fun hs es e ho he => ?_, fun m al ho => ?_⟩
    · obtain ⟨hs', he', -⟩ := walWrites_false (hmem _ ho)
      cases he'; cases he
    · obtain ⟨hs', he', -⟩ := walWrites_false (hmem _ ho)
      cases he'
  · intro hs es h e he
    obtain ⟨o, ho, he'⟩ := List.mem_map.mp h
    have := (List.filter_eq_nil_iff.mp hH) o ho
    cases o with
    | save hs0 es0 =>
      simp only [WalFs.walZeroB, Bool.not_eq_false', Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq,
        Bool.not_eq_true'] at this
      simp only [WalOpG.toM] at he'
      cases he'
      simp_all
    | snap m al => simp [WalOpG.toM] at he'
    | drop hs0 => simp [WalOpG.toM] at he'
  · -- a snapshot record writes (`walWrites`), and nothing in this history does
    intro m al ho
    have := hmem _ ho
    simp [walWrites] at this

/-- **The files' facts at other ids of the same metadata, at a history that wrote nothing** (its contents the empty
history's, `walRead_walNz`). -/
theorem walFilesFactsC_reid {id cid id' cid' : w64} {σ : StorContents} {Hz : WalHist} {d : WalDur}
    (h : walFilesFactsC id' cid' σ Hz d) (hz : walNz Hz = []) (he : walMetaEnc id' cid' = walMetaEnc id cid) :
    walFilesFactsC id cid EtcdGrove.walFresh Hz d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, by rw [← walRead_walNz, hz]; exact walRead_nil_fresh, h3, h4, h5, h6.trans he, h7, h8, h9⟩

/-- **The torn probe's rows hold its WAL** at `i`: its durable state, the files' facts (nothing in the server's
history, nothing cut or purged) at the ids the arm pins (`walTIds`); and the rows back at any state with those facts
that keeps what the take-back keeps (`walTKeep`). Area D's files (named), or (`(2, 0)`) the unnamed WAL with nothing
saved, of the metadata the probe's op records. -/
theorem walTRows_view (a : WalA GF) (γnm γds : GName) (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh)
    (harm : walTArm w t ic) :
    walTRows a γnm γds w i t ic o ⊢ ∃ (id cid : w64) (σ : StorContents) (Hz : WalHist) (d : WalDur),
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walDiskAtI a.dir i d ∗
        ⌜walFilesFactsC id cid σ Hz d ∧ d.cut = 0 ∧ d.pur = 0 ∧ walTIds w t id cid ∧ walNz Hz = []⌝ ∗
        (∀ d' : WalDur, WalFs.walDiskAtI a.dir i d' -∗
          ⌜walFilesFactsC id cid σ Hz d' ∧ d'.cut = 0 ∧ d'.pur = 0 ∧ walTKeep d d'⌝ -∗
          walTRows a γnm γds w i t ic o))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  obtain ⟨hic, ⟨md, rfl⟩ | ⟨rfl, rfl, id0, cid0, rfl⟩⟩ := harm
  · unfold walTRows
    iintro ⟨Hc, Hm, #Ht⟩
    icases walPhC_tornView a md i t ic hic $$ [Hc] with ⟨%σ, %id, %cid, Hk, %hmd, Hback⟩
    · isplitl [Hc]
      · iexact Hc
      iexact Ht
    unfold walFilesKN
    icases Hk with ⟨%d, %Hz, Hd, #Hn, #Hsy, %hf⟩
    iexists id, cid, σ, Hz, d
    isplitl [Hd]
    · iexact Hd
    isplitr
    · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, Or.inl ⟨md, rfl, hmd⟩, hf.2.2.2.2⟩
    iintro %d' Hd' %hf'
    isplitl [Hd' Hback]
    · iapply Hback $$ %σ %id %cid [Hd'] %hmd
      iexists d', Hz
      iframe Hd' Hn Hsy
      ipureintro; exact ⟨hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2.1.trans hf.2.2.2.1, hf.2.2.2.2⟩
    isplitl [Hm]
    · iexact Hm
    iexact Ht
  · unfold walTRows
    simp only [walPhC]
    rw [walProbeC_true20]
    iintro ⟨Hc, Hm, #Ht⟩
    iunfold walUnnPT at Hc
    icases Hc with ⟨%id1, %cid1, %ht1, Hc⟩
    cases ht1
    iunfold walUnnP at Hc
    icases Hc with ⟨%hw, Hc⟩
    iunfold walUnnAt at Hc
    icases Hc with ⟨%d, Hd, %hd⟩
    obtain ⟨hnd, hnm, hmd⟩ := hd
    obtain ⟨id', cid', hfc, hz, hc, hp⟩ := walFilesFactsC_noWrite hnd
    have hfc0 : walFilesFactsC id0 cid0 EtcdGrove.walFresh (walSrvHist d.H) d :=
      walFilesFactsC_reid hfc hz (hfc.2.2.2.2.2.1.symm.trans hmd)
    iexists id0, cid0, EtcdGrove.walFresh, walSrvHist d.H, d
    isplitl [Hd]
    · iexact Hd
    isplitr
    · ipureintro; exact ⟨hfc0, hc, hp, Or.inr ⟨rfl, rfl⟩, hz⟩
    iintro %d' Hd' %hf'
    obtain ⟨-, hc', hp', hn', hH', hm', hs'⟩ := hf'
    isplitl [Hd']
    · iunfold walUnnPT
      iexists id0, cid0
      isplitr
      · ipureintro; rfl
      iunfold walUnnP
      isplitr
      · ipureintro; exact hw
      iunfold walUnnAt
      iexists d'
      iframe Hd'
      ipureintro
      refine ⟨⟨?_, hc', ?_, ?_, hp'⟩, hn'.trans hnm, hm'.trans hmd⟩
      · rw [hH']; exact hnd.1
      · rw [hm']; exact hnd.2.2.1
      · rw [hs']; exact hnd.2.2.2.1
    isplitl [Hm]
    · iexact Hm
    iexact Ht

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

/-- **The torn probe's rows read no `unl`** (`walRowUnl`, the lens `wp_proofTornLentG` and `tornLawF` take), at the ids
the arm pins (`walTIds`) and a durable history that wrote nothing (`walNz Hz = []`: Saves of nothing, whose contents
are the empty history's). -/
theorem walTRows_unl (a : WalA GF) (γnm γds : GName) (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh)
    (id cid : w64) (harm : walTArm w t ic) (hids : walTIds w t id cid) :
    walRowUnl (walTRows a γnm γds w i t ic) a i
      (fun d => ∃ Hz, walFilesFactsC id cid EtcdGrove.walFresh Hz d ∧ walNz Hz = [] ∧ d.cut = 0 ∧ d.pur = 0) o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl
  iintro HT
  icases walTRows_view a γnm γds w i t ic o harm $$ HT with ⟨%id', %cid', %σ, %Hz, %d, Hd, %hf, Hback⟩
  obtain ⟨hfc, hc, hp, hids', hz⟩ := hf
  iexists d
  isplitl [Hd]
  · iexact Hd
  isplitr
  · ipureintro; exact ⟨Hz, walFilesFactsC_reid hfc hz (walTIds_enc hids hids'), hz, hc, hp⟩
  iintro %u Hd
  have hf' : walFilesFactsC id' cid' σ Hz { d with unl := u } ∧ ({ d with unl := u } : WalDur).cut = 0 ∧
      ({ d with unl := u } : WalDur).pur = 0 ∧ walTKeep d { d with unl := u } :=
    ⟨hfc, hc, hp, rfl, rfl, rfl, rfl⟩
  iapply Hback $$ %({ d with unl := u } : WalDur) Hd %hf'

/-- **The store lends the torn probe's rows** at `walStoreN` (`srvFilesLent`): opening it at code's witness gives the
content and name part (`walStoreF_accW`), with the torn record beside; the take-back closes it at the same value. -/
theorem walStoreLentF (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds γtw : GName)
    (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64)
    (hfr : ∃ k : WalFresh, w.fresh? = some k) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ⊢
      WalFs.walTornI (W := a.W) a.dir i -∗
      srvFilesLent walStoreN (walTWt γw γk γhw w i t ic) (walTRows a γnm γds w i t ic) walTRowsP := by
  iintro #Hs #Ht
  unfold srvFilesLent
  iintro !> %E %o %hE Hw Hnc
  iunfold walTWt at Hw
  icases Hw with ⟨Hg, Hp, Hk⟩
  imod walStoreF_accW a X (token γtw) γw γk γhw γnm γds w (i, [t], true, ic) E hE hfr (by simp)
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
  imod Hcl $$ %(i, [t], true, ic) %w %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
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
theorem walTornAU (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds γtw : GName)
    (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh) (harm : walTArm w t ic)
    (hfr : ∃ k : WalFresh, w.fresh? = some k) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ⊢
      WalFs.walTornI a.dir i -∗ walTWt γw γk γhw w i t ic o -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir i x }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir i x, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜x ≠ none⌝ ∗
          walTWt γw γk γhw w i t ic o }>) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hs #Ht Hw Hnc
  iauintro
  unfold atomic_acc
  iunfold walTWt at Hw
  icases Hw with ⟨Hg, Hp, Hk⟩
  imod walStoreF_accW a X (token γtw) γw γk γhw γnm γds w (i, [t], true, ic) WalFs.walAuMask
    walStoreN_sub_walAuMask hfr (by simp) $$ [Hs Hg Hp Hk Hnc] with ⟨Hnc, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hk Hnc
  ihave HT : walTRows a γnm γds w i t ic o $$ [Hc Hm]
  · iunfold walTRows
    isplitl [Hc]
    · iexact Hc
    isplitl [Hm]
    · iexact Hm
    iexact Ht
  icases walTRows_view a γnm γds w i t ic o harm $$ HT with ⟨%id, %cid, %σ, %Hz, %d, Hd, %hf, Hback⟩
  have hf' : walFilesFactsC id cid σ Hz d ∧ d.cut = 0 ∧ d.pur = 0 ∧ walTKeep d d :=
    ⟨hf.1, hf.2.1, hf.2.2.1, rfl, rfl, rfl, rfl⟩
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
    imod Hcl $$ %(i, [t], true, ic) %w %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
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
    imod Hcl $$ %(i, [t], true, ic) %w %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
    imodintro
    iframe Hnc
    isplitr
    · ipureintro; simp
    iunfold walTWt
    iframe Hg Hp Hk

/-- `walDirWritableAU` for any predicate of the error (p2-su-err). -/
theorem walDirWritableAUErr (E : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)]
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specErr E (GF := GF) (hG := hG))
    [go.BasicIntoValInj] (a : WalA GF) (iw : Nat) (qp : Qp) (Pw : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
          AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir iw x }> @ WalFs.walAuMask, ∅
            <{ WalFs.walDirIsI a.dir iw x, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜x ≠ none⌝ ∗
              Pw }>)) ∗
        walFilesH a ∗ walAreaHeld a qp }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #a.dir))
    {{ (err : GoInterface), RET #err; errOrNil E err ∗ Pw ∗ walFilesH a ∗ walAreaHeld a qp }} := by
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
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ Pw ∗ walFilesH a ∗ walAreaHeld a qp }} :=
  walDirWritableAUErr fmtErrorOk hW a iw qp Pw

/-- **The ids, read off the store's content** at the torn probe (area D's files, of metadata `walMetaEnc id cid`, or
the `(2, 0)` probe's op), the store closed again at the same value. -/
theorem walTornIds (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γnm γds γtw : GName)
    (w : WalAbs) (i : Nat) (t : WalOp) (ic : w64 × w64) (o : WalPh) (harm : walTArm w t ic)
    (hfr : ∃ k : WalFresh, w.fresh? = some k) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γnm γds w ∗ X w)) (token γtw) ∗
      WalFs.walTornI (W := a.W) a.dir i ∗ walTWt γw γk γhw w i t ic o ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢
      |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walTWt γw γk γhw w i t ic o ∗
        ⌜∃ id cid : w64, walTIds w t id cid⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨#Hs, #Ht, Hw, Hnc⟩
  iunfold walTWt at Hw
  icases Hw with ⟨Hg, Hp, Hk⟩
  imod walStoreF_accW a X (token γtw) γw γk γhw γnm γds w (i, [t], true, ic) ⊤
    (fun _ _ => CoPset.mem_full) hfr (by simp) $$ [Hs Hg Hp Hk Hnc] with ⟨Hnc, Hc, Hm, HX, Hcl⟩
  · iframe Hs Hg Hp Hk Hnc
  icases walTRows_view a γnm γds w i t ic o harm $$ [Hc Hm] with ⟨%id, %cid, %σ, %Hz, %d, Hd, %hf, Hback⟩
  · iunfold walTRows
    iframe Hc Hm Ht
  have hk : walFilesFactsC id cid σ Hz d ∧ d.cut = 0 ∧ d.pur = 0 ∧ walTKeep d d :=
    ⟨hf.1, hf.2.1, hf.2.2.1, rfl, rfl, rfl, rfl⟩
  ihave HT := Hback $$ %d Hd %hk
  iunfold walTRows at HT
  icases HT with ⟨Hc, Hm, -⟩
  imod Hcl $$ %(i, [t], true, ic) %w %hfr Hc Hm HX with ⟨Hg, Hp, Hk⟩
  imodintro
  iframe Hnc
  isplitl [Hg Hp Hk]
  · iunfold walTWt
    iframe Hg Hp Hk
  ipureintro; exact ⟨id, cid, hf.2.2.2.1⟩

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

/-- **`bootstrapWALFromSnapshot.wp_proofTornLentG`'s backend part** at the record `bp` (H7-data2 2026-12-09, shrunk:
ledger "`walTornBk` shrunk to what precedes the Fatal"): the bootstrapped backend's record and its snapshot, all that
`bootstrapWALFromSnapshot` reads before `openWALFromSnapshot` `Fatal`s on a torn incarnation. What the data side's
frame after the directory probe gives (`walTornDataBridge.law`), from either success arm of the backend's open. -/
def walTornBk (_cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) : IProp GF :=
  iprop(∃ (bdq : DFrac) (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC),
    bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so)

end bk

end Robust
end EtcdGrove
end Perennial
