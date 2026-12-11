/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3; branch `robust-scaffold-first/2026-12-09`, not for landing).** The pieces of `I_comp`'s
first start (`CompLaws.lean`'s `I_comp_first`, (2) boot's `.fresh` arm `I_comp_boot_fresh`) that do not depend on the
open design points (`SCAFFOLD.md`, "I_comp", H7-first):
- `compWalNone_of_freshA`: a fresh WAL area (`walAreaFreshA`, the start's `memberAreasFresh0`) is the WAL component at
  rest at `.none` (`walRepC`), the area's invariants `walAreaInv` (`compDiskF`'s), the area's exclusive rows
  (`walAreaFreshAK`) and its crash token;
- `compGeo_intro`: the geometry G1-G5 from the start's facts (G5 from the data directory's `DirFits`);
- `compDataIdle_fresh`: an empty data directory, wholly claimed, is the data component at rest for a fresh member at
  the empty abstract state (`dataIdleFresh`'s first arm);
- `compLife_alloc`: the lifecycles' names allocated at a first start (the WAL's `walFresh` at `.none`, both halves;
  the data's `dataFresh` at `.absent`, the member's half), the data carry at the empty abstract state.

Defs tier: lemmas only (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayoutFits
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WalAreas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberSplit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDirLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberBootNM

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walBootF CoupleCtx walUnbornG_alloc walNoPendG_alloc walRepR walHdlP walStoreN walStore WalAbs DataAbs DataN DataCl WalFresh DbFresh phaseOk freshTie walRepC dataFresh
  dataIdle dataIdleFresh dataCarry dataKBLeft)

/-! ## The WAL area at a first start -/

section wal
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A fresh WAL area is the WAL component at rest at `.none`** (`walRepC`'s first arm, at the area's absent
directory: no WAL, `o = none`), with the area's persistent invariants `walAreaInv` (out of `walAreaOk`), and gives back
the area's exclusive rows (`walAreaFreshAK`: the root's claims, the reservation, the call permission, the lock's
unlocked token) and its crash token, which `wal.Create.specSrv` takes. -/
theorem compWalNone_of_freshA (a : WalA GF) (dir : GoString) :
    walAreaFreshA a dir ⊢
      walRepC a .none ∗ Perennial.EtcdGrove.Robust.walAreaInv a ∗ walAreaFreshAK a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  icases (walAreaFreshA_iffK a dir).1 $$ Ha with ⟨Hk, Ht, Hab⟩
  ihave #Hok : WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r $$ [Hk]
  · iunfold walAreaFreshAK at Hk
    icases Hk with ⟨-, #Hok, -⟩
    iexact Hok
  ihave #Hdd : WalFs.dirDurable a.r $$ [Hk]
  · iunfold walAreaFreshAK at Hk
    icases Hk with ⟨-, -, #Hdd, -⟩
    iexact Hdd
  isplitl [Hab]
  · simp only [walRepC]
    iunfold WalFs.walAbsent at Hab
    iunfold WalFs.walDirIs at Hab
    icases Hab with ⟨%M, %I, Ho, Hi, %hle⟩
    iexists WalFs.incOf I a.dir, (none : Option WalDur)
    isplitl [Ho Hi]
    · iunfold WalFs.walDirIsI
      iexists M, I
      iframe Ho Hi
      ipureintro; exact ⟨hle, rfl⟩
    isplitr
    · ipureintro; intro d hd; cases hd
    ileft; ipureintro; rfl
  isplitr
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh, -⟩
    iframe Hwi Hsh Hdd
  iframe Hk Ht

/-- (#92 H7-gnm, 2026-12-09) **`walRepCF` in `walBootF`'s form**: a blank WAL named durably (`walRepCF`'s clean arm
at `walNamed`, or area D's files, which hold `walNamed`) is the minted arm (`walRestAt` with its `walNamed`); every other
form is `walRepC`, with the backend at a phase `.none` admits when the WAL is blank. (#92 tornwin, 2026-12-10;
ledger "#92 tornwin") At `.none`, also the unnamed WAL a crash in `wal.Discard`'s window leaves (`walNoneU`), which
`walBootF` does not take: the boot over it is `I_comp_boot_fresh`'s (stage 2). -/
theorem walRepCF_boot (C : CoupleCtx) (KBn KBs : IProp GF) (b : DbFresh) (a : WalA GF) (w : WalAbs) :
    walRepCF C KBn KBs b a w ⊢
      (⌜∃ md c H m, w = .made md (c :: H) m⌝ ∨ Perennial.EtcdGrove.Robust.walPreOk a) ∗
      ((⌜∃ md, w = .made md [] 0⌝ ∗
          (∃ i : Nat, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walNamed a.dir i) ∗
            Perennial.EtcdGrove.Robust.walRestAt a i w) ∗ KBs) ∨
      ((((walRepC a w ∗ ⌜(∃ md, w = .made md [] 0) → phaseOk C .none b⌝) ∨
          (∃ i : Nat, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walNamed a.dir i) ∗
            Perennial.EtcdGrove.Robust.walRestAt a i w ∗ ⌜∃ md, w = .made md [] 0⌝)) ∨
          (⌜w = .none⌝ ∗ Perennial.EtcdGrove.Robust.walNoneU a)) ∗
        ⌜(∃ md, w = .made md [] 0) → phaseOk C .none b⌝ ∗
        (⌜∃ md c H m, w = .made md (c :: H) m⌝ ∨ KBn))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRepCF]
    iintro ⟨Hc, HKn, #Hpo⟩
    isplitr; · iright; iexact Hpo
    iright
    isplitl [Hc]
    · icases Perennial.EtcdGrove.Robust.walNoneT_split a $$ Hc with (Hc | Hc)
      · ileft
        ileft
        iframe Hc
        ipureintro
        rintro ⟨md, h⟩
        cases h
      · iright
        iframe Hc
    isplitr
    · ipureintro; rintro ⟨md, h⟩; cases h
    iright; iexact HKn
  · simp only [walRepCF]
    iintro ⟨%hm, #Hpo, Hc⟩
    isplitr; · iright; iexact Hpo
    icases Hc with (⟨%i, %d, Hd, #Hcl, %hd, (⟨#Hn, HK⟩ | ⟨%hp, HKn⟩)⟩ | ⟨%i, %σ, %id, %cid, Hk, %hmd, HK, #Hpl⟩)
    · ihave Hr : iprop(Perennial.EtcdGrove.Robust.walRestAt a i (.made md [] m)) $$ [Hd]
      · simp only [Perennial.EtcdGrove.Robust.walRestAt, Perennial.EtcdGrove.Robust.walNilAt]
        isplitr
        · ipureintro; exact hm
        ileft
        iexists d
        iframe Hd Hcl
        ipureintro; exact hd
      unfold walKBU
      icases HK with (HKs | ⟨%hp, HKn⟩)
      · ileft
        isplitr [Hr HKs]
        · ipureintro; subst hm; exact ⟨md, rfl⟩
        iframe HKs
        iexists i
        iframe Hn Hr
      · iright
        isplitl [Hr]
        · ileft
          iright
          iexists i
          iframe Hn Hr
          ipureintro; subst hm; exact ⟨md, rfl⟩
        isplitr
        · ipureintro; intro _; exact hp
        iright; iexact HKn
    · iright
      isplitl [Hd]
      · ileft
        ileft
        isplitl [Hd]
        · simp only [walRepC]
          isplitr
          · ipureintro; exact hm
          ileft
          iexists i, d
          iframe Hd Hcl
          ipureintro; exact hd
        ipureintro; intro _; exact hp
      isplitr
      · ipureintro; intro _; exact hp
      iright; iexact HKn
    · ihave #Hn : iprop(WalFs.walNamed a.dir i) $$ [Hk]
      · unfold walFilesK
        icases Hk with ⟨%d, -, #Hn, -, -⟩
        iexact Hn
      ihave Hr : iprop(Perennial.EtcdGrove.Robust.walRestAt a i (.made md [] m)) $$ [Hk]
      · simp only [Perennial.EtcdGrove.Robust.walRestAt, Perennial.EtcdGrove.Robust.walNilAt]
        isplitr
        · ipureintro; exact hm
        iright
        iexists σ, id, cid
        iframe Hk Hpl
        ipureintro; exact hmd
      unfold walKBU
      icases HK with (HKs | ⟨%hp, HKn⟩)
      · ileft
        isplitr [Hr HKs]
        · ipureintro; subst hm; exact ⟨md, rfl⟩
        iframe HKs
        iexists i
        iframe Hn Hr
      · iright
        isplitl [Hr]
        · ileft
          iright
          iexists i
          iframe Hn Hr
          ipureintro; subst hm; exact ⟨md, rfl⟩
        isplitr
        · ipureintro; intro _; exact hp
        iright; iexact HKn
  · simp only [walRepCF]
    iintro Hc
    isplitr; · ileft; ipureintro; exact ⟨md, c, H, m, rfl⟩
    iright
    isplitl [Hc]
    · ileft
      ileft
      iframe Hc
      ipureintro
      rintro ⟨md', h⟩
      cases h
    isplitr
    · ipureintro; rintro ⟨md', h⟩; cases h
    ileft; ipureintro; exact ⟨md, c, H, m, rfl⟩

/-- **boot's `.fresh` arm, the WAL store** (H7-first, over walarm's `walBootF`): the WAL at rest at a fresh phase `k`
not pending, with the store's lifecycle half, gives the WAL store over `walRepR ∗ compWalLife` (in `walRepR`'s fresh arm,
the generation's not-born mark `walUnbornG` and its no-pending mark `walNoPendG` allocated here), its crash token, and
code's WAL witness `walRWF … w none` (its half of the abstract state and of the handle's one-shot). The area's crash
token goes into the store's fresh arm (P-C6 point 1). (W1 rev.) At the data store's window token name `γwt` (`g.γwt`,
`dataBootF`'s). (#92 H7-gnm, 2026-12-09) From `compDiskF`'s `walRepCF` (`walRepCF_boot`): a blank WAL named durably
mints the store's named mark (`walBootF`), the tie `hNoWal` reads; otherwise the backend is at a phase `.none` admits.
(S0 reshape R3) And the run's keep slot's quarter of the handle's one-shot `walHdlQ γhw` (`walBootF`'s; code's half is
in `walRWF`, the store's quarter in its fresh arm).
(#92 tornwin stage 2, 2026-12-10) It takes `walRepCF_boot`'s three disjuncts: its third (`walNoneU`, the unnamed WAL a
crash in `wal.Discard`'s window leaves) is `walRepC .none` (no WAL) or `walBootF`'s third input (`walUnnPE`, unpinned in
the store's third unpinned disjunct), `walNoneU_split`. -/
theorem compWalStore_first (C : CoupleCtx) (KBn KBs : IProp GF) (b : DbFresh) (a : WalA GF) (γwf γwt : GName)
    (E : CoPset) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k) (hnp : ∀ md, k ≠ .pending md) :
    ((⌜∃ md, w = .made md [] 0⌝ ∗
          (∃ i : Nat, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walNamed a.dir i) ∗
            Perennial.EtcdGrove.Robust.walRestAt a i w) ∗ KBs) ∨
      ((((walRepC a w ∗ ⌜(∃ md, w = .made md [] 0) → phaseOk C .none b⌝) ∨
          (∃ i : Nat, (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walNamed a.dir i) ∗
            Perennial.EtcdGrove.Robust.walRestAt a i w ∗ ⌜∃ md, w = .made md [] 0⌝)) ∨
          (⌜w = .none⌝ ∗ Perennial.EtcdGrove.Robust.walNoneU a)) ∗
        ⌜(∃ md, w = .made md [] 0) → phaseOk C .none b⌝ ∗
        (⌜∃ md c H m, w = .made md (c :: H) m⌝ ∨ KBn))) ∗
      WalFs.walCrashTok (W := a.W) ∗ Perennial.EtcdGrove.Robust.walPreOk a ∗
      Perennial.EtcdGrove.Robust.walFresh γwf (1 : Qp).half k ⊢ |={E}=>
      ∃ (γbn γpn γtw γw γk γhw γhw2 γnm γds : GName),
        walStore (L := hG.goose_localGS) walStoreN γw
          (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ compWalLife γwf γbn γpn γwt w)) (token (GF := GF) γtw) ∗
        token (GF := GF) γtw ∗ Perennial.EtcdGrove.Robust.walRWF γw γk γhw γhw2 w none ∗
        -- (hKBnone (C′)) the tie with the lineage witness: the named mark minted at this boot with the shot side,
        -- or the backend at a phase `.none` admits with the unshot witness
        ((⌜∃ md, k = .unsaved md⌝ ∗ (∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i) ∗ KBs) ∨
          (⌜(∃ md, w = .made md [] 0) → phaseOk C .none b⌝ ∗ KBn)) ∗
        Perennial.EtcdGrove.Robust.walRmNot γds ∗
        -- (S0 finding 12) the run's keep slot's half of the not-born mark (`compSWAlloc.law` takes it)
        Perennial.EtcdGrove.Robust.walUnbornH γbn ∗
        -- (S0 reshape R3) the run's keep slot's quarter of the handle's one-shot (`walBootF`'s)
        Perennial.EtcdGrove.Robust.walHdlQ γhw ∗
        -- (4(b), H1) and of the second one-shot (unshot forever at a first start)
        Perennial.EtcdGrove.Robust.walHdlQ γhw2 := by
  iintro ⟨Hc, Htk, #Hpo, Hf⟩
  imod walUnbornG_alloc (GF := GF) with ⟨%γbn, Hbn⟩
  icases compUnbornK_alloc γbn k hnp $$ Hbn with ⟨Hbn, Hsl⟩
  imod walNoPendG_alloc (GF := GF) with ⟨%γpn, Hpn⟩
  imod token_alloc (GF := GF) with ⟨%γtw, Htw⟩
  icases Hc with (⟨%hw, Hc, HKs⟩ | ⟨Hc, %hP, HKn⟩)
  · -- the named blank WAL with the shot side: `walBootF` at `P := False` mints the mark
    obtain ⟨md, rfl⟩ := hw
    imod walBootF a (compWalLife γwf γbn γpn γwt) (token (GF := GF) γtw) E _ k hk False $$ [Hc Htk Hf Hbn Hpn]
      with ⟨%γw, %γk, %γhw, %γhw2, %γnm, %γds, Hs, Hrw, Htie, Hrn, Hq, Hq2⟩
    · iframe Htk Hpo
      isplitl [Hc]
      · iright; ileft
        icases Hc with ⟨%i, #Hn, Hr⟩
        iexists i
        iframe Hn Hr
        ipureintro; exact ⟨md, rfl⟩
      unfold compWalLife
      ileft
      unfold compWalLifeU
      iexists k
      isplitr; · ipureintro; exact hk
      iframe Hf Hbn
      iapply compPendK_noPend γpn γwt k hnp $$ Hpn
    icases Htie with (%hf | Htie)
    · exact hf.elim
    imodintro
    iexists γbn, γpn, γtw, γw, γk, γhw, γhw2, γnm, γds
    iframe Hs Htw Hrw Hrn Hsl Hq Hq2
    ileft
    iframe Htie HKs
    ipureintro
    simp only [WalAbs.fresh?, Option.some.injEq] at hk
    exact ⟨md, hk.symm⟩
  · icases HKn with (%hch | HKn)
    · exfalso
      obtain ⟨md, c, H, m, rfl⟩ := hch
      cases m with
      | zero => simp only [WalAbs.fresh?, Option.some.injEq] at hk; exact hnp md hk.symm
      | succ m => simp [WalAbs.fresh?] at hk
    imod walBootF a (compWalLife γwf γbn γpn γwt) (token (GF := GF) γtw) E w k hk
      ((∃ md, w = .made md [] 0) → phaseOk C .none b) $$ [Hc Htk Hf Hbn Hpn]
      with ⟨%γw, %γk, %γhw, %γhw2, %γnm, %γds, Hs, Hrw, -, Hrn, Hq, Hq2⟩
    · iframe Htk Hpo
      isplitl [Hc]
      · icases Hc with ((Hc | Hc) | ⟨%hw0, Hc⟩)
        · ileft; iexact Hc
        · iright; ileft; iexact Hc
        · subst hw0
          icases Perennial.EtcdGrove.Robust.walNoneU_split a $$ Hc with (Hc | ⟨%i, Hc⟩)
          · ileft; iframe Hc; ipureintro; rintro ⟨md, h⟩; cases h
          · iright; iright; iframe Hc; ipureintro; rintro ⟨md, h⟩; cases h
      unfold compWalLife
      ileft
      unfold compWalLifeU
      iexists k
      isplitr; · ipureintro; exact hk
      iframe Hf Hbn
      iapply compPendK_noPend γpn γwt k hnp $$ Hpn
    imodintro
    iexists γbn, γpn, γtw, γw, γk, γhw, γhw2, γnm, γds
    iframe Hs Htw Hrw Hrn Hsl Hq Hq2
    iright
    iframe HKn
    ipureintro; exact hP

end wal

section minv
attribute [local instance] GooseGlobalGS.gooseInvGS
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **boot's `.fresh` arm, the member invariant** (H7-first): the member's two lifecycle halves at a `phaseOk` phase
not pending and the not-born protocol state allocate `memberInvR` at its not-born arm, with its crash token. (F12 T6,
F2) With the generation's backend-removed flag unshot (`walBootF`'s `walRmNot`) and the unsaved WAL's tie at it
(`compTie_first` builds it from `compWalStore_first`'s). -/
theorem compMemberInv_first (X : CompExports GF) (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF)
    (γw γd γnm γhw γds : GName)
    (E : CoPset) (k : WalFresh) (b : DbFresh) (hph : phaseOk C k b) (hnp : ∀ md, k ≠ .pending md) :
    X.walFresh γw (1 : Qp).half k ∗ X.dataFresh γd (1 : Qp).half b ∗ X.unborn ∗ X.walRmSt γds false ∗
      phaseTie X C KBn KBs γnm γhw false k b ⊢ |={E}=>
      ∃ γt : GName, memberInvR X C KBn KBs γw γd γt γnm γhw γds ∗ token (GF := GF) γt := by
  iintro ⟨Hw, Hd, Hu, Hrs, Hti⟩
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  unfold memberInvR
  imod inv_alloc memberN E iprop(
    (∃ (k : WalFresh) (b : DbFresh) (s : Bool), X.walFresh γw (1 : Qp).half k ∗ X.dataFresh γd (1 : Qp).half b ∗
        ⌜phaseOk C k b⌝ ∗ X.walRmSt γds s ∗ phaseTie X C KBn KBs γnm γhw s k b ∗ pendingCerts X γw γd k ∗ X.unborn) ∨
    (∃ md, X.walSaved γw md ∗ X.dataBorn γd ∗ KBs) ∨
    (crashed ∗ token (GF := GF) γt)) $$ [Hw Hd Hu Hrs Hti] with Hinv
  · inext; ileft
    iexists k, b, false
    iframe Hw Hd Hu Hrs Hti
    isplitr; · ipureintro; exact hph
    cases k with
    | pending md => exact absurd rfl (hnp md)
    | _ => unfold pendingCerts; iempintro
  imodintro
  iexists γt
  iframe Hinv Ht

/-- (F12 T6, F2) **The unsaved WAL's tie at the boot** (`compMemberInv_first`'s premise, the flag unshot), from
`compWalStore_first`'s: the backend at a phase `.none` admits, or the store's named mark minted at this boot. -/
theorem compTie_first (C : MemberCl) (id : w64) (c : DataN) (g : Perennial.EtcdGrove.Robust.DataG) (γrl : GName)
    (Cc : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF) (γnm γhw : GName) (w : WalAbs) (k : WalFresh)
    (b : DbFresh) (hk0 : ∀ md, k = .unsaved md → w = .made md [] 0) (hnp : ∀ md, k ≠ .pending md) :
    ((⌜∃ md, k = .unsaved md⌝ ∗ (∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark (GF := GF) γnm i) ∗ KBs) ∨
        (⌜(∃ md, w = .made md [] 0) → phaseOk Cc .none b⌝ ∗ KBn)) ⊢
      phaseTie (compX C id c g γrl) Cc KBn KBs γnm γhw false k b := by
  cases k with
  | none =>
    simp only [phaseTie]
    iintro (⟨%h, -⟩ | ⟨-, HKn⟩)
    · obtain ⟨md, h⟩ := h; cases h
    · iexact HKn
  | unsaved md =>
    show _ ⊢ iprop(((∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark (GF := GF) γnm i) ∗ ⌜false = false⌝ ∗ KBs) ∨
      ((∃ h0 : WalH GF, Perennial.EtcdGrove.Robust.walHdlS γhw h0) ∗ KBs) ∨ (⌜phaseOk Cc .none b⌝ ∗ KBn))
    iintro (⟨-, Hm, HKs⟩ | ⟨%h, HKn⟩)
    · ileft
      iframe Hm HKs
      ipureintro; rfl
    · iright; iright
      iframe HKn
      ipureintro; exact h ⟨md, hk0 md rfl⟩
  | pending md => exact absurd rfl (hnp md)

end minv

/-! ## The geometry -/

section geo
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The member's geometry from the start's facts** (G1-G5, `compGeo`): the data directory not the area's root, the
area's root a root, the WAL directory the area's `wal`, the data directory clean and absolute, and (G5) the snapshot
files' paths fit, from the data directory's `DirFits` (`dirFits_memberDataDir` at a deployment's member). -/
theorem compGeo_intro (c : DataN) (a : WalA GF) (h1 : c.dd ≠ a.r) (h2 : (a.r, a.jr) ∈ a.R)
    (h3 : WalFs.InArea a.r a.dir go!"wal") (h4 : cleanAbsPath c.dd) (h5 : Fs.DirFits c.dd)
    (h6 : a.dir = srvWalDirOf c.dd ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir) : compGeo c a :=
  ⟨h1, h2, h3, h4, fun i => snap.pathFits_snapDBPath h5 i, h6⟩

end geo

/-! ## The data directory and the lifecycles at a first start -/

section data
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **An empty data directory, wholly claimed, is the data component at rest for a fresh member** (`dataIdle … false`
at the empty abstract state `DataAbs.empty`: `dataIdleFresh`'s first arm, no `member`, at the start's whole claim on
the data directory `jd`, empty and settled). At the ambient file-extension instances (a caller holding the claim at an
area's instances `a.ext` rewrites by `a.has.sem_eq`, as `CrashImageKRFHolds.lean`'s `hext`). (D6/S1, d26b 2026-12-11)
With the snapshot map's authority, which the idle's first arm holds (the first start's slice's, `slotProtoF`'s until
then). -/
theorem compDataIdle_fresh (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (jd : Fs.Ino) (h : Fs.NamesH)
    (hR : (c.dd, jd) ∈ c.R) (hs : namesSettled jd h) (he : ∀ b, h.cur !! b = none) :
    Fs.osNames (L := Perennial.EtcdGrove.Robust.atCtxD L) jd (.except []) (DFrac.own 1) h ∗
      ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ⊢
      dataIdle L c cl false DataAbs.empty := by
  iintro ⟨Hn, Ha⟩
  unfold dataIdle
  isplitr
  · ipureintro; rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  iunfold dataIdleFresh
  iexists jd, h, false
  isplitr
  · ipureintro; exact ⟨hR, hs⟩
  isplitr
  · ipureintro; intro b hb; rw [he b] at hb; cases hb
  isplitr
  · iunfold touchLeft; ileft; ipureintro; exact he _
  ileft
  iframe Hn Ha
  ipureintro; exact ⟨he _, rfl, rfl⟩

/-- **The lifecycles at a first start** (`compDiskF`'s ghost rows): the WAL's lifecycle `walFresh` at `.none`, both
halves (the member invariant's and the WAL store's), the data's `dataFresh` at `.absent` (the member's half; the
component's half in the carry), and the carry `dataCarry … false` at the empty abstract state (the index floor at `0`,
no received image), at fresh names for the given roots, data directory and remaining data name (`γd`). -/
theorem compLife_alloc (L : GooseLocalGS GF) (cl : DataCl GF) (R : Fs.Roots) (rw dd : GoString) (γd γkb : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ cl.KBown -∗ |==> ∃ N : CompN, ⌜N.c.R = R ∧ N.c.rw = rw ∧ N.c.dd = dd ∧ N.c.γd = γd ∧ N.γkb = γkb⌝ ∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half WalFresh.none ∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half WalFresh.none ∗
      dataFresh N.c.γf (1 : Qp).half DbFresh.absent ∗ dataCarry L N.c cl false DataAbs.empty := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Ho
  imod Perennial.EtcdGrove.Robust.walFresh_alloc (GF := GF) WalFresh.none with ⟨%γwf, Hw1, Hw2⟩
  imod dghostVar_alloc (GF := GF) (some DbFresh.absent : Option DbFresh) with ⟨%γf, Hf⟩
  icases dghostVar_split γf (some DbFresh.absent : Option DbFresh) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half) $$ [Hf] with ⟨Hf1, Hf2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hf
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γix, Hix, -⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γrm, Hrm, -⟩
  imodintro
  iexists ⟨⟨R, rw, dd, γd, γf, γix, γrm⟩, γwf, γkb⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  iframe Hw1 Hw2
  isplitl [Hf1]
  · unfold dataFresh; iexact Hf1
  unfold dataCarry
  simp only [Bool.false_eq_true, ↓reduceIte]
  isplitl [Hf2 Ho]
  · isplitl [Hf2]
    · iexists DbFresh.absent
      isplitl [Hf2]
      · unfold dataFresh; iexact Hf2
      ipureintro
      exact ⟨DbFresh.absent, ⟨rfl, rfl⟩, fun _ h _ => h⟩ -- (D10 carry guard, applied by H7)
    iapply Perennial.EtcdGrove.Robust.dataKBLeft_gone cl (d := DataAbs.empty) rfl $$ Ho
  iexists 0
  isplitl [Hix Hrm]
  · unfold Perennial.EtcdGrove.Robust.dataFloorA
    iframe Hix
    iexists 0
    iframe Hrm
    ipureintro; exact Nat.zero_le _
  ipureintro; exact ⟨(fun D hD => by simp [DataAbs.empty] at hD), (fun _ => Nat.zero_le _), (fun _ => rfl)⟩

end data

/-! ## The file-extension instances of an area -/

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors}

/-- A names claim at a WAL area's file-extension instances is the claim at the program's (the same, by
`HasExt.sem_eq`; as `CrashImageKRFHolds.lean`'s `osInv_walA`). -/
theorem osNames_walA [GoGlobalContext] [G : GooseGlobalGS HasLC.hasLC GF] (a : WalA GF) (h : a.ext = Sf)
    (L : GooseLocalGS GF) (j : Fs.Ino) (hn : Fs.NamesH) :
    (letI := a.ext; letI := a.semOk; letI := a.has; Fs.osNames (L := L) j (.except []) (DFrac.own 1) hn) ⊢
      Fs.osNames (L := L) j (.except []) (DFrac.own 1) hn := by
  cases a
  simp only at h
  subst h
  exact .rfl


/-- `osAboveInv` at a WAL area's file-extension instances is the program's (P23′, for `compDiskF`). -/
theorem osAboveInv_walA [GoGlobalContext] [G : GooseGlobalGS HasLC.hasLC GF] (a : WalA GF) (h : a.ext = Sf)
    (L : GooseLocalGS GF) :
    (letI := a.ext; letI := a.semOk; letI := a.has; Fs.osAboveInv (L := L)) ⊢ Fs.osAboveInv (L := L) := by
  obtain ⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ := a
  simp only at h ⊢
  subst h
  obtain rfl : semOk = Of := Subsingleton.elim _ _
  obtain rfl : has = Hf := Subsingleton.elim _ _
  exact .rfl

/-- **The leftovers' split at boot** (H7-first; the H7 lead's ruling 2026-12-09): `compDiskF`'s last disjunct, either
way the disk was made, is the area's crash token (for the WAL store's fresh arm, `compWalStore_first`), the data
directory's path claim and call permission (for `dataBootF`; (α), 2026-12-09: or, at a crash-made disk whose
`member/snap` exists, the durable spine in its place), both at the program's file-extension instances (the
area's are the program's, `HasExt.sem_eq`), and the WAL area's leftovers `compLeftAK` (for the custody,
`memBootFK.law`). -/
theorem compLeft_split [GoGlobalContext] [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (a : WalA GF) (h : a.ext = Sf) (dd : GoString) :
    compFirstRows a dd ∨ compLeftRows a dd ⊢
      WalFs.walCrashTok (W := a.W) ∗
      (∃ jd : Fs.Ino, Fs.osPathS a.R dd (DFrac.own 1) jd ∗
        (Fs.osCallPerm (Fs.callKey a.R dd) 1 ∨ ∃ js : Fs.Ino, osSpineDur jd [go!"member", go!"snap"] js)) ∗
      compLeftAK a dd := by
  cases a
  simp only at h
  subst h
  unfold compFirstRows compLeftRows compLeftAK
  iintro (⟨Hak, Ht, %jd, Hp, Hc⟩ | ⟨Ht, Hak, Hd⟩)
  · iframe Ht
    isplitl [Hp Hc]
    · iexists jd; iframe Hp; ileft; iexact Hc
    ileft; iexact Hak
  · iframe Ht Hd Hak

end bridge

/-! ## (1) first -/

section first

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

open etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- **The machine's fresh areas from its file start resources** (`MemberFirstShare.lean`'s `walAreas_upd`, copied: that
module is a linking one, which this defs module cannot import). -/
theorem compWalAreas_upd [GoGlobalContext] [go.BasicIntoValInj] {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (hPre : AbsDiskGpreS GF)
    (hsat : Fs.FsStepSat (Fs.NoIoErr allIo)) (hsatL : Fs.FsStepSat (Fs.NoMapLockErr allIo))
    (hsatM : Fs.FsStepSat (Fs.NoFileMax allIo))
    (st : Fs.OsState) (hfs : Fs.FsInit st)
    (Ds : List GoString) (hDs : Ds.Nodup) (hW : etcdWalAreasInit st Ds)
    (hF : ∀ d ∈ Ds, Fs.DirFits (srvWalDirOf d))
    (hrb : ReceiptBoundLe GF (2 ^ 62)) :
    ⊢ Fs.osInv (L := hG.goose_localGS) -∗
      Fs.osShared (L := hG.goose_localGS) st.fs.roots (st.fs.treeDur, []) ={⊤}=∗
      [∗list] d ∈ Ds, memberAreasFresh0 (GF := GF) d := by
  have hR : Fs.RootsOk st.fs.roots := hfs.2.2.2.1
  have htw : Fs.TreeWf st.fs.roots st.fs.treeDur := hfs.2.2.2.2.1
  iintro #Hinv Ht
  unfold Fs.osShared
  icases Ht with ⟨#Hsh, #Hab, Hperms, #-, Hall⟩
  unfold Fs.osCallPerms
  have hmemJ : ∀ j : Fs.Ino, (∃ r, (r, j) ∈ st.fs.roots) →
      j ∈ (GMap.toList (Fs.Hist.now (st.fs.treeDur, []))).map (·.1) := by
    rintro j ⟨r, hrj⟩
    have hj : j ∈ st.fs.treeDur := htw.1 j (Fs.Reach.root _ _ hrj)
    cases hl : st.fs.treeDur !! j with
    | none => have := (GMap.mem_iff _ _).1 hj; rw [hl] at this; cases this
    | some x => exact List.mem_map.2 ⟨(j, x), (GMap.mem_toList _ _ _).2 hl, rfl⟩
  have hmemM : ∀ r j, (r, j) ∈ st.fs.roots → GMap.delete [] (Fs.permMap st.fs.roots) !! r = some () := by
    intro r j hrj
    have hne : ([] : GoString) ≠ r := by
      obtain ⟨cs, hcs, -, hrc⟩ := (hR.2.2 _ hrj).1
      intro h0
      rw [← h0] at hrc
      cases cs with
      | nil => exact hcs rfl
      | cons c cs => simp [joinPath] at hrc
    rw [GMap.lookup_delete_ne _ hne]
    exact Fs.permMap_lookup st.fs.roots _ (.inr ⟨j, hrj⟩)
  iapply (walAreasFresh_boot hPre hsat hsatL hsatM st.fs.roots (st.fs.treeDur, []) rfl hR hrb Ds
    ((GMap.toList (Fs.Hist.now (st.fs.treeDur, []))).map (·.1)) (GMap.delete [] (Fs.permMap st.fs.roots))
    hDs (fun d hd => (hW d hd).1) hF
    (fun d hd => by
      obtain ⟨j, hrj, hsl⟩ := (hW d hd).2.1
      exact ⟨j, hrj, hmemJ j ⟨_, hrj⟩, hsl⟩)
    (fun d hd => by
      obtain ⟨j, hrj, he⟩ := (hW d hd).2.2
      exact ⟨j, hrj, hmemJ j ⟨_, hrj⟩, he⟩)
    (fun d hd => by
      obtain ⟨j, hrj, -⟩ := (hW d hd).2.1
      exact hmemM _ j hrj)
    (fun d hd => by
      obtain ⟨j, hrj, -⟩ := (hW d hd).2.2
      exact hmemM _ j hrj)) $$ Hinv Hsh Hab Hall Hperms

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The first start's WAL area is the member's** (gap 3, the H7 lead's ruling 2026-12-09: a law on `P`, on the M5
list beside its crash twin `compWalA_crash.law`): an area whose root is a root and whose WAL directory is the
configuration's (`memberAreasFresh0`'s, at the start) is `P.walA` at every generation. Owned by whoever instantiates
`CompP` (M5). -/
abbrev compWalA_first.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (a : WalA etcdDistGF), (a.r, a.jr) ∈ a.R → a.dir = srvWalDirOf cfg.DataDir' →
    P.walA L a

include lctx in
set_option maxHeartbeats 1600000 in
/-- **(1) first at `I_comp`** (`memberFirst_of_share_law_holds`'s route, P3): the start's share and the machine's file
start give the components at rest at `.fresh` (`compDiskF`, its first-not-yet-booted arm with the area's exclusive rows,
gap 2) and the first start's protocol state (`slotProtoF`), at a well-formed deployment with auth off and a receipt
bound up to `etcdSteps` (gap 4: A′'s `Hd`, `Hcls.1`, `Hrb`), over `compWalA_first.law`. -/
theorem I_comp_first_X (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (Hd : d.WellFormed) (Hauth : d.cfg.auth = false) (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (hWA : compWalA_first.law (memberCfgD d i) P) :
    MemberDiskI.first.law (I_comp (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P) c d boot i := by
  intro L m σ hL hm Hσ
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  have hrb : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨by unfold etcdSteps at Hrb; omega⟩
  obtain ⟨-, -, -, -, hnames⟩ := Hd.members
  have hnl : m.name.length ≤ 200 := by
    have := hnames m (List.mem_of_getElem? hm); unfold typed.maxNameLen at this; exact this
  have hgetD : d.members.getD i ⟨go!"", go!"", go!""⟩ = m := by
    rw [List.getD_eq_getElem?_getD, hm]; rfl
  have hidmem : d.ids.getD i (W64 0) ∈ d.ids := by
    rw [ids_getD d i m hm]; exact List.mem_of_getElem? (ids_getElem? d i m hm)
  obtain ⟨Hpfxnd, -, -⟩ := idPfxsOf_ok d.ids Hd.idsLow.1 Hd.idsLow.2
  have Hx : xsOf d.ids c.idx (idPfxOf (W16 (uint.Z (d.ids.getD i (W64 0))))) =
      (c.idx (d.ids.getD i (W64 0))).slog :=
    xsOf_at _ _ Hpfxnd _ hidmem
  have hdd : (memberCfgD d i).DataDir' = memberDataDir m.name := by simp only [memberCfgD, memberDirCfg, hgetD]
  unfold memberShareD memberPcRD memberPcR memberGenR memberDistFacts
  rw [Hauth]
  iintro Hshare Hfs Hgs
  icases Hshare with ⟨%cret, %-, #Hcf, #Hpeers, Hslice, #Haddr, -⟩
  unfold Net.fsStartResG
  icases Hfs with ⟨#Hos, -, Htree⟩
  imod (compWalAreas_upd (hG := hG) ⟨etcdDistGF_allG⟩ etcdFsExts_sat etcdFsExts_satL etcdFsExts_satM
    (extLocal Fs.fsExt σ.world) Hσ.1 [memberDataDir m.name] (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    Hσ.2 (fun dd hdd => by
      rw [List.mem_singleton.1 hdd]
      exact dirFits_srvWalDirOf_memberDataDir m.name hnl) hrb) $$ Hos Htree with Hareas
  icases BigSepL.bigSepL_cons.1 $$ Hareas with ⟨Hwa, -⟩
  iunfold memberAreasFresh0 at Hwa
  icases Hwa with ⟨%a, %hrR, Hfa, #Hpn, %jd, %hn, %hp, Hdd⟩
  obtain ⟨hdR, hrne, hca, -, he, hs⟩ := hp
  icases walAreaFreshA_facts a _ $$ Hfa with ⟨%hfa, Hfa⟩
  obtain ⟨hdir, hin, hrcl, hsio⟩ := hfa
  icases compWalNone_of_freshA a _ $$ Hfa with ⟨Hrc, #Hai, Hak, Htok⟩
  have hext : a.ext = etcdFsSemStall := a.has.sem_eq.symm.trans etcdNetExts_hasFs.sem_eq
  icases Hdd with ⟨-, -, #Hab, Hpath, Hcp, Hnm⟩
  ihave Hnm := osNames_walA a hext _ jd hn $$ Hnm
  ihave #Hab := osAboveInv_walA a hext _ $$ Hab
  -- the slice
  simp only [memberClD, memberClOf, memberIdD, clusterFactsOf, memberSliceOf]
  iunfold etcdstart.memberSlice at Hslice
  icases Hslice with ⟨⟨Hp, Hkf, ⟨#Hnbg, Hrs, Hv⟩, %γd, %hγd, Hsd⟩, Hw, ⟨Hst, Hcok, Hrev, Hreg⟩, Ht⟩
  -- the lifecycles
  -- (hKBnone (C′)) the data client's lineage, allocated once, with its unshot `wal.Create` witness
  imod P.cl.KBalloc with ⟨%γkb, Hkn, Hko⟩
  imod (compLife_alloc (atCtx ⟨fl, lctx, nh, gs, th, cr⟩) (P.cl.at γkb) a.R a.r (memberDataDir m.name) γd γkb) $$ Hko
    with ⟨%N, %hN, Hw1, Hw2, Hdf, Hdc⟩
  obtain ⟨hNR, hNrw, hNdd, hNγd, hNkb⟩ := hN
  subst hNkb
  ihave Hdi := compDataIdle_fresh (atCtx ⟨fl, lctx, nh, gs, th, cr⟩) N.c (P.cl.at N.γkb) jd hn (by rw [hNR, hNdd]; exact hdR) hs
    he $$ [Hnm Hsd]
  · iframe Hnm; rw [hNγd]; iexact Hsd
  imodintro
  isplitr []
  · isplitr [Hgs]
    · isplitl []
      · iexact Hcf
      iexists c.reg (d.ids.getD i (W64 0)), Perennial.EtcdGrove.Robust.MemberDur.fresh
      simp only [compDisk, compProto]
      isplitl [Hrc Hkn Hak Htok Hpath Hcp Hw1 Hw2 Hdf Hdc Hdi Hp Hkf Hw Hst Hcok Hrev Ht]
      · iunfold compDiskF
        iexists N, a, WalAbs.none, DataAbs.empty, WalFresh.none, DbFresh.absent
        isplitr
        · ipureintro
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hNdd, hdd]
          · exact hWA _ a hrR (by rw [hdd]; exact hdir)
          · exact hNR
          · exact compGeo_intro N.c a (by rw [hNdd]; exact hrne) hrR hin (by rw [hNdd]; exact hca)
              (by rw [hNdd]; exact dirFits_memberDataDir m.name hnl) ⟨by rw [hNdd]; exact hdir, hrcl, hsio⟩
          · -- (#92 item 4, gap 1) the snapshot map's name
            rw [hNγd]; exact hγd
          · -- (gap 5) the data directory is not its WAL root (the area's)
            rw [hNrw, hNdd]; exact hrne
          · rfl
          · rfl
          · intro md h; cases h
          · simp [phaseOk]
          · -- (gap 2) nothing at rest, the stage absent
            exact ⟨rfl, rfl⟩
        ihave Hrc := walRepCF_none P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) DbFresh.absent a $$ [Hrc Hkn]
        · iframe Hrc Hkn
          unfold Perennial.EtcdGrove.Robust.walPreOk; iright; iexact Hpn
        iframe Hrc Hai Hos Hab Hw1 Hw2 Hdi Hdc Hdf
        isplitl [Hp Hkf Hw Hst Hcok Hrev Ht]
        · iunfold compRestF
          iexists 0, xsOf d.ids c.idx (idPfxOf (W16 (uint.Z (d.ids.getD i (W64 0))))),
            c.idx (d.ids.getD i (W64 0)), c.cok (d.ids.getD i (W64 0)), c.rev (d.ids.getD i (W64 0))
          isplitr
          · ipureintro; exact Hx
          iframe Hp Hkf Hnbg Hw Hst Hcok Hrev
          ileft; iexact Ht
        ileft
        iunfold compFirstRows
        rw [hNdd]
        iframe Hak Htok
        iexists jd
        iframe Hpath Hcp
      · iunfold compProtoF
        iframe Hrs Hv Hreg
    · iexact Hgs
  · iframe Hpeers Haddr Hnbg


/-- **boot's `.fresh` arm, code's rows** (H7-first; `slot_boot`'s `.fresh` arm's `memberBoot_of_sliceK` step): the
first start's non-area rows `compRestF` and its protocol state `slotProtoF` (the registry at `γm`) give `compCode`'s rows
`srvRaftLogInv`, `srvReqIds`, `kvMember` at request names `ρ` that agree with the cluster's, raft's names the member's
at the registry `γm`, auth off; and give back the protocol state with the node's boot token (`memberBoot` frames them
through: P-C6 point 2 keeps `raftState init` and the snapshot map for `memberInvR`'s not-born arm, the vacancy and the
registry for the custody). -/
theorem compCodeRows_first (C : MemberCl) (id : w64) (Hcok : memberClOk C) (γmv : mvcc.api.MvccName)
    (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ bootMarshal (GF := etcdDistGF) C.ps C.ctxs C.bl -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      compRestF C id -∗ compProtoF C id γm ={⊤ \ ↑memberRobustN}=∗
      ∃ (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF),
        ⌜memberNmOk C.γk ρ ∧ ρ.rd.raft = ⟨{ C.γ with reg := γm }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
        srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀ ∗
        nodeBoot C.γ.cl srvClusterN C.γ.vs C.ctxs id ∗ compProtoF C id γm ∗
        -- (#92 item 4) the keep's ids row `compIdsK`'s not-born arm: the prefix's facts and the node's boot fact
        ⌜idPfxOk (idPfxOf (W16 (uint.Z id)))⌝ ∗ idPfxInv C.gen (idPfxOf (W16 (uint.Z id))) ∗
        nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl) := by
  have Hcok0 := Hcok
  have ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau⟩ := Hcok
  letI hG : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hm #Hcf Hr Hp
  iunfold compRestF at Hr
  icases Hr with ⟨%n, %x, %γs, %cok, %rev, %Hx, ⟨Hkey, Hkf, #Hnbg⟩, Hwt, ⟨Hst, Hcok', Hrev'⟩, Ht⟩
  iunfold compProtoF at Hp
  icases Hp with ⟨Hrs, Hv, Hreg⟩
  -- (S1, d26b 2026-12-11) `memberBoot_of_sliceK`'s steps, at the boot without the snapshot map (`memberBootNM_ofK`)
  ihave #Hcfc : iprop(etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen) $$ []
  · iexact Hcf
  iunfold etcdstart.clusterFacts at Hcfc
  icases Hcfc with ⟨#Hsrl0, #Hcl0, #H00, #Hpm0, #Hrc0, #Hkv0, -⟩
  imod (etcdstart.idPfxInv_of_tokOrInv C.gen (idPfxOf (W16 (uint.Z id))) (⊤ \ ↑memberRobustN)) $$ Ht with #Hpi0
  letI := srvAnyStor (GF := etcdDistGF)
  ihave Hnb0 : nodeBoot C.γ.cl srvClusterN C.ps C.ctxs id $$ []
  · iapply (nodeBoot_of_G C.γ.cl srvClusterN C.ps C.ctxs id C.bl)
    iframe Hnbg Hm
  imod (etcdstart.memberBootNM_ofK C.γ C.ps C.ctxs γm C.issued C.cnt C.wn C.fs C.gen C.γk
      (fun _ => srvFloorFacts (GF := etcdDistGF) γs.slog) id γmv γs cok rev x Hx hiss hwn hfs hgen hc0 hch hlog hcau
      hvs .none lease.runCfg_none hklg (fun h => nomatch h) hpo rfl hns n)
      $$ Hsrl0 Hcl0 H00 Hpm0 Hrc0 Hkv0 [Hkey Hkf Hnb0 Hrs Hv] Hwt Hreg Hst Hcok' Hrev' Hpi0 with ⟨%ρ, %Hρ, Hmb⟩
  · iframe Hkey Hkf Hnb0 Hrs Hv
  have Hkc : memberNmOk C.γk ρ := Hρ.2.2.2.2.2
  iunfold etcdstart.memberBootNM at Hmb
  icases Hmb with ⟨%Hρb, %-, ⟨Hnb, Hrs, Hv⟩, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
    Hids, Hwtok, Hidx, Hcokm, Hrev, Hnk, Hlw, #Hkvinv, Hreg⟩
  obtain ⟨hraft, hc0', hch', hlog', hpfx, -, hNx, -, hrau⟩ := Hρb
  imod (idKeyFact_pfxOk _ _ _ _ _ _ _ _ (⊤ \ ↑memberRobustN) idClusterN_sub_robustMask)
    $$ Hidc Hidk with %Hpok
  imodintro
  iexists ρ, env₀ γmv γs rev (srvApi.kvNx ρ.rd)
  isplitr
  · ipureintro; exact ⟨Hkc, hraft, hrau⟩
  isplitr
  · iexact Hsrl
  isplitl [Hids Hwtok]
  · iapply (srvReqIds_intro ρ _ id hpfx)
    isplitr
    · iexact Hidc
    isplitr
    · iexact Hpfxi
    isplitr
    · iexact Hidk
    isplitr
    · iexact HNZ0
    isplitl [Hids]
    · iexact Hids
    isplitl [Hwtok]
    · iexact Hwtok
    isplitr
    · iexact Hpmint
    iexact Hrdctx
  isplitl [Hidx Hcokm Hrev Hnk Hlw]
  · iapply (MemberDir.kvMember_intro ρ _ hc0' hch' hlog' hNx)
    isplitr
    · (try simp only [kvInvM_false])
      iexact Hkvinv
    isplitl [Hidx]
    · iexact Hidx
    isplitl [Hcokm]
    · iexact Hcokm
    isplitl [Hrev]
    · iexact Hrev
    isplitl [Hnk]
    · iexact Hnk
    iexact Hlw
  isplitl [Hnb]
  · iexact Hnb
  isplitl [Hrs Hv Hreg]
  · iunfold compProtoF
    iframe Hrs Hv
    iExactEq Hreg; rfl
  isplitr
  · ipureintro
    rw [← hpfx]; exact Hpok
  isplitr
  · rw [show C.gen = ρ.ids.gen from (Hkc.2.trans Hcok0.2.2.2.1).symm, ← hpfx]
    iexact Hpfxi
  iexact Hnbg

end first

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
