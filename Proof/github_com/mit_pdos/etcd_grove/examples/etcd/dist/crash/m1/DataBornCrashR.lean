/- Lean-first (no Rocq counterpart).

**The born data store's pre-handover crash laws (`crashU`, `crashR`, `crashRS`)** (X04 hole #9 / Step 2 of the
`DataBorn` `DataUI` switch; I-F, I-B, I-W, I-R, I-S).

* `walLbF_freeze_zero` / `walLbF_freeze_wand`: before `Start` (`walPinPend γf` still unshot, `walBootPin γf w0` at
  `noRecord w0`), a crash allocates a fresh zero commit bound, freezes it (`rnCommitFrozen γc 0`, persistent), and
  shoots `walPinPend γf` to `(0, γc)`. Both disjuncts of `walLbF walOf γf j` then imply `j = 0`, yielding the boxed
  `WLb` wand needed by `dataStoreB`'s crash cores for any WAL `w`.
* `dataStoreB_osSharedInv`: extracts `∃ R, osSharedInv R` and `DirFits c.dd` from `dataStoreB`'s `restHB`.
* `dataStoreB_crashCoreU_q`: generalizes `dataStoreB_crashCoreU` to arbitrary `q : Qp` on `dataAbsU γd q d` (and drops
  the `skelClb` premise via `skelClb_nil`).
* `dataStoreB_crashCoreR`: post-`Create` pre-handover crash (`w' = .made md [] 0`, no `preFinU` token: `Finalize` may
  have bumped the stage to `2`), covering all four arms of `BornPh` (`rest` via `bornRest_crashU`, `ropen` via
  `bornROpen_crash`, `ren j` via `bornRen_crash`, `run` via `bornRun_crash` — never destructuring `lvlRow` directly).
  Returns `∃ d' C', skelClb C' ∗ ⌜C <+: C' ∧ (skelK c.γ.cl).armU C' (.made md [] 0) d'⌝ ∗ RestDBw … L' d'`.
* `walDataB_crashU`, `walDataB_crashR`, `walDataB_crashL`, `facadeB_crashRS_stores`: compose `WalU.walU_crashGlue` /
  `WalU.walU_lentCore` / `raftCrashPreR` with the born cores. Because `dataRepB` is timeless, the born data side needs
  0 later credits (total ≤ 2 of the facade's 4).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornCrashU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeRaft
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUMaps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (atCtxD WalAbs WalMeta walAbsCrash)
open Perennial.EtcdGrove.Skel.Model (MOk Img durOut dataAbsCrash)

/-! ## Pure arm-`U` recovery lemmas for `.made md [] 0` -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- A crash outcome `{ d' with prov := none }` from `MOk C' (dataAOf dcur) A` and `dataAbsCrash (dataAOf dcur) (dataAOf d')`
satisfies arm `U`'s pure part beside `.made md [] 0` (every durable backend is `Img C'`, every snap is `Img C' ∧ j ≤ D.ci`,
`ren = none`, `prov = none`). -/
theorem armU_of_MOk_dataAbsCrash (cl : Cluster) {C' : List LogEntry} {A : List Nat} {dcur d' : DA}
    (md : WalMeta) (hM : MOk (P := skelP) C' (dataAOf dcur) A)
    (hc : dataAbsCrash skelP (dataAOf dcur) (dataAOf d')) :
    (skelK (GF := GF) cl).armU C' (.made md [] 0) { d' with prov := none } := by
  apply (skelK_armU_iff cl C' (.made md [] 0) { d' with prov := none }).2
  obtain ⟨⟨hBdb, hBsn⟩, hci, -, -, -⟩ := hM
  have hren : d'.ren = none := by
    rcases hc with h | ⟨D, -, h⟩ | ⟨j, D, -, -, h⟩ <;>
    · have := congrArg Skel.Model.DataAbs.ren h
      simpa [dataAOf] using this
  have hsn : ∀ j D, (dataAOf { d' with prov := none }).snaps j = some D →
      (dataAOf dcur).snaps j = some D := by
    intro j D hj
    rcases hc with h | ⟨D0, -, h⟩ | ⟨k, D0, -, -, h⟩
    · have := congrArg (fun x => x.snaps j) h
      simpa [dataAOf] using (this.symm.trans hj)
    · have := congrArg (fun x => x.snaps j) h
      simpa [dataAOf] using (this.symm.trans hj)
    · have := congrArg (fun x => x.snaps j) h
      simp only [dataAOf] at hj this
      rw [this] at hj
      unfold Skel.Model.eraseSnap at hj
      by_cases e : j = k
      · simp [e] at hj
      · simp [e] at hj
        rcases hj with ⟨a, ha, rfl⟩
        simp [dataAOf, ha]
  have hdur : ∀ D, durOut skelP (dataAOf { d' with prov := none }) D → Img skelP C' D := by
    intro D hD
    have hdbD : (dataAOf { d' with prov := none }).db = (dataAOf d').db := rfl
    have hpdD : (dataAOf { d' with prov := none }).pend = (dataAOf d').pend := rfl
    rcases hc with h | ⟨D0, hp0, h⟩ | ⟨k, D0, -, hsk, h⟩
    · have hdb : (dataAOf d').db = (dataAOf dcur).db := by simpa using congrArg Skel.Model.DataAbs.db h
      have hpd : (dataAOf d').pend = none := by simpa using congrArg Skel.Model.DataAbs.pend h
      rcases hD with h1 | h1
      · apply hBdb D; left; exact hdb.symm.trans (hdbD.symm.trans h1)
      · rw [hpdD, hpd] at h1; cases h1
    · have hdb : (dataAOf d').db = some D0 := congrArg Skel.Model.DataAbs.db h
      have hpd : (dataAOf d').pend = none := congrArg Skel.Model.DataAbs.pend h
      rcases hD with h1 | h1
      · have hD0 : D0 = D := Option.some.inj (hdb.symm.trans (hdbD.symm.trans h1))
        rw [← hD0]
        exact hBdb D0 (.inr hp0)
      · rw [hpdD, hpd] at h1; cases h1
    · have hdb : (dataAOf d').db = some D0 := congrArg Skel.Model.DataAbs.db h
      have hpd : (dataAOf d').pend = none := congrArg Skel.Model.DataAbs.pend h
      rcases hD with h1 | h1
      · have hD0 : D0 = D := Option.some.inj (hdb.symm.trans (hdbD.symm.trans h1))
        rw [← hD0]
        exact hBsn k D0 hsk
      · rw [hpdD, hpd] at h1; cases h1
  refine ⟨.inr ⟨md, [], 0, rfl, Nat.le_refl 0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro _ D hD; exact hdur D hD
  · intro j D hj
    have hj' := hsn j D hj
    exact ⟨hBsn j D hj', hci j D hj'⟩
  · simpa [dataAOf] using hren
  · exact Skel.Model.WDOk_of_none (by simpa [dataAOf] using hren) (by simp [dataAOf])

/-- Arm `U` beside `.made md [] 0` from `armU C (.made md [] 0) d`, `C <+: C'`, and `Img C' (dataOf D')` (the stage-1
`bh` arm of `crashU`). -/
theorem armU_of_armU_made_img (cl : Cluster) {C C' : List LogEntry} {d : DA} {md : WalMeta} {D' : backend.Data}
    (hU : (skelK (GF := GF) cl).armU C (.made md [] 0) d) (hC' : C <+: C')
    (hID' : Img skelP C' (dataOf D')) :
    (skelK (GF := GF) cl).armU C' (.made md [] 0) { d with db := some D', pend := none, ren := none, prov := none } := by
  have hU' := (skelK_armU_iff cl C (.made md [] 0) d).1 hU
  apply (skelK_armU_iff cl C' (.made md [] 0) { d with db := some D', pend := none, ren := none, prov := none }).2
  refine ⟨.inr ⟨md, [], 0, rfl, Nat.le_refl 0, rfl⟩, ?_, ?_, rfl, ?_⟩
  · intro _ D hD
    rcases hD with h1 | h1
    · simp only [dataAOf, Option.map_some] at h1
      cases h1
      exact hID'
    · simp only [dataAOf, Option.map_none] at h1
      cases h1
  · intro j D hj
    obtain ⟨himg, hci⟩ := hU'.2.2.1 j D hj
    exact ⟨Skel.Model.Img_prefix hC' himg, hci⟩
  · exact Skel.Model.WDOk_of_none rfl rfl

/-- Arm `U` beside `.made md [] 0` from `MOk C (dataAOf d) A` and `dataCrashCU d d'` (the `rest` arm of `crashR`). -/
theorem armU_of_MOk_dataCrashCU (cl : Cluster) {C : List LogEntry} {A : List Nat} {d d' : DA}
    (md : WalMeta) (hM : MOk (P := skelP) C (dataAOf d) A) (hc : dataCrashCU d d') :
    (skelK (GF := GF) cl).armU C (.made md [] 0) d' :=
  skelK_IF_crashR (GF := GF) cl C A d d' md hM (dataCrashP_of_holds cl d d' (dataCrashCU_C hc))

end pure

/-! ## Freezing `walLbF` at zero before handover -/

section zero
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (I-S; WAL lead 88) **The floor retired at `0` beside a refuted witness**: with the floor's witness refuted
(`□ (floorNz γf -∗ False)`, the U/R cores' wand) the floor row's `□ (⌜0 < f⌝ → floorNz γf)` forces `f = 0`, so the
floor and its receipts (each at `0`, below the floor: WAL lead 89, no receipt wand) retire at any `pw`, at any bound
`WLb`, beside a data `d'` that keeps `d`'s images. -/
theorem floorRet_freezeZero (E : CoPset) (γf γrc : GName) (WLb : Nat → IProp GF) (f : Nat) (d d' : DA) (pw : Prop)
    (hrc : rcAtF γf γrc) (hs : ∀ j, d.snaps !! j ≠ none → d'.snaps !! j ≠ none) :
    □ (floorNz (GF := GF) γf -∗ False) ∗ floorAuth (GF := GF) γf f ∗
      recRowB γrc γf WLb d ⊢ |={E}=> floorRet γf d' pw := by
  iintro ⟨#Hnn, Ha, Hrow⟩
  iunfold floorAuth at Ha
  icases Ha with ⟨Ha, #Hnz⟩
  ihave %hf0 : ⌜f = 0⌝ $$ []
  · by_cases h0 : 0 < f
    · ihave #Hn := Hnz $$ %h0
      iexfalso; iapply Hnn $$ Hn
    · ipureintro; omega
  subst hf0
  ihave #Hpw : floorPw (GF := GF) γf pw $$ []
  · iunfold floorPw
    iintro !> Hn; iexfalso; iapply Hnn $$ Hn
  iapply floorRet_freezeNz E γf γrc WLb 0 d d' pw hrc (fun j hj => .inl (by omega))
    (fun j hj => ⟨.inr (.inr (hs j hj)), fun _ => .inr (hs j hj)⟩)
  iframe Ha Hrow Hpw
  iintro !> %h; exact absurd h (Nat.lt_irrefl 0)

end zero

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **Before `Start`, `walPinPend γf` + `walBootPin γf w0` (with `¬ walSyncedPos (walOf w0)`) freezes `walLbF walOf γf`
at `0`**: allocate a fresh commit bound at `0`, freeze it (`rnCommitFrozen γc 0`, persistent), and shoot `walPinPend γf`
to `(0, γc)`. Both disjuncts of `walLbF walOf γf j` then force `j = 0`. (WAL lead 88) The shot also refutes the floor's
witness `floorNz γf`: its handed arm by `walPinPend_set0`, its boot arm by `walBootPin_agree` at the unsynced `w0`. -/
theorem walLbF_freeze_zero (γf : GName) (w0 : WalAbs) (hw0 : ¬ Skel.Model.walSyncedPos (walOf w0)) :
    ⊢ walPinPend (GF := GF) γf -∗ walBootPin (GF := GF) γf w0 ==∗
      (□ ∀ j : Nat, walLbF (P := skelP) walOf γf j -∗ ⌜j = 0⌝) ∗ □ (floorNz (GF := GF) γf -∗ False) := by
  iintro Hpend #Hbp
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc, Ha, -⟩
  imod rnCommit_freeze γc 0 $$ Ha with #Hfr
  imod walPinPend_set0 γf 0 γc $$ Hpend with ⟨#Hpin, #Hnn⟩
  imodintro
  isplitl
  · iintro !> %j Hlb
    iunfold walLbF at Hlb
    icases Hlb with (⟨%κ, #Hpk, #Hrc⟩ | ⟨%w1, #Hbp1, %hw1⟩)
    · ihave %heq := walPinF_agree γf (0, γc) κ $$ Hpin Hpk
      subst heq
      ihave %hle := rnCommitFrozen_lb γc 0 j $$ Hfr Hrc
      ipureintro; omega
    · ihave %heq := walBootPin_agree γf w0 w1 $$ Hbp Hbp1
      subst heq
      ipureintro
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rfl
      · exact absurd (hw1.2 hpos) hw0
  · iintro !> Hn
    iunfold floorNz at Hn
    icases Hn with (⟨%w1, #Hb1, %hs⟩ | Hn)
    · ihave %he := walBootPin_agree γf w1 w0 $$ Hb1 Hbp
      subst he
      exact (hw0 hs).elim
    · icases Hn with (Hn | ⟨%κ, #Hp, #Hlb⟩)
      · iapply Hnn $$ Hn
      ihave %he := walPinF_agree γf (0, γc) κ $$ Hpin Hp
      subst κ
      ihave %hle := rnCommitFrozen_lb γc 0 1 $$ Hfr []
      · iExactEq Hlb; rfl
      exfalso; omega

/-- Corollary: the boxed `WLb` wand needed by `dataStoreB`'s crash cores holds for **any** WAL `w` once `walPinPend γf`
is frozen at `0`, beside the refuted floor witness (WAL lead 88). -/
theorem walLbF_freeze_wand (γf : GName) (w0 w : WalAbs) (hw0 : ¬ Skel.Model.walSyncedPos (walOf w0)) :
    ⊢ walPinPend (GF := GF) γf -∗ walBootPin (GF := GF) γf w0 ==∗
      (□ ∀ j : Nat, walLbF (P := skelP) walOf γf j -∗
        ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) ∗
      □ (floorNz (GF := GF) γf -∗ False) := by
  iintro Hpend #Hbp
  imod walLbF_freeze_zero γf w0 hw0 $$ Hpend Hbp with ⟨#Hz, #Hnn⟩
  imodintro
  isplitl
  · iintro !> %j Hlb
    ihave %h0 := Hz $$ %j Hlb
    subst h0
    ipureintro
    refine ⟨?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    cases walOf w <;> simp [Skel.Model.walDurCommitGe]
  · iexact Hnn

end freeze

/-! ## Extracting `osSharedInv` from `dataStoreB`, and the born crash cores -/

section cores
open Perennial.EtcdGrove.Robust
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The shared OS invariant and deployment facts from `dataStoreB`** (what `WalU.walU_crashGlue` and `walU_lentCore`
need of the data store's persistent handle). -/
theorem dataStoreB_osSharedInv (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) :
    dataStoreB c img eqD L g γd γf WLb ⊢
      ∃ R : Roots, osSharedInv (L := atCtxD L) R ∗ ⌜DirFits c.dd ∧ ∃ cx, theFs GF = some cx⌝ := by
  iintro #HDS
  iunfold dataStoreB at HDS
  icases HDS with ⟨-, %hp, #Hh, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrh, -⟩
  iunfold restHB at Hrh
  icases Hrh with ⟨-, -, -, %R, %M0, -, -, #Hsh, -⟩
  iexists R
  iframe Hsh
  ipureintro; exact ⟨hp.2.2, hp.2.1⟩

/-- **`dataStoreB_crashCoreU` at arbitrary fraction `q : Qp` on `dataAbsU γd q d`** (taking `skelClb c.γ.cl C` and
returning `C <+: C'` with either `dataCrashCU d d'` at stage 0 or stage 1's non-pre-`Create` `Img C' (dataOf D')`). -/
theorem dataStoreB_crashCoreU_q (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (NRw P : IProp GF)
    [∀ j, Timeless (WLb j)] [Timeless NRw]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    -- (I-S; WAL lead 89, agy-1 T3) the linear frame refuting `NRw`
    (hRef : P ∗ NRw ⊢ False)
    (q : Qp) (d : DA) (C : List LogEntry) (w w' : Robust.WalAbs)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (hw' : noRecord w') (hren : d.ren = none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      skelClb c.γ.cl C -∗ token g.γpf -∗ dataStoreB c img eqD L g γd γf (fun j => iprop(WLb j ∨ NRw)) -∗
      P -∗ dataAbsU γd q d -∗
      dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      □ (floorNz γf -∗ False) ={⊤}=∗
      P ∗ ∃ (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (dataCrashCU d d' ∨
          ∃ D D', d.db = some D ∧ ¬ bkPreImageU D ∧
            d' = { d with db := some D', pend := none, ren := none, prov := none } ∧
            Skel.Model.Img skelP C' (dataOf D'))⌝ ∗ RestDBw c img eqD w' L' d' ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(floorRet γf d' (walSyncedIn (walOf w')) ∗ floorReg c.γr c.γsd γf)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #Hwlw #Hc0 Hpf0 #HDS HP Hda Htok Hcd #Hcr #HNF
  -- (I-S; WAL lead 88, lead 89) the crashed WAL's evidence: the floor's witness is refuted
  ihave #Hpw : floorPw γf (walSyncedIn (walOf w')) $$ []
  · iunfold floorPw
    iintro !> Hn; iexfalso; iapply HNF $$ Hn
  -- (I-S; WAL lead 89, agy-1 #92 7683710385) every removal receipt refuted by `P`; the crash law at `W*`
  ihave #HrefP := rmLiveB_refute_wstar γf WLb NRw P hRef hcG hw' $$ Hwlw
  ihave #HrcL := rmCrashLaw_wstar WLb NRw hcG $$ Hwlw
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, %hpure, #Hh, #Hfi⟩
  obtain ⟨hgn, hfs, hdf⟩ := hpure
  iunfold dataTokB at Htok
  iinv Hinv with Hb Hclose
  icases Hb with (>Hrep | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Htok'
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d0, Hw, -, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, -, ⟨Htr, -⟩, Hb⟩
  -- (I-S; WAL lead 60) the registry back from the store's invariant
  imod floorInvB_takeEq L c.γr c.γsd γd γf d0 d $$ [Hfi Hcr Hw Hda] with ⟨Hfreg, %e⟩
  · iframe Hfi Hcr Hw Hda
  subst e
  ihave #Hlp0 := optLb_orFalse (fun j => iprop(WLb j ∨ NRw)) d.prov $$ Hlp
  icases optLb_noRecord_wstar WLb NRw P hRef hcG hw' d.prov $$ Hwlw Hlp0 HP with ⟨HP, %hr⟩
  icases Hcd with ⟨⟨%R, Hin⟩, Hic⟩
  ihave #Hgd : □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) $$ []
  · iintro !> %h; iexfalso; ipureintro; exact h hw'
  ihave #HA2 : □ (∀ j, ⌜j ∈ ([] : List Nat)⌝ →
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) $$ []
  · iintro !> %j %hj; cases hj
  cases ph with
  | rest v p k sp hd =>
    isimp only [bornModeB, BornPh.mode] at Hb
    imod bornRest_crashU Q L L' V' c img eqD γf g (fun j => iprop(WLb j ∨ NRw)) n v p k sp hd w' d R P hfs hdf hw' hr
      $$ Himg HrefP HP Hh Hb Hin Hic with ⟨HP, %d', ⟨%hcu, %hd'⟩, HR, ⟨%f, Ha⟩⟩
    -- (I-S; WAL lead 88) the rest arm's floor retired at `0`
    imod floorRet_freezeZero ⊤ γf g.γrc (fun j => iprop(WLb j ∨ NRw)) f d d' (walSyncedIn (walOf w')) (gnAtB_rcAtF hgn)
        (fun j hj => by rcases hd' with rfl | ⟨-, rfl⟩ <;> simpa [DA.removed] using hj) $$ [Ha Hrow] with #HFR
    · iframe HNF Ha Hrow
    imodintro
    iframe HP
    iexists d', C
    iframe Hc0 HR Hfreg HFR
    ipureintro; exact ⟨List.prefix_refl C, .inl hcu⟩
  | ropen js0 γo0 γc0 odb owner =>
    isimp only [bornModeB, BornPh.mode] at Hb
    icases dataBodyB_ropen_stage1 c eqD L γf g (fun j => iprop(WLb j ∨ NRw)) n d js0 γo0 γc0 odb owner $$ Hb with ⟨Hb, %hnot1⟩
    imod bornROpen_crashN Q L L' V' c img eqD γf g (fun j => iprop(WLb j ∨ NRw)) (fun _ => iprop(□ NRw)) w' d R C [] []
        (fun j => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)
        hfs hdf hQ (fun _ => .rfl) (gnAtB_rcAtF hgn) (.inr hw') (walSyncedIn (walOf w'))
      $$ Himg HrcL Hc0 Hcr Hgd Hh Hb Hrow HA2 Hin Hic Hpw
      with (⟨%Dl, %Dn, %D', %C', #HC', %hok, #Hpre, #HFR, HR⟩ | ⟨-, HR, ⟨%f0, Ha0⟩, Hrow0⟩)
    rotate_left
    · -- (I-S; WAL lead 88) the lost open's floor retired at `0`
      imod floorRet_freezeZero ⊤ γf g.γrc (fun j => iprop(WLb j ∨ NRw)) f0 d { d with db := none, pend := none, ren := none, prov := none }
          (walSyncedIn (walOf w')) (gnAtB_rcAtF hgn) (fun j hj => hj) $$ [Ha0 Hrow0] with #HFR
      · iframe HNF Ha0 Hrow0
      icases RestDBwN_noRecord_frame c img eqD (fun _ => iprop(□ NRw)) w' L' _ P hw' (frame_refute_pers P NRw hRef)
        $$ [HP HR] with ⟨HP, HR⟩
      · iframe HP HR
      imodintro
      iframe HP
      iexists { d with db := none, pend := none, ren := none, prov := none }, C
      iframe Hc0 HR Hfreg HFR
      ipureintro
      exact ⟨List.prefix_refl C, .inl ⟨rfl, rfl, rfl, fun D hD => by simp [DA.dbOut] at hD⟩⟩
    ihave HR := restDBRPN_w c img eqD (fun _ => iprop(□ NRw)) w' L' _ $$ HR
    icases RestDBwN_noRecord_frame c img eqD (fun _ => iprop(□ NRw)) w' L' _ P hw' (frame_refute_pers P NRw hRef)
      $$ [HP HR] with ⟨HP, HR⟩
    · iframe HP HR
    iunfold RestDBw at HR
    have hr' : ∀ j, (daRest d Dl D').prov = some j → j = 0 := by
      intro j hj; exact hr j (daRest_prov d Dl D' hj)
    ihave HR := restDBwP_unprov c img eqD (noRecord w') noWin (rmLawW w' (daRest d Dl D')) L' (daRest d Dl D') hr'
      $$ HR
    ihave #HFR := floorRet_congr γf (d := daRest d Dl D') (d' := { daRest d Dl D' with prov := none }) rfl rfl _ $$ HFR
    icases Hpre with (%hpre | #Hl1)
    · imodintro
      iframe HP
      iexists { daRest d Dl D' with prov := none }, C
      iframe Hc0
      isplitr; · ipureintro; exact ⟨List.prefix_refl C, .inl (dataCrashCU_rest d hok.2.2.2.1 hpre)⟩
      iframe Hfreg HFR
      iunfold RestDBw
      rw [rmLawW_unprov]
      iexact HR
    · ihave %hlt := preFinB_lt g.γpf g.γb _ n $$ Hpf0 Hpf [Hbit]
      · iexact Hbit
      ihave %hv := monoNatLbOwn_valid g.γb _ n 1 $$ Hbit Hl1
      have hn1 : n = 1 := by omega
      obtain ⟨D0, hdb0, hnb0⟩ := hnot1 hn1
      have hID' : Skel.Model.Img skelP C' (dataOf D') := by
        rcases hok.2.2.2.1 with rfl | rfl
        · exact hok.2.2.2.2.1
        · exact hok.2.2.2.2.2
      imodintro
      iframe HP
      iexists { daRest d Dl D' with prov := none }, C'
      iframe HC'
      isplitr
      · ipureintro
        refine ⟨hok.1, .inr ⟨D0, D', hdb0, hnb0, ?_, hID'⟩⟩
        cases d; simp [daRest]
      iframe Hfreg HFR
      iunfold RestDBw
      rw [rmLawW_unprov]
      iexact HR
  | ren j =>
    isimp only [bornModeB, BornPh.mode] at Hb
    isimp only [dataBodyB] at Hb
    icases Hb with ⟨%Dn, %Ds, %hds, -⟩
    exact absurd (hren.symm.trans hds.2.1) (by simp)
  | running x p u r logged owner mode =>
    ihave Hb : dataBodyB c eqD L γf g (fun j => iprop(WLb j ∨ NRw)) n d (.running x p u r logged owner) mode.isSome $$ [Hb]
    · cases mode
      · iExactEq Hb; rfl
      isimp only [bornModeB, BornPh.mode] at Hb
      icases Hb with ⟨-, Hb⟩; iExactEq Hb; rfl
    icases dataBodyB_running_ne1 c eqD L γf g (fun j => iprop(WLb j ∨ NRw)) n d x p u r logged owner mode.isSome $$ Hb with ⟨Hb, %hne1⟩
    isimp only [BornPh.inst] at Htr
    imod bornRun_crashN Q L L' V' c img eqD γf g (fun j => iprop(WLb j ∨ NRw)) (fun _ => iprop(□ NRw)) w' d R C [] []
        (fun j => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)
        hfs hdf hQ (fun _ => .rfl) (gnAtB_rcAtF hgn) hgn (fun _ _ => True) (fun _ _ h => absurd trivial h) x p u r logged owner hren (walSyncedIn (walOf w'))
        (fun _ _ h => absurd trivial h) P mode.isSome
      $$ Himg Hdet HrcL Hc0 Hcr Hgd Hh Hb Hrow Htr [] HA2 Hin Hic Hpw HP
      with ⟨%Dl, %Dn, %D', %C', -, %hok, #Hpre, #HFR, HR, HP⟩
    · iintro !> %γc %k %Dl %Dn %_ %_ ⟨-, HP⟩ - Hrm
      iapply HrefP $$ %k HP Hrm
    have ed : ({ d with snaps := snapsKeep (fun _ => True) d.snaps } : DA) = d := by
      cases d; simp only [snapsKeep_true]
    simp only [ed] at hok
    rw [ed]
    icases Hpre with (%hpre | #Hl1)
    rotate_left
    · iexfalso
      ihave %hlt := preFinB_lt g.γpf g.γb _ n $$ Hpf0 Hpf [Hbit]
      · iexact Hbit
      ihave %hv := monoNatLbOwn_valid g.γb _ n 1 $$ Hbit Hl1
      ipureintro; omega
    ihave HR := restDBRPN_w c img eqD (fun _ => iprop(□ NRw)) w' L' _ $$ HR
    icases RestDBwN_noRecord_frame c img eqD (fun _ => iprop(□ NRw)) w' L' _ P hw' (frame_refute_pers P NRw hRef)
      $$ [HP HR] with ⟨HP, HR⟩
    · iframe HP HR
    iunfold RestDBw at HR
    have hr' : ∀ j, (daRest d Dl D').prov = some j → j = 0 := by
      intro j hj; exact hr j (daRest_prov d Dl D' hj)
    ihave HR := restDBwP_unprov c img eqD (noRecord w') noWin (rmLawW w' (daRest d Dl D')) L' (daRest d Dl D') hr'
      $$ HR
    ihave #HFR := floorRet_congr γf (d := daRest d Dl D') (d' := { daRest d Dl D' with prov := none }) rfl rfl _ $$ HFR
    imodintro
    iframe HP
    iexists { daRest d Dl D' with prov := none }, C
    iframe Hc0
    isplitr; · ipureintro; exact ⟨List.prefix_refl C, .inl (dataCrashCU_rest d hok.2.2.2 hpre)⟩
    iframe Hfreg HFR
    iunfold RestDBw
    rw [rmLawW_unprov]
    iexact HR

/-- I-S, I-W. A live rename uses an index strictly above the running
ceiling. An empty WAL can only certify index zero. -/
private theorem runRenOk_none_of_zero {x : Option w64} {rn : Option Nat} {D : Option backend.Data} {u : Nat}
    (hok : runRenOk x rn D) (hu : ∀ k : w64, x = some k → u < uint.nat k)
    (hzero : ∀ j, rn = some j → j = 0) : rn = none := by
  cases x with
  | none => exact hok
  | some k =>
    simp only [runRenOk] at hok
    rcases hok with h | ⟨h, -⟩
    · exact h
    have hlt := hu k rfl
    rw [hzero _ h] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-- **The born store's post-`Create`, pre-handover crash core (arm `R`, without `preFinU`)**: beside a created unsaved
WAL `.made md [] 0` (`noRecord`), from `MOk C (dataAOf d) A` and `skelClb c.γ.cl C` (what `imgR_freshCrash` arm `R`
already unpacks from `memberInvU_crash`), covers all four arms of `BornPh` (`rest`, `ropen`, `ren j`, `run`), producing
`C'` with `C <+: C'`, `skelClb c.γ.cl C'`, `(skelK c.γ.cl).armU C' (.made md [] 0) d'`, and `RestDBw` at `L'`. -/
theorem dataStoreB_crashCoreR (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (NRw P : IProp GF)
    [∀ j, Timeless (WLb j)] [Timeless NRw]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    -- (I-S; WAL lead 89, agy-1 T3) the linear frame refuting `NRw`
    (hRef : P ∗ NRw ⊢ False)
    (q : Qp) (d : DA) (C : List LogEntry) (A : List Nat) (md : WalMeta)
    (hM : MOk (P := skelP) C (dataAOf d) A) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗
        ⌜Skel.Model.walDurCommitGe (walOf (.made md [] 0)) j ∧
          (0 < j → Skel.Model.walSyncedPos (walOf (.made md [] 0)))⌝) -∗
      skelClb c.γ.cl C -∗ dataStoreB c img eqD L g γd γf (fun j => iprop(WLb j ∨ NRw)) -∗
      P -∗ dataAbsU γd q d -∗
      dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      □ (floorNz γf -∗ False) ={⊤}=∗
      P ∗ ∃ (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (skelK (GF := GF) c.γ.cl).armU C' (.made md [] 0) d'⌝ ∗
        RestDBw c img eqD (.made md [] 0) L' d' ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(floorRet γf d' (walSyncedIn (walOf (.made md [] 0))) ∗ floorReg c.γr c.γsd γf)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hw' : noRecord (.made md [] 0) := rfl
  have hcG : Skel.Model.walAbsCrashG (walOf (.made md [] 0)) (walOf (.made md [] 0)) :=
    walOf_crash ⟨0, Nat.le_refl 0, Nat.le_refl 0, rfl⟩
  iintro #Himg #Hdet #Hwlw #Hc0 #HDS HP Hda Htok Hcd #Hcr #HNF
  -- (I-S; WAL lead 88, lead 89) the crashed WAL's evidence: the floor's witness is refuted
  ihave #Hpw : floorPw γf (walSyncedIn (walOf (.made md [] 0))) $$ []
  · iunfold floorPw
    iintro !> Hn; iexfalso; iapply HNF $$ Hn
  -- (I-S; WAL lead 89, agy-1 #92 7683710385) every removal receipt refuted by `P`; the crash law at `W*`
  ihave #HrefP := rmLiveB_refute_wstar γf WLb NRw P hRef hcG hw' $$ Hwlw
  ihave #HrcL := rmCrashLaw_wstar WLb NRw hcG $$ Hwlw
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, %hpure, #Hh, #Hfi⟩
  obtain ⟨hgn, hfs, hdf⟩ := hpure
  iunfold dataTokB at Htok
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  icases Hb with (>Hrep | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Htok'
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d0, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, -, %ph, -, ⟨Htr, -⟩, Hb⟩
  -- (I-S; WAL lead 60) the registry back from the store's invariant
  imod floorInvB_takeEq L c.γr c.γsd γd γf d0 d $$ [Hfi Hcr Hw Hda] with ⟨Hfreg, %e⟩
  · iframe Hfi Hcr Hw Hda
  subst e
  ihave #Hlp0 := optLb_orFalse (fun j => iprop(WLb j ∨ NRw)) d.prov $$ Hlp
  icases optLb_noRecord_wstar WLb NRw P hRef hcG hw' d.prov $$ Hwlw Hlp0 HP with ⟨HP, %hr⟩
  ihave #Hlr0 := optLb_orFalse (fun j => iprop(WLb j ∨ NRw)) d.ren $$ Hlr
  icases optLb_noRecord_wstar WLb NRw P hRef hcG hw' d.ren $$ Hwlw Hlr0 HP with ⟨HP, %hren0⟩
  icases Hcd with ⟨⟨%R, Hin⟩, Hic⟩
  ihave #Hgd : □ (⌜¬ noRecord (.made md [] 0)⌝ → bootClosed g.γb) $$ []
  · iintro !> %h; iexfalso; ipureintro; exact h hw'
  ihave #HA2 : □ (∀ j, ⌜j ∈ ([] : List Nat)⌝ →
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) $$ []
  · iintro !> %j %hj; cases hj
  cases ph with
  | rest v p k sp hd =>
    isimp only [bornModeB, BornPh.mode] at Hb
    imod bornRest_crashU Q L L' V' c img eqD γf g (fun j => iprop(WLb j ∨ NRw)) n v p k sp hd (.made md [] 0) d R P hfs hdf hw' hr
        $$ Himg HrefP HP Hh Hb Hin Hic with ⟨HP, %d', ⟨%hcu, %hd'⟩, HR, ⟨%f, Ha⟩⟩
    -- (I-S; WAL lead 88) the rest arm's floor retired at `0`
    imod floorRet_freezeZero ⊤ γf g.γrc (fun j => iprop(WLb j ∨ NRw)) f d d' (walSyncedIn (walOf (.made md [] 0))) (gnAtB_rcAtF hgn)
        (fun j hj => by rcases hd' with rfl | ⟨-, rfl⟩ <;> simpa [DA.removed] using hj) $$ [Ha Hrow] with #HFR
    · iframe HNF Ha Hrow
    imodintro
    iframe HP
    iexists d', C
    iframe Hc0 HR Hfreg HFR
    ipureintro
    exact ⟨List.prefix_refl C, armU_of_MOk_dataCrashCU (GF := GF) c.γ.cl md hM hcu⟩
  | ropen =>
    isimp only [bornModeB, BornPh.mode] at Hb
    imod bornROpen_crashN Q L L' V' c img eqD γf g (fun j => iprop(WLb j ∨ NRw)) (fun _ => iprop(□ NRw)) (.made md [] 0) d R C A []
        (fun j => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)
        hfs hdf hQ (fun _ => .rfl) (gnAtB_rcAtF hgn) (.inr hw') (walSyncedIn (walOf (.made md [] 0)))
      $$ Himg HrcL Hc0 Hcr Hgd Hh Hb Hrow HA2 Hin Hic Hpw
      with (⟨%Dl, %Dn, %D', %C', #HC', %hok, -, #HFR, HR⟩ | ⟨-, HR, ⟨%f0, Ha0⟩, Hrow0⟩)
    rotate_left
    · -- (I-S; WAL lead 88) the lost open's floor retired at `0`
      imod floorRet_freezeZero ⊤ γf g.γrc (fun j => iprop(WLb j ∨ NRw)) f0 d { d with db := none, pend := none, ren := none, prov := none }
          (walSyncedIn (walOf (.made md [] 0))) (gnAtB_rcAtF hgn) (fun j hj => hj) $$ [Ha0 Hrow0] with #HFR
      · iframe HNF Ha0 Hrow0
      icases RestDBwN_noRecord_frame c img eqD (fun _ => iprop(□ NRw)) (.made md [] 0) L' _ P hw' (frame_refute_pers P NRw hRef)
        $$ [HP HR] with ⟨HP, HR⟩
      · iframe HP HR
      imodintro
      iframe HP
      iexists { d with db := none, pend := none, ren := none, prov := none }, C
      iframe Hc0 HR Hfreg HFR
      ipureintro
      exact ⟨List.prefix_refl C, armU_of_MOk_dataCrashCU (GF := GF) c.γ.cl md hM
        ⟨rfl, rfl, rfl, fun D hD => by simp [DA.dbOut] at hD⟩⟩
    ihave HR := restDBRPN_w c img eqD (fun _ => iprop(□ NRw)) (.made md [] 0) L' _ $$ HR
    icases RestDBwN_noRecord_frame c img eqD (fun _ => iprop(□ NRw)) (.made md [] 0) L' _ P hw' (frame_refute_pers P NRw hRef)
      $$ [HP HR] with ⟨HP, HR⟩
    · iframe HP HR
    iunfold RestDBw at HR
    have hr' : ∀ j, (daRest d Dl D').prov = some j → j = 0 := by
      intro j hj; exact hr j (daRest_prov d Dl D' hj)
    ihave HR := restDBwP_unprov c img eqD (noRecord (.made md [] 0)) noWin
      (rmLawW (.made md [] 0) (daRest d Dl D')) L' (daRest d Dl D') hr' $$ HR
    ihave #HFR := floorRet_congr γf (d := daRest d Dl D') (d' := { daRest d Dl D' with prov := none }) rfl rfl _ $$ HFR
    imodintro
    iframe HP
    iexists { daRest d Dl D' with prov := none }, C'
    iframe HC'
    isplitr
    · ipureintro
      exact ⟨hok.1, armU_of_MOk_dataAbsCrash (GF := GF) c.γ.cl md (hok.2.1 hM) hok.2.2.1⟩
    iframe Hfreg HFR
    iunfold RestDBw
    rw [rmLawW_unprov]
    iexact HR
  | ren j =>
    isimp only [bornModeB, BornPh.mode] at Hb
    imod bornRen_crashN Q L L' V' c img eqD γf g (fun j => iprop(WLb j ∨ NRw)) (fun _ => iprop(□ NRw)) (.made md [] 0) d j R C A []
        (fun j' => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j')
        hfs hdf hM (fun _ => .rfl) (gnAtB_rcAtF hgn) (walSyncedIn (walOf (.made md [] 0)))
        (fun h hp => absurd (hren0 j h) (Nat.pos_iff_ne_zero.1 hp))
      $$ Himg Hdet HrcL Hh Hb Hrow HA2 Hin Hic Hpw
      with ⟨%d', %hok, #HFR, HR⟩
    ihave HR := restDBN_w c img eqD (fun _ => iprop(□ NRw)) (.made md [] 0) L' _ $$ HR
    icases RestDBwN_noRecord_frame c img eqD (fun _ => iprop(□ NRw)) (.made md [] 0) L' _ P hw' (frame_refute_pers P NRw hRef)
      $$ [HP HR] with ⟨HP, HR⟩
    · iframe HP HR
    iunfold RestDBw at HR
    have hr' : ∀ k, d'.prov = some k → k = 0 := by
      intro k hk
      rcases hok.2 with h | ⟨D, -, h⟩ | ⟨j', D, hrenj, -, h⟩
      · have hp : (dataAOf d').prov = (dataAOf d).prov := by simpa using congrArg Skel.Model.DataAbs.prov h
        simp only [dataAOf, hk] at hp
        exact hr k hp.symm
      · have hp : (dataAOf d').prov = none := congrArg Skel.Model.DataAbs.prov h
        simp [dataAOf, hk] at hp
      · have hp : (dataAOf d').prov = some j' := congrArg Skel.Model.DataAbs.prov h
        simp only [dataAOf, hk] at hp
        obtain rfl : k = j' := Option.some.inj hp
        exact hren0 k hrenj
    ihave HR := restDBwP_unprov c img eqD (noRecord (.made md [] 0)) noWin
      (rmLawW (.made md [] 0) d') L' d' hr' $$ HR
    ihave #HFR := floorRet_congr γf (d := d') (d' := { d' with prov := none }) rfl rfl _ $$ HFR
    imodintro
    iframe HP
    iexists { d' with prov := none }, C
    iframe Hc0
    isplitr
    · ipureintro
      exact ⟨List.prefix_refl C, armU_of_MOk_dataAbsCrash (GF := GF) c.γ.cl md hok.1 hok.2⟩
    iframe Hfreg HFR
    iunfold RestDBw
    rw [rmLawW_unprov]
    iexact HR
  | running x p u r logged owner mode =>
    ihave Hb : dataBodyB c eqD L γf g (fun j => iprop(WLb j ∨ NRw)) n d (.running x p u r logged owner) mode.isSome $$ [Hb]
    · cases mode
      · iExactEq Hb; rfl
      isimp only [bornModeB, BornPh.mode] at Hb
      icases Hb with ⟨-, Hb⟩; iExactEq Hb; rfl
    isimp only [BornPh.inst] at Htr
    by_cases hren : d.ren = none
    case neg =>
      isimp only [dataBodyB] at Hb
      icases Hb with ⟨%hpr, -⟩
      exact absurd (runRenOk_none_of_zero hpr.2.1 hpr.2.2.1 hren0) hren
    imod bornRun_crashN Q L L' V' c img eqD γf g (fun j => iprop(WLb j ∨ NRw)) (fun _ => iprop(□ NRw)) (.made md [] 0) d R C A []
        (fun j => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)
        hfs hdf hQ (fun _ => .rfl) (gnAtB_rcAtF hgn) hgn (fun _ _ => True) (fun _ _ h => absurd trivial h) x p u r logged owner hren (walSyncedIn (walOf (.made md [] 0)))
        (fun _ _ h => absurd trivial h) P mode.isSome
      $$ Himg Hdet HrcL Hc0 Hcr Hgd Hh Hb Hrow Htr [] HA2 Hin Hic Hpw HP
      with ⟨%Dl, %Dn, %D', %C', #HC', %hok, -, #HFR, HR, HP⟩
    · iintro !> %γc %k %Dl %Dn %_ %_ ⟨-, HP⟩ - Hrm
      iapply HrefP $$ %k HP Hrm
    have ed : ({ d with snaps := snapsKeep (fun _ => True) d.snaps } : DA) = d := by
      cases d; simp only [snapsKeep_true]
    simp only [ed] at hok
    rw [ed]
    ihave HR := restDBRPN_w c img eqD (fun _ => iprop(□ NRw)) (.made md [] 0) L' _ $$ HR
    icases RestDBwN_noRecord_frame c img eqD (fun _ => iprop(□ NRw)) (.made md [] 0) L' _ P hw' (frame_refute_pers P NRw hRef)
      $$ [HP HR] with ⟨HP, HR⟩
    · iframe HP HR
    iunfold RestDBw at HR
    have hr' : ∀ j, (daRest d Dl D').prov = some j → j = 0 := by
      intro j hj; exact hr j (daRest_prov d Dl D' hj)
    ihave HR := restDBwP_unprov c img eqD (noRecord (.made md [] 0)) noWin
      (rmLawW (.made md [] 0) (daRest d Dl D')) L' (daRest d Dl D') hr' $$ HR
    ihave #HFR := floorRet_congr γf (d := daRest d Dl D') (d' := { daRest d Dl D' with prov := none }) rfl rfl _ $$ HFR
    imodintro
    iframe HP
    iexists { daRest d Dl D' with prov := none }, C'
    iframe HC'
    isplitr
    · ipureintro
      exact ⟨hok.1, armU_of_MOk_dataAbsCrash (GF := GF) c.γ.cl md (hok.2.1 hM) hok.2.2.1⟩
    iframe Hfreg HFR
    iunfold RestDBw
    rw [rmLawW_unprov]
    iexact HR

/-- (I-S; WAL lead 63 + T3 `W*` linear-frame carry)
**`dataStoreB_crashCoreU_q` at `W* := WLb ∨ NRw` with linear frame `P` refuting `NRw` and the retired floor at
`walSyncedIn (walOf w')`**: returns `P` intact alongside `RestDBw`, `floorRet`, and `floorReg`. -/
def crashCoreUF.law : Prop :=
  ∀ (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (NRw P : IProp GF)
    [∀ j, Timeless (WLb j)] [Timeless NRw],
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    (P ∗ NRw ⊢ False) →
    ∀ (q : Qp) (d : DA) (C : List LogEntry) (w w' : Robust.WalAbs),
    Skel.Model.walAbsCrashG (walOf w) (walOf w') → noRecord w' → d.ren = none →
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      skelClb c.γ.cl C -∗ token g.γpf -∗
      dataStoreB c img eqD L g γd γf (fun j => iprop(WLb j ∨ NRw)) -∗
      P -∗ dataAbsU γd q d -∗
      dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      -- (I-S; WAL lead 88) the floor's witness refuted (no record yet)
      □ (floorNz γf -∗ False) ={⊤}=∗
      P ∗ ∃ (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (dataCrashCU d d' ∨
          ∃ D D', d.db = some D ∧ ¬ bkPreImageU D ∧
            d' = { d with db := some D', pend := none, ren := none, prov := none } ∧
            Skel.Model.Img skelP C' (dataOf D'))⌝ ∗ RestDBw c img eqD w' L' d' ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(floorRet γf d' (walSyncedIn (walOf w')) ∗ floorReg c.γr c.γsd γf))

/-- (I-S; WAL lead 63 + T3 `W*` linear-frame carry)
**`dataStoreB_crashCoreR` at `W* := WLb ∨ NRw` with linear frame `P` refuting `NRw` and the retired floor at
`walSyncedIn (walOf (.made md [] 0))`**: returns `P` intact alongside `RestDBw`, `floorRet`, and `floorReg`. -/
def crashCoreRF.law : Prop :=
  ∀ (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (NRw P : IProp GF)
    [∀ j, Timeless (WLb j)] [Timeless NRw],
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    (P ∗ NRw ⊢ False) →
    ∀ (q : Qp) (d : DA) (C : List LogEntry) (A : List Nat) (md : WalMeta),
    MOk (P := skelP) C (dataAOf d) A →
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗
        ⌜Skel.Model.walDurCommitGe (walOf (.made md [] 0)) j ∧
          (0 < j → Skel.Model.walSyncedPos (walOf (.made md [] 0)))⌝) -∗
      skelClb c.γ.cl C -∗
      dataStoreB c img eqD L g γd γf (fun j => iprop(WLb j ∨ NRw)) -∗
      P -∗ dataAbsU γd q d -∗
      dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      -- (I-S; WAL lead 88) the floor's witness refuted (no record yet)
      □ (floorNz γf -∗ False) ={⊤}=∗
      P ∗ ∃ (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (skelK (GF := GF) c.γ.cl).armU C' (.made md [] 0) d'⌝ ∗
        RestDBw c img eqD (.made md [] 0) L' d' ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
          iprop(floorRet γf d' (walSyncedIn (walOf (.made md [] 0))) ∗ floorReg c.γr c.γsd γf))

/-- (I-S; WAL lead 88, lead 89) **`crashCoreUF.law` holds** at `W*`: `dataStoreB_crashCoreU_q`. -/
theorem crashCoreUF_law_holds : crashCoreUF.law (GF := GF) := by
  intro Q L L' V' c img eqD g γd γf WLb NRw P _ _ hQ hRef q d C w w' hcG hw' hren
  exact dataStoreB_crashCoreU_q Q L L' V' c img eqD g γd γf WLb NRw P hQ hRef q d C w w' hcG hw' hren

/-- (I-S; WAL lead 88, lead 89) **`crashCoreRF.law` holds** at `W*`: `dataStoreB_crashCoreR`. -/
theorem crashCoreRF_law_holds : crashCoreRF.law (GF := GF) := by
  intro Q L L' V' c img eqD g γd γf WLb NRw P _ _ hQ hRef q d C A md hM
  exact dataStoreB_crashCoreR Q L L' V' c img eqD g γd γf WLb NRw P hQ hRef q d C A md hM

end cores

/-! ## Composing with `WalU` and `raftCrashPreR` (`crashU`, `crashR`, `crashRS`) -/

section comp
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The unborn WAL + born data store crash before `Create` at `W* := walLbN NR L` with linear frame `P`
refuting `NR`** (`FreshSpecs.crashU`'s store part): 0 later credits, returns `P` intact alongside `RestDBwF`. -/
theorem walDataB_crashU (ℓ : WalU.WalLoc) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (hdd : c.dd = ℓ.dd) (L L' : GooseLocalGS GF) (V' : Hist) (γw γd γf : GName) (g : DataGB)
    (q : Qp) (w w0 : WalAbs) (dd : DA) (C : List LogEntry)
    (hcore : crashCoreUF.law (GF := GF)) (hw0 : ¬ Skel.Model.walSyncedPos (walOf w0)) (hU : (skelK (GF := GF) c.γ.cl).armU C w dd)
    (NR : WalAbs → IProp GF) [∀ w1, Timeless (NR w1)]
    (P : IProp GF) (hRef : ∀ w1, P ∗ NR w1 ⊢ False) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      skelClb c.γ.cl C -∗
      WalU.walInvU ℓ γw -∗ dataStoreB c img eqD L g γd γf (walLbN NR L γf) -∗
      P -∗
      WalU.preW γw -∗ WalU.walUnlentU γw -∗
      dataTokB L g -∗ walPinPend γf -∗ walBootPin γf w0 -∗ token g.γpf -∗
      walAbsU (GF := GF) γw (1 : Qp).half w -∗ dataAbsU γd q dd -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtxD L)) (Fs.gooseOsGS (L := atCtxD L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      Fs.osInv (L := atCtxD L') ={⊤}=∗
      P ∗ ∃ (w' : WalAbs) (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (skelK (GF := GF) c.γ.cl).armU C' w' d' ∧
          (w' = .none ∨ ∃ md, w' = .made md [] 0)⌝ ∗
        WalU.walRestW (hG := ⟨G, atCtxD L'⟩) ℓ w' ∗ RestDBwF c img eqD w' L' d' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hren : dd.ren = none := ((skelK_armU_iff c.γ.cl C w dd).1 hU).2.2.2.1
  iintro #Himg #Hdet #HC #Hwi #HDS HP Hpw Hun Htok Hpend #Hbp Hpf Hw Hda #Hcr Hrest Hic #Hos
  ihave ⟨%R, #Hsh, -⟩ := dataStoreB_osSharedInv c img eqD L g γd γf _ $$ HDS
  imod WalU.walU_crashGlue L L' ℓ etcdCQ (fun st st' h => h.2) V' R γw false w
      $$ Hwi Hpw Hun [Hw] Hcr Hos Hsh Hrest with ⟨%w1, %w', %hw, Hwr, Hin⟩
  · iunfold WalU.walKeyU; simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hw
  obtain ⟨hc, h0, -, hu⟩ := hw
  have hw1 : w1 = w := h0 rfl
  subst w1
  have e := WalU.walAbsCrash_unsaved hu hc
  have hw' : noRecord w' := by
    rw [e]
    rcases hu with rfl | ⟨md, rfl⟩ <;> rfl
  have hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w') := walOf_crash hc
  imod walLbF_freeze_wand γf w0 w hw0 $$ Hpend Hbp with ⟨#Hwlw, #HNF⟩
  imod hcore etcdCQ L L' V' c img eqD g γd γf (walLbF (P := skelP) walOf γf) (nrBOf NR L γf) P
      (fun _ _ h => h.1) (nrBOf_refute_frame NR L γf P hRef) q dd C w w' hcG hw' hren
      $$ Himg Hdet Hwlw HC Hpf [HDS] HP Hda Htok [Hin Hic] Hcr HNF with ⟨HP, %d', %C', #HC', %hdc, Hdr, Hfl⟩
  · iExactEq HDS; rfl
  · iframe Hic
    iexists R
    iunfold WalU.dataIn at Hin
    iunfold dataInU
    rw [hdd]
    iexact Hin
  ihave Hdr := restDBwF_pack c img eqD w' L L' d' γf $$ [Hdr Hfl]
  · isplitl [Hdr]
    · iexact Hdr
    · iexact Hfl
  imodintro
  iframe HP
  iexists w', d', C'
  iframe HC' Hwr Hdr
  ipureintro
  refine ⟨hdc.1, ?_, e ▸ hu⟩
  rcases hdc.2 with hcu | ⟨D0, D', hdb0, hnb0, rfl, hID'⟩
  · have hU' := skelK_IF_crashU (GF := GF) c.γ.cl C w w' dd d' hU hc (dataCrashPU_of_holds c.γ.cl dd d' hcu)
    have h1 := (skelK_armU_iff c.γ.cl C w' d').1 hU'
    apply (skelK_armU_iff c.γ.cl C' w' d').2
    refine ⟨h1.1, ?_,
      fun j D hj => ⟨Skel.Model.Img_prefix hdc.1 (h1.2.2.1 j D hj).1, (h1.2.2.1 j D hj).2⟩, h1.2.2.2⟩
    rcases e ▸ hu with rfl | ⟨md, rfl⟩
    · exact h1.2.1
    · intro h0 D hD; exact Skel.Model.Img_prefix hdc.1 (h1.2.1 h0 D hD)
  · rcases hu with rfl | ⟨md, rfl⟩
    · exact absurd (skelK_IF_preImage (GF := GF) c.γ.cl C dd hU D0 (.inl hdb0)) hnb0
    · subst e
      exact armU_of_armU_made_img c.γ.cl hU hdc.1 hID'

/-- **The unborn WAL + born data store crash after `Create`, before `StartNode` at `W* := walLbN NR L` with linear
frame `P` refuting `NR`** (`FreshSpecs.crashR`'s store part): 0 later credits. -/
theorem walDataB_crashR (ℓ : WalU.WalLoc) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (hdd : c.dd = ℓ.dd) (L L' : GooseLocalGS GF) (V' : Hist) (γw γd γf : GName) (g : DataGB)
    (q : Qp) (w0 : WalAbs) (dd : DA) (C : List LogEntry) (A : List Nat)
    (hcore : crashCoreRF.law (GF := GF)) (hw0 : ¬ Skel.Model.walSyncedPos (walOf w0)) (hM : MOk (P := skelP) C (dataAOf dd) A)
    (NR : WalAbs → IProp GF) [∀ w1, Timeless (NR w1)]
    (P : IProp GF) (hRef : ∀ w1, P ∗ NR w1 ⊢ False) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      skelClb c.γ.cl C -∗
      WalU.walInvU ℓ γw -∗ dataStoreB c img eqD L g γd γf (walLbN NR L γf) -∗
      P -∗
      WalU.preW γw -∗ WalU.walUnlentU γw -∗ WalU.walHandedU (GF := GF) γw -∗
      dataTokB L g -∗ walPinPend γf -∗ walBootPin γf w0 -∗
      dataAbsU γd q dd -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtxD L)) (Fs.gooseOsGS (L := atCtxD L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      Fs.osInv (L := atCtxD L') ={⊤}=∗
      P ∗ ∃ (md : WalMeta) (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (skelK (GF := GF) c.γ.cl).armU C' (.made md [] 0) d'⌝ ∗
        WalU.walRestW (hG := ⟨G, atCtxD L'⟩) ℓ (.made md [] 0) ∗ RestDBwF c img eqD (.made md [] 0) L' d' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #HC #Hwi #HDS HP Hpw Hun Hwh Htok Hpend #Hbp Hda #Hcr Hrest Hic #Hos
  ihave ⟨%R, #Hsh, -⟩ := dataStoreB_osSharedInv c img eqD L g γd γf _ $$ HDS
  imod WalU.walU_crashGlue L L' ℓ etcdCQ (fun st st' h => h.2) V' R γw true .none
      $$ Hwi Hpw Hun [Hwh] Hcr Hos Hsh Hrest with ⟨%w1, %w', %hw, Hwr, Hin⟩
  · iunfold WalU.walKeyU; simp only [↓reduceIte]; iexact Hwh
  obtain ⟨hc, -, h1, -⟩ := hw
  obtain ⟨md, rfl⟩ := h1 rfl
  have e := WalU.walAbsCrash_unsaved (.inr ⟨md, rfl⟩) hc
  subst e
  imod walLbF_freeze_wand γf w0 (.made md [] 0) hw0 $$ Hpend Hbp with ⟨#Hwlw, #HNF⟩
  imod hcore etcdCQ L L' V' c img eqD g γd γf (walLbF (P := skelP) walOf γf) (nrBOf NR L γf) P
      (fun _ _ h => h.1) (nrBOf_refute_frame NR L γf P hRef) q dd C A md hM
      $$ Himg Hdet Hwlw HC [HDS] HP Hda Htok [Hin Hic] Hcr HNF with ⟨HP, %d', %C', #HC', %hU, Hdr, Hfl⟩
  · iExactEq HDS; rfl
  · iframe Hic
    iexists R
    iunfold WalU.dataIn at Hin
    iunfold dataInU
    rw [hdd]
    iexact Hin
  ihave Hdr := restDBwF_pack c img eqD (.made md [] 0) L L' d' γf $$ [Hdr Hfl]
  · isplitl [Hdr]
    · iexact Hdr
    · iexact Hfl
  imodintro
  iframe HP
  iexists md, d', C'
  iframe HC' Hwr Hdr
  ipureintro; exact hU

/-- **The lent WAL + born data store crash after `StartNode`'s lend at `W* := walLbN NR L` with linear frame `P`
refuting `NR`** (`FreshSpecs.crashRS` arm B): 1 later credit (for `WalU.walU_lentCore`, 0 for the born data store). -/
theorem walDataB_crashL (ℓ : WalU.WalLoc) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (hdd : c.dd = ℓ.dd) (L L' : GooseLocalGS GF) (V' : Hist) (γw γd γf : GName) (g : DataGB)
    (q : Qp) (w0 : WalAbs) (dd : DA) (C : List LogEntry) (A : List Nat)
    (γ : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF)
    (hcore : crashCoreRF.law (GF := GF)) (hw0 : ¬ Skel.Model.walSyncedPos (walOf w0)) (hM : MOk (P := skelP) C (dataAOf dd) A)
    (NR : WalAbs → IProp GF) [∀ w1, Timeless (NR w1)]
    (P : IProp GF) (hRef : ∀ w1, P ∗ NR w1 ⊢ False) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    letI := srvStor (GF := GF) γ;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      skelClb c.γ.cl C -∗
      dataStoreB c img eqD L g γd γf (walLbN NR L γf) -∗
      P -∗
      WalU.preW γw -∗ dataTokB L g -∗ walPinPend γf -∗ walBootPin γf w0 -∗
      WalU.walLentR ℓ γw h νk -∗ rnDurInvK γ id νk h -∗
      dataAbsU γd q dd -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtxD L)) (Fs.gooseOsGS (L := atCtxD L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      Fs.osInv (L := atCtxD L') ={⊤}=∗
      P ∗ ∃ (md : WalMeta) (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (skelK (GF := GF) c.γ.cl).armU C' (.made md [] 0) d'⌝ ∗
        WalU.walRestW (hG := ⟨G, atCtxD L'⟩) ℓ (.made md [] 0) ∗ RestDBwF c img eqD (.made md [] 0) L' d' ∗
        raftState γ.cl id RaftState.init := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  letI := srvStor (GF := GF) γ
  iintro #Himg #Hdet #HC #HDS HP Hpw Htok Hpend #Hbp Hlr #Hd Hda Hl1 #Hcr Hrest Hic #Hos
  ihave ⟨%R, #Hsh, -⟩ := dataStoreB_osSharedInv c img eqD L g γd γf _ $$ HDS
  imod WalU.walU_lentCore L L' ℓ etcdCQ (fun st st' h => h.2) V' R γw γ id νk h
      $$ Hpw Hlr Hd Hl1 Hcr Hos Hsh Hrest with ⟨Hrs, %md, Hwr, Hin⟩
  imod walLbF_freeze_wand γf w0 (.made md [] 0) hw0 $$ Hpend Hbp with ⟨#Hwlw, #HNF⟩
  imod hcore etcdCQ L L' V' c img eqD g γd γf (walLbF (P := skelP) walOf γf) (nrBOf NR L γf) P
      (fun _ _ h => h.1) (nrBOf_refute_frame NR L γf P hRef) q dd C A md hM
      $$ Himg Hdet Hwlw HC [HDS] HP Hda Htok [Hin Hic] Hcr HNF with ⟨HP, %d', %C', #HC', %hU, Hdr, Hfl⟩
  · iExactEq HDS; rfl
  · iframe Hic
    iexists R
    iunfold WalU.dataIn at Hin
    iunfold dataInU
    rw [hdd]
    iexact Hin
  ihave Hdr := restDBwF_pack c img eqD (.made md [] 0) L L' d' γf $$ [Hdr Hfl]
  · isplitl [Hdr]
    · iexact Hdr
    · iexact Hfl
  imodintro
  iframe HP
  iexists md, d', C'
  iframe HC' Hwr Hdr Hrs
  ipureintro; exact hU

/-- **`FreshSpecs.crashRS` at the born store at `W* := walLbN NR L` with linear frame `P` refuting `NR`**:
composes `raftCrashPreR` (1 credit) with `walDataB_crashR` (arm A, 0 credits) and `walDataB_crashL` (arm B, 1 credit).
Total: 2 credits (of the facade's 4). -/
theorem facadeB_crashRS_stores (ℓ : WalU.WalLoc) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (hdd : c.dd = ℓ.dd) (id : w64) {Bk : GName → GName → WalNamesK GF → IProp GF} {SdF : GName → w64 → IProp GF}
    (L L' : GooseLocalGS GF) (V' : Hist) (γw γd γf γs : GName) (g : DataGB)
    (q : Qp) (w0 : WalAbs) (dd : DA) (C : List LogEntry) (A : List Nat)
    (hcore : crashCoreRF.law (GF := GF)) (hw0 : ¬ Skel.Model.walSyncedPos (walOf w0)) (hM : MOk (P := skelP) C (dataAOf dd) A)
    (NR : WalAbs → IProp GF) [∀ w1, Timeless (NR w1)]
    (P : IProp GF) (hRef : ∀ w1, P ∗ NR w1 ⊢ False) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      skelClb c.γ.cl C -∗
      WalU.walInvU ℓ γw -∗ dataStoreB c img eqD L g γd γf (walLbN NR L γf) -∗
      P -∗
      WalU.preW γw -∗ dataTokB L g -∗ walPinPend γf -∗ walBootPin γf w0 -∗
      WalU.walHandedU (GF := GF) γw -∗ dataAbsU γd q dd -∗
      ((∃ (γ : SrvRaft) (γB γK : GName) (x : CrashNames), ⌜γ.cl = c.γ.cl⌝ ∗
          raftLendInv (sem := sem) (package_sem := package_sem) γ id γB γK (WalU.walUnlentU (GF := GF))
            (WalU.walLentR ℓ) Bk SdF γw x ∗ nodeCrashTok γ.cl id x ∗ token (GF := GF) γK) ∨
        token (GF := GF) γs) -∗
      token (GF := GF) γs -∗ isCluster c.γ.cl srvClusterN -∗ £ 2 -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtxD L)) (Fs.gooseOsGS (L := atCtxD L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      Fs.osInv (L := atCtxD L') ={⊤}=∗
      P ∗ ∃ (md : WalMeta) (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (skelK (GF := GF) c.γ.cl).armU C' (.made md [] 0) d'⌝ ∗
        WalU.walRestW (hG := ⟨G, atCtxD L'⟩) ℓ (.made md [] 0) ∗ RestDBwF c img eqD (.made md [] 0) L' d' ∗
        raftState c.γ.cl id RaftState.init ∗ nodeVacant c.γ.cl id := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #Hdet #HC #Hwi #HDS HP Hpw Htok Hpend #Hbp Hwh Hda HRH Hts #Hcl Hlc #Hcr Hrest Hic #Hos
  icases HRH with (⟨%γ, %γB, %γK, %x, %hcl, #Hinv, Hntok, HK⟩ | Hts2)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hts Hts2
  ihave Hlc : £ (1 + 1) $$ Hlc
  icases lc_split.1 $$ Hlc with ⟨Hl1, Hl2⟩
  ihave #Hcl' : isCluster (GF := GF) γ.cl srvClusterN $$ []
  · rw [hcl]; iexact Hcl
  imod raftCrashPreR (hG := hG) γ id γB γK (WalU.walUnlentU (GF := GF)) (WalU.walLentR ℓ) Bk SdF γw x
      $$ Hcl' Hcr Hinv Hntok HK Hl1 with ⟨Hvac, Hr⟩
  icases Hr with (⟨Hrs, HU⟩ | ⟨%νk, %h, Hlr, #Hd⟩)
  · imod walDataB_crashR ℓ c img eqD hdd L L' V' γw γd γf g q w0 dd C A hcore hw0 hM NR P hRef
        $$ Himg Hdet HC Hwi HDS HP Hpw HU Hwh Htok Hpend Hbp Hda Hcr Hrest Hic Hos
        with ⟨HP, %md, %d', %C', #HC', %hU, Hwr, Hdr⟩
    imodintro
    iframe HP
    iexists md, d', C'
    iframe HC' Hwr Hdr
    isplitr
    · ipureintro; exact hU
    rw [hcl] at *
    iframe Hrs Hvac
  · imod walDataB_crashL ℓ c img eqD hdd L L' V' γw γd γf g q w0 dd C A γ id νk h hcore hw0 hM NR P hRef
        $$ Himg Hdet HC HDS HP Hpw Htok Hpend Hbp Hlr Hd Hda Hl2 Hcr Hrest Hic Hos
        with ⟨HP, %md, %d', %C', #HC', %hU, Hwr, Hdr, Hrs⟩
    imodintro
    iframe HP
    iexists md, d', C'
    iframe HC' Hwr Hdr
    isplitr
    · ipureintro; exact hU
    rw [hcl] at *
    iframe Hrs Hvac

end comp

end Skel
end etcd_dist
end EtcdGrove
end Perennial
