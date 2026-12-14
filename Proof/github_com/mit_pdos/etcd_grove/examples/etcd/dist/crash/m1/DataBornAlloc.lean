/- Lean-first (no Rocq counterpart).

**The born data store's fresh-path first-start representation and allocation (Step 1 of X04 hole #9,
`W41_D39_D40_alloc`; ledger `e3d5bc7d338` Option A; #92 7664315563, 7664322394).**

* `restFirstB`: a first start's empty data directory (`RD0U`), the member's request-id prefix token (`idPfxTok`), and
  the snapshot directory's empty receipts' authority (`ghostMapAuth c.γsd 1 ∅`) form `RestDBw c img eqD .none L DA.fresh`
  (no `member` directory, no `member/snap` directory, no backend, no snapshots).
* `dataAllocB`: from `RestDBw c img eqD w L dd`, arm `U`'s pure invariant `(skelK c.cl).armU Cl w dd` (giving
  `noRecord w`, `Img` of any held `db`, and `WDOk` of `dd.prov`), and `skelClb c.γ.cl Cl`, allocates `γd` (`dataAbsU`),
  `γf` (the floor and boot pin `walBootPin γf w`), and the born store at stage `0` with `WLb := walLbF walOf γf` and
  the `Finalize` token `token g.γpf` (via `dataOpenB_boot`).
* `allocB_stores`: combines `WalU.walU_alloc` (for the member's WAL at `memberWalLoc`) and `dataAllocB` (for the
  member's born data store at `memberDataNU`), ready for T1 to wire `X04.member` once `DataBorn`'s `DataUI` operations
  are complete.

Defs tier: ghost-only lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestFirst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3

section bornFirstAlloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **First-start empty data directory into `RestDBw`** (born counterpart of `restFirstU`, `DataURestFirst.lean:49`):
at `w = .none` and `d = DA.fresh`, `om = none` and `os = none` (no `member`, no `member/snap`). -/
theorem restFirstB_rest (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RD0U c L -∗ idPfxTok c.gen c.pfx -∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ={⊤}=∗
      RestDBw c img eqD .none L DA.fresh := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H0 Ht Ha
  iunfold RD0U at H0
  icases H0 with ⟨%R, %jd, %h, %hp, Htl, Hn, #Hos, #Hab, #Hsi, Hp, Hcp⟩
  obtain ⟨hR, hset, hin, hm⟩ := hp
  icases touchLeft_kindK L h $$ Htl with ⟨%ht, Htl⟩
  imod idPfxInv_alloc c.gen c.pfx ⊤ $$ Ht with #Hpi
  imodintro
  iunfold RestDBw
  iunfold RestDBwP
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpi
  iexists R, jd, h, none, none, ∅, ∅
  isplitr
  · ipureintro
    refine ⟨hR, fun _ => rfl, ?_, ?_, probeAgree_none _ _ _ _⟩
    · intro hne; rcases hne with hne | hne <;> simp [DA.fresh] at hne
    · intro j D' hj; simp [DA.fresh] at hj
  icases touchLeft_kindK L h $$ Htl with ⟨%ht, Htl⟩
  isplitl [Hn Htl]
  · iunfold lvlRow
    isplitr
    · ipureintro
      refine ⟨⟨probeSettled_of_settled hset ht, fun K b hb => ?_⟩, fun _ => hm⟩
      rw [hset K b] at hb
      exact hin b hb
    simp only [lvlOff, lvlLink, Option.toList_none, List.map_nil, orow_none]
    iframe Hn Htl
  isplitr; · simp only [orow_none]; iempintro
  isplitl [Ha]
  · simp only [orow_none]
    iframe Ha
    ipureintro; exact ⟨trivial, trivial, fun _ => rfl⟩
  iunfold dataRootW
  iframe Hos Hab Hsi
  iexists jd
  simp only [orow_none]
  iframe Hp Hcp

/-- (I-S; WAL lead 60) **The first rest's zero floor**: a floor `γf0` frozen at `0` with an empty receipt map, registered
in the member's empty registry `γr` (`memberShareD`'s authority). -/
theorem floorRest_first {L0 : GooseLocalGS GF} (E : CoPset) (γr γs : GName) (d : DA) (pw : Prop) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L0⟩;
    ⊢ ghostMapAuth γr 1 (∅ : GMap GName Unit) ={E}=∗ ∃ γf0, floorRet γf0 d pw ∗ floorReg γr γs γf0 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L0⟩
  iintro Ha
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Unit) with ⟨%γrc, Hrc⟩
  imod mono_nat_own_alloc_strong (GF := GF) (fun γf => ∃ k, γf = gnEnc (gnPair 0 (gnPair γrc 0)) (gnEnc 0 k)) 0
      (pinAtF_infinite_at _ 0) with ⟨%γf0, %hk, Hauth, -⟩
  have hrc : rcAtF γf0 γrc := by obtain ⟨k, hk⟩ := hk; exact ⟨0, 0, gnEnc 0 k, hk⟩
  imod floorRet_freeze E γf0 γrc 0 ∅ d pw hrc (by intro j hj; exact .inl (by omega)) (by intro h; omega)
      (by intro k hk; simp at hk) $$ [Hauth Hrc] with #Hret
  · iframe Hauth Hrc
  imod ghost_map_insert_persist (GF := GF) γf0 () (by simp) $$ Ha with ⟨Ha, #Hm⟩
  imodintro
  iexists γf0
  iframe Hret
  iunfold floorReg
  iexists _
  iframe Ha
  isplitr
  · ipureintro; exact GMap.lookup_insert _ _ _
  imodintro
  iintro %γo %hγo
  have : γo = γf0 := by
    by_cases hne : γo = γf0
    · exact hne
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hne)] at hγo
      simp at hγo
  subst this
  isplitr
  · iunfold floorMem; iexact Hm
  iapply floorConv_refl

/-- (I-S; WAL lead 60) **First-start empty data directory into `RestDBwF`**: `restFirstB_rest` and the member's zero
floor registered in its empty registry (`floorRest_first`). -/
theorem restFirstB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RD0U c L -∗ idPfxTok c.gen c.pfx -∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) -∗
      ghostMapAuth c.γr 1 (∅ : GMap GName Unit) ={⊤}=∗ RestDBwF c img eqD .none L DA.fresh := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H0 Ht Ha Hr
  imod restFirstB_rest c img eqD L $$ H0 Ht Ha with HR
  imod floorRest_first (L0 := Robust.atCtxD L) ⊤ c.γr c.γsd DA.fresh (walSyncedIn (walOf Perennial.EtcdGrove.Robust.WalAbs.none)) $$ Hr
    with ⟨%γf0, #Hret, Hreg⟩
  imodintro
  iunfold RestDBwF
  iframe HR
  iunfold floorRestW
  iexists γf0
  iframe Hret Hreg

/-- **Arm `U`'s pure facts give `noRecord w` and `Img` of any held backend** (for `dataAllocB`). -/
theorem armU_noRecord_img (cl : Cluster) (Cl : List LogEntry) (w : Robust.WalAbs) (dd : DA)
    (hU : (skelK (GF := GF) cl).armU Cl w dd) :
    noRecord w ∧
      (∀ D, dd.db = some D → Skel.Model.Img skelP Cl (dataOf D)) ∧
      (∀ j, dd.prov = some j →
        Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))) := by
  replace hU := (skelK_armU_iff cl Cl w dd).1 hU
  obtain ⟨hw, hIF, -, -, hwd⟩ := hU
  refine ⟨?_, ?_, ?_⟩
  · rcases hw with hw | ⟨md, H, m, hw, -, hb⟩
    · unfold noRecord; rw [hw]; rfl
    · unfold noRecord; rw [hw]; exact hb
  · intro D hD
    have hdur : Skel.Model.durOut skelP (dataAOf dd) (dataOf D) := durOut_dataAOf.2 ⟨D, .inl hD, rfl⟩
    rcases hw with hw | ⟨md, H, m, hw, -, hb⟩
    · rw [hw] at hIF
      exact Skel.Model.bootStage_img Cl (Skel.Model.preCreate_bootStage (hIF _ hdur))
    · rw [hw] at hIF
      exact hIF hb _ hdur
  · intro j hj
    exact hwd.2 j (by simp [dataAOf, hj])

/-- **The born data store allocated on the fresh path (`noRecord w`)** (Step 1 of X04 hole #9; `dataOpenB_boot` at
`armU C w dd` and `WLb := walLbF walOf`): allocates `γd` (`dataAbsU`), `γf` (the floor and boot pin `walBootPin γf w`),
and the born store at stage `0` with `token g.γpf` (the born `preFinU`). -/
theorem dataAllocB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset)
    (w : Robust.WalAbs) (dd : DA) (Cl : List LogEntry)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hU : (skelK (GF := GF) c.cl).armU Cl w dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L dd -∗ skelClb c.γ.cl Cl ={E}=∗
      ∃ (γd γf : GName) (g : DataGB),
        dataAbsU γd (1 : Qp).half dd ∗ □ walBootPin γf w ∗
        dataStoreB c img eqD L g γd γf (walLbF (P := skelP) walOf γf) ∗ dataTokB L g ∗
        CodeDB c img eqD L γd γf (walLbF (P := skelP) walOf γf) ∗ token g.γpf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  obtain ⟨hno, hImg, hprov⟩ := armU_noRecord_img c.cl Cl w dd hU
  iintro Hr #Hcl
  imod ghostVar_alloc (GF := GF) dd with ⟨%γd, Hda⟩
  icases (ghostVar_split_half (GF := GF) γd 1 dd).1 $$ Hda with ⟨Hd1, Hd2⟩
  imod dataOpenB_boot c img eqD L E γd dd Cl (fun _ => False) (walLbF (P := skelP) walOf) w
      (fun j => Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))
      hfs hdf hImg (fun _ hj => by cases hj) (fun _ _ hj => by cases hj) (fun _ => hno) (fun h => absurd hno h)
      (fun γf j hj => by
        iintro #HB
        iunfold walLbF
        iright
        iexists w
        iframe HB
        ipureintro; exact hj)
      hprov (fun _ h1 h2 => ⟨h1, h2⟩) $$ Hr Hcl [Hd1]
    with ⟨%γf, %g, -, #Hwb, -, #HDS, Htok, Hcode, (%hnn | Hpf)⟩
  · iunfold dataAbsU; iexact Hd1
  · exact absurd hno hnn
  imodintro
  iexists γd, γf, g
  iframe Hwb HDS Htok Hcode Hpf
  iunfold dataAbsU; iexact Hd2

end bornFirstAlloc

section memberAlloc
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **Combined WAL + born data store allocation at member `i` on the fresh path (`noRecord w`)** (Step 1 of X04 hole
#9): `WalU.walU_alloc` at `memberWalLoc (memberNameD d i)` and `dataAllocB` at `memberDataNU c d bl i`, with path
well-formedness from `d.WellFormed` (`memberDataNU_paths`) and `noRecord w` from `armU`. -/
theorem allocB_stores (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (Hd : d.WellFormed)
    (L : GooseLocalGS etcdDistGF) (w : Robust.WalAbs) (dd : DA) (E : CoPset)
    (Cl : List LogEntry) (hU : (skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).armU Cl w dd) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    let hGD : HeapGS .hasLC etcdDistGF := ⟨G, Robust.atCtxD L⟩;
    ⊢ skelClb (memberClD c d bl).γ.cl Cl -∗
      WalU.RestW (memberWalLoc (memberNameD d i)) L w -∗
      RestDBwF (memberDataNU c d bl i) img eqD w L dd ={E}=∗
      ∃ (γw γd γf : GName) (g : DataGB),
        walAbsU γw (1 : Qp).half w ∗
        (WalU.FW (memberWalLoc (memberNameD d i)) L).walProbeU γw ∗
        (WalU.FW (memberWalLoc (memberNameD d i)) L).walInvU γw ∗
        WalU.PreW L γw ∗
        WalU.walUnlentU (hG := ⟨G, L⟩) γw ∗
        dataAbsU (hG := hGD) γd (1 : Qp).half dd ∗
        □ walBootPin (GF := etcdDistGF) γf w ∗
        dataStoreB (memberDataNU c d bl i) img eqD L g γd γf (walLbF (hG := hGD) (P := skelP) walOf γf) ∗
        dataTokB L g ∗
        CodeDB (memberDataNU c d bl i) img eqD L γd γf (walLbF (hG := hGD) (P := skelP) walOf γf) ∗
        token (GF := etcdDistGF) g.γpf := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  obtain ⟨-, hdf⟩ := memberDataNU_paths c d bl i Hd
  obtain ⟨hno, -, -⟩ := armU_noRecord_img (memberClD c d bl).γ.cl Cl w dd hU
  have hu : w = .none ∨ ∃ md m, w = .made md [] m := walOf_hist_nil.1 hno
  simp only [WalU.FW, WalU.PreW, WalU.RestW]
  iintro #Hcl Hw Hd0
  imod WalU.walU_alloc (memberWalLoc (memberNameD d i)) w E hu $$ Hw with ⟨%γw, Hwa, Hpr, Hwi, Hpw, HU⟩
  imod dataAllocB (memberDataNU c d bl i) img eqD L E w dd Cl etcd_theFs hdf hU $$ Hd0 [Hcl]
    with ⟨%γd, %γf, %g, Hda, #Hwb, #HDS, Htok, Hcode, Hpf⟩
  · iunfold skelClb at Hcl; iunfold skelClb; simp only [memberDataNU]; iexact Hcl
  imodintro
  iexists γw, γd, γf, g
  isplitl [Hwa]; · iunfold walAbsU; iunfold walAbsU at Hwa; iexact Hwa
  iframe Hpr Hwi Hpw Hda Hwb HDS Htok Hcode Hpf
  iunfold WalU.walUnlentU at HU
  iunfold WalU.walUnlentU
  iexact HU

end memberAlloc

end Skel
end etcd_dist
end EtcdGrove
end Perennial
