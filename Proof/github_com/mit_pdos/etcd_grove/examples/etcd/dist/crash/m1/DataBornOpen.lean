/-
The born data store's open at rest (D1 (b), kveq HANDOFF "2026-12-12 (late)"; ledger 2026-12-12 "`ImgR.Specs.dataOpen`
takes the committed bound", E #92): `ImgR.Specs.dataOpen`'s step on `RestD`'s born arm `RestDB`.

* `restCB_facts`: what the open reads off `RestDB`'s core: the durable data `D`, its certificate, and the saved
  fragments of the received images (`snapDirRawM_savedE`).
* `dataOpenB`: from `RestDB` at the provenance `d.prov`, the committed bound `skelClb c.γ.cl Cl` of which the durable
  data is an image, and the abstract state's half, the born store (`dataStoreB`, its token `dataTokB`, code's
  `CodeDB`) at fresh names `g` and a floor `γf` allocated at the durable data's stored index (`gnAtB g γf`), and the
  certificates `SDK (srvSnapSd c.γsd γf) j` of the records `A` the store certifies (`dbOK`: the durable data at or
  above `j`, or a received image at `j`). (G5 shape (B), ledger 3c2c6399c1c, step 2) It also pins the at-rest WAL `w`
  it is given: the boot pin `walBootPin γf w` (`skel/WalBootPin.lean`; its ghost variable `γB` is among `g`'s names,
  so `γf` carries it), the realization's `R.WB` instance, which the keep's `walOpen` reads back. The store is at `WLb γf` for a floor-indexed `WLb`, the inherited provenance's
  bound derived from the pin after it is allocated (audit finding 2, ledger 7af8890ff93; `provLb_of_boot`,
  `dataOpenB_boot`). The crash law (`dataCrash`) is D1 (c)'s; the unborn arm waits on K1's
  `DataAbs.born` (ledger 37ff906e51).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Skel.Model (Img)

section reg
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- An empty registry (`Robust.dataReg_alloc` at a map allocated beforehand: the names of a store's registries are
fixed before the floor that carries them, `gnAtB`, and the registries' handles name the floor). -/
theorem dataReg_emptyB {A : Type} [Pos.Countable A] (γ : GName) (H : A → IProp GF) :
    ghostMapAuth (GF := GF) (K := Nat) (V := A) γ 1 ∅ ⊢ Robust.dataReg γ H := by
  iintro Ha
  unfold Robust.dataReg
  iexists 0, ∅
  iframe Ha
  isplitr
  · ipureintro; intro k _; rfl
  iapply BigSepM.bigSepM_empty.2; iempintro

end reg

section openB
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`restCB`'s removal row along a map** (`snapDirRawM_monoRm`): the open turns `RestDB`'s removal law into its live
form (`rmLiveB_of_law`). -/
theorem restCB_mono (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (Rm Rm' : w64 → IProp GF)
    (L : GooseLocalGS GF) (γR γM : GName) (d : DA) :
    ⊢ □ (∀ k, Rm k -∗ Rm' k) -∗ restCB c eqD r Rm L γR γM d -∗ restCB c eqD r Rm' L γR γM d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hm H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #HpR, #HpM, #H1, #H2, #H3, Hcd, Htd,
    Hcm, Htm, Hsc, Hdbn, Hfile, #Hcert, Hraw, Hroot⟩
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) Rm Rm' M E
    $$ Hm Hraw
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
  iframe HpR HpM H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hfile Hcert Hraw Hroot
  ipureintro; exact hf

/-- **What the open reads off `RestDB`'s core**: the durable data, its certificate at `r`, and for each received
image a saved fragment at its index (the raw directory's `□ (E !! k ≠ none → snapSaved k)`). -/
theorem restCB_facts (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (r : Option Nat) (Rm : w64 → IProp GF)
    (L : GooseLocalGS GF) (γR γM : GName) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    restCB c eqD r Rm L γR γM d ⊢ restCB c eqD r Rm L γR γM d ∗ ∃ D : backend.Data, ⌜d.db = some D⌝ ∗ dbCertS c.γ r D ∗
      □ (∀ (j : Nat) (D' : backend.Data), ⌜d.snaps !! j = some D'⌝ →
        ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved c.γsd k) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E, %hf, #HpR, #HpM, #H1, #H2, #H3, Hcd, Htd,
    Hcm, Htm, Hsc, Hdbn, Hfile, #Hcert, Hraw, Hroot⟩
  icases snapCrash.snapDirRawM_savedE R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) Rm M E
    $$ Hraw with ⟨Hraw, #HE⟩
  obtain ⟨hcd, hn1, hn2, hn3, hleft, hdb, hdbf, hsn, hsc⟩ := hf
  isplitl [Hcd Htd Hcm Htm Hsc Hdbn Hfile Hraw Hroot]
  · iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i, hd, hm, hs, D, M, E
    iframe HpR HpM H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hfile Hcert Hraw Hroot
    ipureintro; exact ⟨hcd, hn1, hn2, hn3, hleft, hdb, hdbf, hsn, hsc⟩
  iexists D
  iframe Hcert
  isplitr; · ipureintro; exact hdb
  iintro !> %j %D' %hj
  obtain ⟨k, D'', hk, hE, -, -⟩ := hsn j D' hj
  iexists k
  isplitr; · ipureintro; exact hk
  iapply HE $$ %k %hE

/-- **The born store opened at rest** (`ImgR.Specs.dataOpen`'s step on `RestD`'s born arm; see the module docstring):
the body at `rest` with the payload at the durable data `D` (`dsKBF … D D`: the committed bound `Cl` of which `D` is an
image, `D`'s certificate, the floor `γf` at `D`'s stored index), the handles `dataHandB` (`restCB_split`'s, and the
empty registries), the view's other half in `CodeDB`; and each record of `A` certified at `γf` (`SDK (srvSnapSd …)`:
the floor's lower bound, or a received image's saved fragment). (Coordinator 2026-12-12, option (A)) The caller's
`WLb γf` covers, besides the provenance, every index the at-rest WAL `w`'s durable commit reaches (`walDurCommitGe`):
the removal law `rmLawW w d` of `RestDB` becomes the body's live form `rmLiveB (WLb γf) d` (`rmLiveB_of_law`). -/
theorem dataOpenB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : List Nat) (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j ∈ A, (∀ D, d.db = some D → j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDB c img eqD d.prov w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ γf, walBootPin γf w -∗
        □ ∀ j, ⌜d.prov = some j ∨ Skel.Model.walDurCommitGe (walOf w) j⌝ -∗ WLb γf j) ={E}=∗
      ∃ (γf : GName) (g : DataGB), (□ ∀ j, ⌜j ∈ A⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ dataStoreB c img eqD L g γd γf (WLb γf) ∗ dataTokB L g ∗
        CodeDB c img eqD L γd γf (WLb γf) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr #Hcl Hd #HwlbF
  iunfold RestDB at Hr
  imod restCB_split c img eqD d.prov (rmLawW w d) L d $$ Hr with ⟨%γR, %γM, Hc, #Hh⟩
  icases restCB_facts c eqD d.prov (rmLawW w d) L γR γM d $$ Hc with ⟨Hc, %D, %hD, #Hcert, #Hsav⟩
  iunfold restCB at Hc
  icases Hc with ⟨%hpr, Hc⟩
  have hren : d.ren = none := hpr.2
  ihave Hc : restCB c eqD d.prov (rmLawW w d) L γR γM d $$ [Hc]
  · iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexact Hc
  ihave #Hc0 := dbCertS_dbCert c.γ d.prov D $$ Hcert
  imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
  imod ghostVar_alloc (GF := GF) BornPh.rest with ⟨%γv, Hv⟩
  icases (ghostVar_split_half (GF := GF) γv 1 BornPh.rest).1 $$ Hv with ⟨Hv1, Hv2⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := w64 × backend.Data) with ⟨%γI, HI⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Ino × backend.Data × GName × Option Nat) with ⟨%γO, HO⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat)
    (V := GName × Ino × Option Nat × GName × GName × GName × GName) with ⟨%γK, HK⟩
  -- (G5 shape (B), step 2) the boot pin of the at-rest WAL, its name carried by `γf`
  imod walBootPin_alloc (GF := GF) w with ⟨%γB, #HB⟩
  imod mono_nat_own_alloc_strong (GF := GF) (gnAtB ⟨γt, γv, γR, γM, γI, γO, γK, γB⟩) (uint.nat (metaIdx D))
    (gnAtB_infinite _) with ⟨%γf, %hg, Hauth, #Hlb⟩
  -- (audit finding 2, ledger 7af8890ff93) the pin exists at `γf` now: the inherited provenance's `WLb γf`
  ihave #HBf : walBootPin γf w $$ []
  · iapply walBootPin_of w (by obtain ⟨k, hk⟩ := hg; exact ⟨_, k, hk⟩) $$ HB
  ihave #Hwlb := HwlbF $$ %γf HBf
  -- (option (A)) the removal law beside `w` into its live form at `WLb γf`
  ihave Hc := restCB_mono c eqD d.prov (rmLawW w d) (rmLiveB (WLb γf) d) L γR γM d $$ [] Hc
  · iapply (rmLiveB_of_law (WLb γf) w d d (fun _ h => h))
    iintro !> %j %hj
    iapply Hwlb
    ipureintro; exact .inr hj
  ihave HI := dataReg_emptyB γI (imgHB img L) $$ HI
  ihave HO := dataReg_emptyB γO (recHB c L γf) $$ HO
  ihave HK := dataReg_emptyB γK (runHB c img L γf) $$ HK
  imod inv_alloc dataHNB E (dataHBB c img L γf ⟨γt, γv, γR, γM, γI, γO, γK, γB⟩) $$ [HI HO HK] with #Hreg
  · inext
    iunfold dataHBB
    iframe HI HO HK
  ihave Hpay : dsKBF c γf d.prov D D $$ [Hauth]
  · iunfold dsKBF
    isplitr
    · iunfold dsKB
      iexists Cl
      iframe Hcl Hc0
      isplitr; · ipureintro; exact ⟨hImg D hD, hImg D hD, Nat.le_refl _⟩
      iintro %h; exact absurd rfl h
    · iunfold bornFloor
      iexists uint.nat (metaIdx D)
      iframe Hauth
      ipureintro; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  imod inv_alloc dataBN E iprop(dataRepB c eqD L ⟨γt, γv, γR, γM, γI, γO, γK, γB⟩ γd γf (WLb γf) ∨
      (crashed (hC := (Robust.atCtxD L).goose_crashGS) ∗ token γt)) $$ [Hd Hv1 Hc Hpay] with #Hinv
  · inext
    ileft
    iunfold dataRepB
    iexists d
    iframe Hd
    isplitr
    · rw [hren]; simp only [optLb]; ipureintro; trivial
    isplitr
    · rcases hp : d.prov with _ | j
      · simp only [optLb]; ipureintro; trivial
      · simp only [optLb]; iintro !>; iapply Hwlb; ipureintro; exact .inl rfl
    iexists BornPh.rest
    iframe Hv1
    isimp only [dataBodyB]
    isplitl [Hc]
    · iexact Hc
    iexists D
    iframe Hpay
    ipureintro; exact hD
  ihave #HDS : dataStoreB c img eqD L ⟨γt, γv, γR, γM, γI, γO, γK, γB⟩ γd γf (WLb γf) $$ []
  · iunfold dataStoreB
    iframe Hinv
    isplitr; · ipureintro; exact ⟨hg, hfs, hdf⟩
    iunfold dataHandB
    iframe Hh Hreg
  imodintro
  iexists γf, ⟨γt, γv, γR, γM, γI, γO, γK, γB⟩
  iframe HDS
  isplitr
  · iintro !> %j %hj
    iunfold Robust.SDK
    iright
    rcases hA j hj with h | h
    · have hj' : j ≤ uint.nat (metaIdx D) := h D hD
      have hx : uint.nat (W64 (j : Int)) = j := by
        have : uint.nat (metaIdx D) < 2 ^ 64 := by word
        word
      iexists W64 (j : Int)
      isplitr; · ipureintro; exact hx
      iintro !>
      iunfold bkImage.srvSnapSd
      iright
      rw [hx]
      iapply monoNatLbOwn_le j hj' $$ Hlb
    · obtain ⟨D', hD'⟩ := Option.ne_none_iff_exists'.mp h
      icases Hsav $$ %j %D' %hD' with ⟨%k, %hk, #Hs⟩
      iexists k
      isplitr; · ipureintro; exact hk
      iintro !>
      iunfold bkImage.srvSnapSd
      ileft
      iexact Hs
  isplitr; · iintro !>; iexact HBf
  isplitl [Htok]
  · iunfold dataTokB
    iexact Htok
  iunfold CodeDB
  iexists ⟨γt, γv, γR, γM, γI, γO, γK, γB⟩
  iframe HDS Hv2

/-- **The inherited provenance's `WLb` from the boot pin** ((b); ledger 7af8890ff93, audit finding 2; I-S, I-W):
`WLb`'s boot disjunct (`hboot`: a pin of the at-rest WAL `w` gives `WLb γf j` for every `j` the pinned WAL's durable
commit reaches, `Pw j`), the open's facts of the provenance (`hp`, from `WDOk`) and the pinned WAL's durable commit
(`hw`: `Pw` covers it, option (A)'s removed indices) give `dataOpenB`'s premise, for every floor `γf` the open may
allocate. -/
theorem provLb_of_boot (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs) (prov : Option Nat) (Pw : Nat → Prop)
    (hboot : ∀ γf j, Pw j → ⊢ walBootPin (GF := GF) γf w -∗ WLb γf j) (hp : ∀ j, prov = some j → Pw j)
    (hw : ∀ j, Skel.Model.walDurCommitGe (walOf w) j → Pw j) :
    ⊢ □ ∀ γf, walBootPin (GF := GF) γf w -∗
      □ ∀ j, ⌜prov = some j ∨ Skel.Model.walDurCommitGe (walOf w) j⌝ -∗ WLb γf j := by
  iintro !> %γf #HB !> %j %hj
  iapply hboot γf j (hj.elim (hp j) (hw j)) $$ HB

/-- **`dataOpenB` through the boot pin** ((b)): `dataOpenB` with its provenance premise from `provLb_of_boot`. -/
theorem dataOpenB_boot (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : List Nat) (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs) (Pw : Nat → Prop)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j ∈ A, (∀ D, d.db = some D → j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hboot : ∀ γf j, Pw j → ⊢ walBootPin (GF := GF) γf w -∗ WLb γf j) (hp : ∀ j, d.prov = some j → Pw j)
    (hw : ∀ j, Skel.Model.walDurCommitGe (walOf w) j → Pw j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDB c img eqD d.prov w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d ={E}=∗
      ∃ (γf : GName) (g : DataGB), (□ ∀ j, ⌜j ∈ A⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ dataStoreB c img eqD L g γd γf (WLb γf) ∗ dataTokB L g ∗
        CodeDB c img eqD L γd γf (WLb γf) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd
  iapply dataOpenB c img eqD L E γd d Cl A WLb w hfs hdf hImg hA $$ Hr Hcl Hd
  iapply provLb_of_boot WLb w d.prov Pw hboot hp hw

/-- **The inherited case, exercised** (audit finding 2's test): at an inherited provenance `d.prov = some j`, with a
`WLb` that holds only of a pinned floor at the provenance and the pinned WAL's durable commit (`walBootPin γf w ∗
⌜k = j ∨ walDurCommitGe (walOf w) k⌝`), the open goes through: the bound is built from the pin the open allocates. -/
example (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : List Nat) (w : Robust.WalAbs) (j : Nat) (hprov : d.prov = some j)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j ∈ A, (∀ D, d.db = some D → j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDB c img eqD d.prov w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d ={E}=∗
      ∃ (γf : GName) (g : DataGB),
        dataStoreB c img eqD L g γd γf
          (fun k => iprop(walBootPin (GF := GF) γf w ∗ ⌜k = j ∨ Skel.Model.walDurCommitGe (walOf w) k⌝)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd
  imod dataOpenB_boot c img eqD L E γd d Cl A
    (fun γf k => iprop(walBootPin (GF := GF) γf w ∗ ⌜k = j ∨ Skel.Model.walDurCommitGe (walOf w) k⌝)) w
    (fun k => k = j ∨ Skel.Model.walDurCommitGe (walOf w) k) hfs hdf hImg hA
    (fun γf k hk => by iintro #HB; iframe HB; ipureintro; exact hk)
    (fun k hk => by rw [hprov] at hk; exact .inl (Option.some.inj hk).symm) (fun k hk => .inr hk) $$ Hr Hcl Hd
    with ⟨%γf, %g, -, -, HDS, -, -⟩
  imodintro
  iexists γf, g
  iexact HDS

end openB

end Skel
end etcd_dist
end EtcdGrove
end Perennial
