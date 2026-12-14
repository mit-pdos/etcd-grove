/-
The born data store's open at rest (D1 (b), kveq HANDOFF "2026-12-12 (late)"; ledger 2026-12-12 "`ImgR.Specs.dataOpen`
takes the committed bound", E #92): `ImgR.Specs.dataOpen`'s step on `RestD`'s born arm `RestDB`.

* `restCB_facts`: what the open reads off `RestDBw`'s core: the held data's certificate, and the saved
  fragments of the received images (`snapDirRawM_savedE`).
* `dataOpenB`: from `RestDBw` beside the at-rest WAL `w` (ledger 42423a0f48c: any depth, `d.db` possibly `none`; the
  data's boot-window bit allocated open at `noRecord w`, the fresh path's alloc, closed otherwise), the committed bound `skelClb c.γ.cl Cl` of which the durable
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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorReg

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

/-- (42423a0f48c) **`dbRowP` along its guard.** -/
theorem dbRowP_mono (c : DataNU) {o o' : Prop} (ho : o → o') (L : GooseLocalGS GF) (hs : NamesH) (d : DA) :
    dbRowP c o L hs d ⊢ dbRowP c o' L hs d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  unfold dbRowP
  cases d.db with
  | none => exact .rfl
  | some D =>
    simp only [orow_some]
    iintro ⟨%i, %hi, Hf, #Hc⟩
    iexists i
    iframe Hf
    isplitr; · ipureintro; exact hi
    iapply dbCertP_mono c.γ ho d.prov D $$ Hc

/-- (42423a0f48c) **`dbRowP`'s certificate**, persistent. -/
theorem dbRowP_cert (c : DataNU) (o : Prop) (L : GooseLocalGS GF) (hs : NamesH) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dbRowP c o L hs d ⊢ dbRowP c o L hs d ∗ □ ∀ D : backend.Data, ⌜d.db = some D⌝ → dbCertP c.γ o d.prov D := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  unfold dbRowP
  cases hdb : d.db with
  | none =>
    simp only [orow_none]
    iintro H
    iframe H
    iintro !> %D %hD
    exact absurd hD (by simp)
  | some D =>
    simp only [orow_some]
    iintro ⟨%i, %hi, Hf, #Hc⟩
    isplitl [Hf]
    · iexists i
      iframe Hf Hc
      ipureintro; exact hi
    iintro !> %D' %hD'
    cases hD'
    iexact Hc

/-- (42423a0f48c) **`restCB` along its guard and its removal row** (`snapDirRawM_monoRm`, `dbRowP_mono`): the open turns
`RestDBw`'s guard `noRecord w` into the data's bit and its removal law into its live form (`rmLiveB_of_law`). -/
theorem restCB_mono (c : DataNU) (eqD : backend.Data → backend.Data → Prop) {o o' : Prop} {W W' : Ino × NamesH → Option NamesH → Prop} (ho : o → o')
    (hW : ∀ s u, W s u → W' s u) (Rm Rm' : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA) :
    ⊢ □ (∀ k, Rm k -∗ Rm' k) -∗ restCB c eqD o W Rm L γR γM d -∗ restCB c eqD o' W' Rm' L γR γM d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hm H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R, jd, hd, om, os, M, E
  iframe HpR HpM Hl0 Hl1 Hroot
  isplitr; · ipureintro; exact hf
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    isimp only [orow_none]
    icases Hos with ⟨%hME, Ha⟩
    iframe Ha
    ipureintro; exact ⟨hME.1, hME.2.1, fun s => hW _ _ (hME.2.2 s)⟩
  isimp only [orow_some] at Hos
  isimp only [orow_some]
  icases Hos with ⟨%u, %n, ⟨%hu, %hss⟩, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) Rm Rm' M E
    $$ Hm Hraw
  ihave Hdbr := dbRowP_mono c ho L s.2 d $$ Hdbr
  iexists u, n
  iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
  ipureintro; exact ⟨hW _ _ hu, hss⟩

/-- **What the open reads off `RestDBw`'s core**: the held data's certificate at the guard, and for each received
image a saved fragment at its index (the raw directory's `□ (E !! k ≠ none → snapSaved k)`; no image without the
snapshot directory). -/
theorem restCB_facts (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF)
    (L : GooseLocalGS GF) (γR γM : GName) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    restCB c eqD o W Rm L γR γM d ⊢ restCB c eqD o W Rm L γR γM d ∗
      (□ ∀ D : backend.Data, ⌜d.db = some D⌝ → dbCertP c.γ o d.prov D) ∗
      □ (∀ (j : Nat) (D' : backend.Data), ⌜d.snaps !! j = some D'⌝ →
        ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved c.γsd k) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  obtain ⟨hrd, hmo, hne, hsn⟩ := hf
  rcases os with _ | s
  · have hdb : d.db = none := Classical.byContradiction fun h => hne (.inl h) rfl
    have hs0 : d.snaps = ∅ := Classical.byContradiction fun h => hne (.inr h) rfl
    isplitl
    · iunfold restCB
      isplitr; · ipureintro; exact hpr
      iexists R, jd, hd, om, none, M, E
      iframe HpR HpM Hl0 Hl1 Hos Hroot
      ipureintro; exact ⟨hrd, hmo, hne, hsn⟩
    isplitr
    · iintro !> %D %hD
      exact absurd hD (by simp [hdb])
    · iintro !> %j %D' %hj
      exact absurd hj (by simp [hs0])
  isimp only [orow_some] at Hos
  icases Hos with ⟨%u, %n, %hss, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  icases snapCrash.snapDirRawM_savedE R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) Rm M E
    $$ Hraw with ⟨Hraw, #HE⟩
  icases dbRowP_cert c o L s.2 d $$ Hdbr with ⟨Hdbr, #Hcert⟩
  isplitl [Hl0 Hl1 Hsc Hdbn Hdbr Hraw Hroot]
  · iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some s, M, E
    iframe HpR HpM Hl0 Hl1 Hroot
    isplitr; · ipureintro; exact ⟨hrd, hmo, hne, hsn⟩
    isimp only [orow_some]
    iexists u, n
    iframe Hcl Hsp Hsc Hdbn Hdbr Hraw
    ipureintro; exact hss
  iframe Hcert
  iintro !> %j %D' %hj
  obtain ⟨k, D'', hk, hE, -, -⟩ := hsn.1 j D' hj
  iexists k
  isplitr; · ipureintro; exact hk
  iapply HE $$ %k %hE

/-- (42423a0f48c) **The `rest` arm's payload at the open**: `dsKBF` at the held data (its committed bound `Cl`, its
certificate, the floor at `f0`, its stored index), or the floor's authority alone when `d` holds no backend. -/
theorem bornPay_alloc (c : DataNU) (L : GooseLocalGS GF) (γf : GName) (d : DA) (Cl : List LogEntry) (f0 : Nat)
    (z : Prop) (hf0 : ∀ D, d.db = some D → f0 ≤ uint.nat (metaIdx D)) (hz : z → f0 = 0)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ skelClb c.γ.cl Cl -∗ (□ ∀ D : backend.Data, ⌜d.db = some D⌝ → dbCert c.γ d.prov D) -∗
      floorAuth (GF := GF) γf f0 -∗
      orow d.db (fun D => dsKBFZ c γf z d.prov D D) iprop(∃ f : Nat, floorAuth γf f ∗ ⌜z → f = 0⌝) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  have hf0' := hf0
  have hImg' := hImg
  cases hdb : d.db with
  | none =>
    simp only [orow_none]
    iintro - - Hauth
    iexists f0; iframe Hauth; ipureintro; exact hz
  | some D =>
    simp only [orow_some]
    iintro #Hcl #Hcert Hauth
    ihave #Hc0 := Hcert $$ %D %rfl
    have e := hf0' D hdb
    iunfold dsKBFZ
    isplitr
    · iunfold dsKB
      iexists Cl
      iframe Hcl Hc0
      isplitr; · ipureintro; exact ⟨hImg' D hdb, hImg' D hdb, Nat.le_refl _⟩
      iintro %h; exact absurd rfl h
    · iunfold bornFloorZ
      iexists f0
      iframe Hauth
      ipureintro; exact ⟨e, e, hz⟩

/-- **The rest form `rmLawWN NR` becomes the live form `rmLiveB γf W` at the open**: given `W` covering
both every synced durable-commit index of `w` and `NR w`, plus `hOpenNR : NR w ⊢ ⌜¬ noRecord w⌝` (discharged by
the restart premise `¬ noRecord w`, or `False.elim` on clean `RestDBwF`). -/
theorem rmLiveB_of_lawSN (γf : GName) (W : Nat → IProp GF) (NR : Robust.WalAbs → IProp GF)
    (w : Robust.WalAbs) [Persistent (NR w)] (d : DA) (f0 : Nat)
    (hf0 : ∀ D, d.db = some D → ¬ noRecord w → f0 = uint.nat (metaIdx D)) (hdbw : d.db = none → noRecord w)
    (hOpenNR : NR w ⊢ ⌜¬ noRecord w⌝) :
    monoNatLbOwn (GF := GF) γf f0 ∗
      (□ ∀ j, ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝ -∗ W j) ∗
      (□ ∀ j, NR w -∗ W j) ⊢
      □ ∀ k, rmLawWN (GF := GF) NR w d k -∗ rmLiveB γf W k := by
  iintro ⟨#Hlb, #Hb, #Hnr⟩ !> %k Hl
  iunfold rmLawWN at Hl
  icases Hl with ⟨%hf, (⟨%hsy, %hd⟩ | #Hn)⟩
  · cases hdb : d.db with
    | none => exact absurd hsy (not_walSyncedIn_of_nil (hdbw hdb))
    | some D =>
      have hnr : ¬ noRecord w := fun h => not_walSyncedIn_of_nil h hsy
      ihave #Hk := Hb $$ %(rmAt k) %(⟨hd, fun _ => walSyncedIn_pos hsy⟩)
      have hle : uint.nat k ≤ f0 := by rw [hf0 D hdb hnr]; exact hf D hdb
      iunfold rmLiveB
      iframe Hk
      iapply monoNatLbOwn_le (uint.nat k) hle $$ Hlb
  · ihave %hnr := hOpenNR $$ Hn
    cases hdb : d.db with
    | none => exact absurd (hdbw hdb) hnr
    | some D =>
      ihave #Hk : □ W (rmAt k) $$ []
      · iintro !>; iapply Hnr $$ %(rmAt k) Hn
      have hle : uint.nat k ≤ f0 := by rw [hf0 D hdb hnr]; exact hf D hdb
      iunfold rmLiveB
      iframe Hk
      iapply monoNatLbOwn_le (uint.nat k) hle $$ Hlb

/-- **The rest form becomes the live form at the open, with the synced-WAL premise** (for `walLbF` at `noRecord w`,
where `walDurCommitGe (walOf w) j` holds vacuously while `rmLawW` already carries `walSyncedIn (walOf w)`). -/
theorem rmLiveB_of_lawS (γf : GName) (WLb : Nat → IProp GF) (w : Robust.WalAbs) (d : DA) (f0 : Nat)
    (hf0 : ∀ D, d.db = some D → ¬ noRecord w → f0 = uint.nat (metaIdx D)) (hdbw : d.db = none → noRecord w) :
    monoNatLbOwn (GF := GF) γf f0 ∗
      (□ ∀ j, ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝ -∗ WLb j) ⊢
      □ ∀ k, rmLawW (GF := GF) w d k -∗ rmLiveB γf WLb k := by
  iintro ⟨#Hlb, #Hb⟩
  iapply rmLiveB_of_lawSN γf WLb (fun _ => iprop(False)) w d f0 hf0 hdbw (by iintro %hF; exact hF.elim)
  iframe Hlb Hb
  iintro !> %_ %hF; exact hF.elim

/-- Allocate `γf` carrying both `DataGB.code g` (`gnAtB g γf`) and a fresh pending WAL-keep slot (`walPinPend γf`). -/
theorem alloc_gnAtB_pin (g : DataGB) (f0 : Nat) :
    ⊢ |==> ∃ γf : GName, ⌜gnAtB g γf⌝ ∗ monoNatAuthOwn (GF := GF) γf 1 f0 ∗
        monoNatLbOwn (GF := GF) γf f0 ∗ walPinPend (GF := GF) γf := by
  iintro
  imod walPinPend_alloc (GF := GF) with ⟨%γp, Hpend0⟩
  imod mono_nat_own_alloc_strong (GF := GF) (fun γf => ∃ k, γf = gnEnc g.code (gnEnc γp k)) f0
      (pinAtF_infinite_at g.code γp) with ⟨%γf, %hgp, Hauth, #Hlb⟩
  have hg : gnAtB g γf := by obtain ⟨k, hk⟩ := hgp; exact ⟨gnEnc γp k, hk⟩
  have hpin : pinAtF γf γp := by obtain ⟨k, hk⟩ := hgp; exact ⟨g.code, k, hk⟩
  ihave Hpend : walPinPend (GF := GF) γf $$ [Hpend0]
  · iapply walPinPend_of hpin $$ Hpend0
  imodintro
  iexists γf
  isplitr; · ipureintro; exact hg
  iframe Hauth Hlb Hpend

/-- **The born store opened at rest with non-return alternative `NR`** (`dataOpenB_pin_raw` generalized to
`RestDBwN ... NR` and a caller-supplied bound `W` covering both the WAL's durable-commit indices / provenance and
`NR w`, e.g. `W* γf j := WLb γf j ∨ NRB γf`). -/
theorem dataOpenB_pin_rawN (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (W : GName → Nat → IProp GF)
    (NR : Robust.WalAbs → IProp GF) (w : Robust.WalAbs) [Persistent (NR w)]
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w))
    (hOpenNR : NR w ⊢ ⌜¬ noRecord w⌝) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwFN c img eqD NR w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ γf, walBootPin γf w -∗
        (□ ∀ j, ⌜d.prov = some j ∨
          (Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))⌝ -∗ W γf j) ∗
        (□ ∀ j, NR w -∗ W γf j)) ={E}=∗
      ∃ (γf : GName) (g : DataGB), ⌜gnAtB g γf⌝ ∗
        (□ ∀ j, ⌜A j⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ □ (⌜¬ noRecord w⌝ → bootClosed g.γb) ∗
        dataStoreB c img eqD L g γd γf (W γf) ∗ dataTokB L g ∗
        ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        ghostVar g.γpv (1 : Qp).half (d.prov, d.db) ∗
        (⌜¬ noRecord w⌝ ∨ token g.γpf) ∗ walPinPend γf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro HrF #Hcl Hd #HwlbF
  iunfold RestDBwFN at HrF
  icases HrF with ⟨Hr, Hfl⟩
  iunfold floorRestWN at Hfl
  icases Hfl with ⟨%γp, HretArm, Hfreg⟩
  iunfold RestDBwN at Hr
  imod restCB_split c img eqD (noRecord w) noWin (rmLawWN NR w d) L d $$ Hr with ⟨%γR, %γM, Hc, #Hh⟩
  icases restCB_facts c eqD (noRecord w) noWin (rmLawWN NR w d) L γR γM d $$ Hc with ⟨Hc, #Hcert, #Hsav⟩
  iunfold restCB at Hc
  icases Hc with ⟨%hpr, Hc⟩
  have hren : d.ren = none := hpr.2
  ihave Hc : restCB c eqD (noRecord w) noWin (rmLawWN NR w d) L γR γM d $$ [Hc]
  · iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexact Hc
  ihave #Hc0 : □ ∀ D : backend.Data, ⌜d.db = some D⌝ → dbCert c.γ d.prov D $$ []
  · iintro !> %D %hD
    iapply (dbCertP_true c.γ (o := True) trivial d.prov D).1
    iapply dbCertP_mono c.γ (o := noRecord w) (fun _ => trivial) d.prov D
    iapply Hcert $$ %D %hD
  -- (42423a0f48c, Data/K1 step 4) the data's stage: the boot rest beside a WAL with no record, closed beside one with a
  -- record
  obtain ⟨n0, hn0, hn2⟩ : ∃ n0 : Nat, (n0 = 0 ↔ noRecord w) ∧ (n0 = 0 ∨ n0 = 3) := by
    by_cases h : noRecord w
    · exact ⟨0, by simp [h], .inl rfl⟩
    · exact ⟨3, by simp [h], .inr rfl⟩
  imod mono_nat_own_alloc (GF := GF) n0 with ⟨%γb, Hbit, #Hblb⟩
  ihave #Hclosed : □ (⌜¬ noRecord w⌝ → bootClosed γb) $$ []
  · iintro !> %hw
    iunfold bootClosed
    have h1 : 3 ≤ n0 := by have := mt hn0.1 hw; omega
    iapply monoNatLbOwn_le 3 h1 $$ Hblb
  -- (Data/K1 step 4) `Finalize`'s token: returned at the boot rest, kept by the representation (with the stage's lower
  -- bound 2) beside a WAL with a record
  imod token_alloc (GF := GF) with ⟨%γpf, Hpf⟩
  ihave ⟨Hpf, Hpfo⟩ : preFinB γpf γb n0 ∗ (⌜¬ noRecord w⌝ ∨ token γpf) $$ [Hpf]
  · by_cases hw : noRecord w
    · have h0 : n0 = 0 := hn0.2 hw
      isplitr
      · iunfold preFinB; iright; ipureintro; omega
      · iright; iexact Hpf
    · have h1 : 3 ≤ n0 := by have := mt hn0.1 hw; omega
      isplitl
      · iunfold preFinB; ileft; iframe Hpf; iapply monoNatLbOwn_le 2 (by omega) $$ Hblb
      · ileft; ipureintro; exact hw
  imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
  imod ghostVar_alloc (GF := GF) (BornPh.rest none none) with ⟨%γv, Hv⟩
  icases (ghostVar_split_half (GF := GF) γv 1 (BornPh.rest none none)).1 $$ Hv with ⟨Hv1, Hv2⟩
  -- (decision (A'), ledger 461fb703ef8; I-F, I-S) the provenance's view, at `d.prov`: half the representation's, half code's
  imod ghostVar_alloc (GF := GF) (d.prov, d.db) with ⟨%γpv, Hpv⟩
  icases (ghostVar_split_half (GF := GF) γpv 1 (d.prov, d.db)).1 $$ Hpv with ⟨Hpv1, Hpv2⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := w64 × backend.Data) with ⟨%γI, HI⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Option GName × Ino × backend.Data × GName × Option Nat × GName) with ⟨%γO, HO⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat)
    (V := GName × Ino × Option Nat × GName) with ⟨%γK, HK⟩
  -- (ledger 303b2db0e62; I-S) the generation's snapshot directory's names, registered at the first `run`
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := GName × GName × GName) with ⟨%γS, HS⟩
  -- (ledger 87151a29347; I-S) the store's receipt map, recording the held images, its receipts persistent
  imod ghost_map_alloc (GF := GF) (rcOfSnaps d.snaps) with ⟨%γrc, Hrc, Hrcs⟩
  imod (show ([∗map] k ↦ v ∈ rcOfSnaps d.snaps, ghostMapElem (GF := GF) γrc k (DFrac.own 1) v) ⊢
      |==> [∗map] k ↦ v ∈ rcOfSnaps d.snaps, ghostMapElem (GF := GF) γrc k DFrac.discard v from by
    iintro H
    iapply BigSepM.bigSepM_bupd
    iapply BigSepM.bigSepM_impl $$ H
    iintro !> %k %v %_ H
    iapply ghostMapElem_persist $$ H) $$ Hrcs with #Hrcs
  -- (ledger d5730d0312c; I-S) the generation's taken-index map, empty
  imod ghost_map_alloc (GF := GF) (∅ : GMap w64 backend.Data) with ⟨%γT, HγT, -⟩
  -- (G5 shape (B), step 2) the boot pin of the at-rest WAL, its name carried by `γf`
  imod walBootPin_alloc (GF := GF) w with ⟨%γB, #HB⟩
  -- (ledger "The floor is 0 at the boot rest") the floor at the held data's stored index, 0 beside a WAL with no record
  obtain ⟨f0, hf0, hf0l, hz0⟩ : ∃ f0 : Nat, (∀ D, d.db = some D → ¬ noRecord w → f0 = uint.nat (metaIdx D)) ∧
      (∀ D, d.db = some D → f0 ≤ uint.nat (metaIdx D)) ∧ (noRecord w → f0 = 0) := by
    by_cases hw : noRecord w
    · exact ⟨0, fun _ _ h => absurd hw h, fun _ _ => Nat.zero_le _, fun _ => rfl⟩
    · exact ⟨(d.db.map fun D => uint.nat (metaIdx D)).getD 0, fun D h _ => by simp [h],
        fun D h => by simp [h], fun h => absurd h hw⟩
  let g : DataGB := ⟨γt, γv, γR, γM, γI, γO, γK, γB, γb, γpf, γrc, γS, γT, γpv⟩
  imod alloc_gnAtB_pin (GF := GF) g f0
      with ⟨%γf, %hg, Hauth, #Hlb, Hpend⟩
  -- (audit finding 2, ledger 7af8890ff93) the pin exists at `γf` now: the inherited provenance's `WLb γf`
  have hrc : rcAtF γf γrc := gnAtB_rcAtF (g := g) hg
  ihave #HBf : walBootPin γf w $$ []
  · iapply walBootPin_of w (by obtain ⟨k, hk⟩ := hg; exact ⟨_, k, hk⟩) $$ HB
  icases HwlbF $$ %γf HBf with ⟨#Hwlb, #HnrW⟩
  -- (option (A)) the removal law beside `w` into its live form at `W γf`; (42423a0f48c) the guard into the bit's
  ihave Hc := restCB_mono c eqD (o := noRecord w) (o' := n0 < 3) (W := noWin) (W' := bornWin none n0)
    (fun h => by have := hn0.2 h; omega) (fun s u hu => by subst hu; exact bornWin_none n0 s) (rmLawWN NR w d)
    (rmLiveB γf (W γf)) L γR γM d $$ [] Hc
  · iapply (rmLiveB_of_lawSN γf (W γf) NR w d f0 hf0 hdbw hOpenNR)
    iframe Hlb HnrW
    iintro !> %j %hj
    iapply Hwlb
    ipureintro; exact .inr hj
  ihave HI := dataReg_emptyB γI (imgHB img L) $$ HI
  ihave HO := dataReg_emptyB γO (recSlotB c L γf γb) $$ HO
  ihave HK := dataReg_emptyB γK (runHB c L γf γb) $$ HK
  ihave HS := dataReg_emptyB γS (dirHB c img L γf (W γf)) $$ HS
  imod inv_alloc dataHNB E (dataHBB c img L γf (W γf) ⟨γt, γv, γR, γM, γI, γO, γK, γB, γb, γpf, γrc, γS, γT, γpv⟩) $$ [HI HO HK HS] with #Hreg
  · inext
    iunfold dataHBB
    iframe HI HO HK HS
  -- (I-S, I-W; WAL lead 79) the floor's positive-WAL witness: a positive `f0` is beside a record, synced at rest (`hsy`),
  -- the boot disjunct at the pinned `w`
  ihave Hauth : floorAuth γf f0 $$ [Hauth]
  · iunfold floorAuth; iframe Hauth
    iintro !> %hp
    have hw : ¬ noRecord w := fun h => by have := hz0 h; omega
    iunfold floorNz; ileft; iexists w; iframe HBf; ipureintro; exact walSyncedIn_pos (hsy hw)
  ihave Hpay := bornPay_alloc c L γf d Cl f0 (n0 = 0) hf0l (fun h => hz0 (hn0.1 h)) hImg $$ Hcl Hc0 Hauth
  imod inv_alloc dataBN E iprop(dataRepB c eqD L ⟨γt, γv, γR, γM, γI, γO, γK, γB, γb, γpf, γrc, γS, γT, γpv⟩ γd γf (W γf) ∨
      (crashed (hC := (Robust.atCtxD L).goose_crashGS) ∗ token γt)) $$ [Hd Hv1 Hpv1 Hc Hpay Hbit Hpf Hrc HγT] with #Hinv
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
      · simp only [optLb]; iintro !>; ileft; iapply Hwlb; ipureintro; exact .inl rfl
    isplitl [Hpv1]; · iexact Hpv1
    isplitl [Hrc]
    · iunfold recRowB
      iexists rcOfSnaps d.snaps
      iframe Hrc
      isplitr
      · iintro !> %k %hk
        cases e : (rcOfSnaps d.snaps) !! k with
        | none => exact absurd e hk
        | some u =>
          iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64) (v : Unit) =>
            ghostMapElem (GF := GF) γrc k DFrac.discard v) e) $$ Hrcs
      iintro !> %k %hk
      ileft; ipureintro; exact (rcOfSnaps_lookup d.snaps k).1 hk
    iexists n0
    -- (P1) the stage's two halves: the representation's and, at rest, the arm's
    have hsp := ((monoNatAuthOwn_fractional (GF := GF) γb n0).fractional (1 : Qp).half (1 : Qp).half)
    rw [Qp.half_add_half] at hsp
    icases hsp.1 $$ Hbit with ⟨Hbit, Hbit2⟩
    iframe Hbit Hpf
    iexists (BornPh.rest none none)
    iframe Hv1
    isplitl [HγT]
    · iunfold takeRowB
      iexists (∅ : GMap w64 backend.Data)
      iframe HγT
      iintro !> %k %hk
      exact absurd (GMap.lookup_empty k) hk
    isimp only [dataBodyB]
    iframe Hc Hpay Hbit2
    -- (Data/K1 step 4, lead 8) the fresh path's guard at the pinned WAL: the stage is 0 beside a WAL with no record
    iexists w
    iframe HBf
    ipureintro
    refine ⟨fun hw => .inl (hn0.2 hw), fun hdb => ⟨hn0.2 (hdbw hdb), hdbw hdb⟩, ?_, fun hw => walSyncedIn_pos (hsy hw)⟩
    intro h1
    by_cases hw : noRecord w
    · have := hn0.2 hw; omega
    · have := mt hn0.1 hw; omega
  -- (I-S; WAL lead 60 + T3 `NR` arm) the member's registry: the retired floor `γp` converts to `γf`
  -- (on the clean arm via `not_walSyncedIn_of_nil`; on the `NR w` arm via `hOpenNR`), `γf` is registered, and
  -- the registry goes into its invariant for the generation.
  ihave #Hc0h : □ ∀ j, ⌜j = 0 ∨ d.snaps !! j ≠ none⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j $$ []
  · iintro !> %j %hj
    iunfold Robust.SDK
    rcases hj with h0 | h
    · ileft; ipureintro; exact h0
    · iright
      obtain ⟨D', hD'⟩ := Option.ne_none_iff_exists'.mp h
      icases Hsav $$ %j %D' %hD' with ⟨%k, %hk, #Hs⟩
      iexists k
      isplitr; · ipureintro; exact hk
      iintro !>
      iunfold bkImage.srvSnapSd
      ileft
      isplitr
      · have hk' : d.snaps !! uint.nat k ≠ none := by rw [hk]; exact h
        iapply (rcOfSnaps_rec γrc γf d.snaps k hrc hk') $$ Hrcs
      · iexact Hs
  ihave #Hconv : floorConv c.γsd γp γf $$ [HretArm]
  · icases HretArm with (#Hret | ⟨#Hret, #Hnr⟩)
    · ihave #Hlbo : □ (∀ D, ⌜walSyncedIn (walOf w)⌝ → ⌜d.db = some D⌝ → monoNatLbOwn γf (uint.nat (metaIdx D))) $$ []
      · iintro !> %D %hp %hD
        rw [← hf0 D hD (fun h0 => not_walSyncedIn_of_nil h0 hp)]
        iexact Hlb
      iapply floorConv_ret (GF := GF) c.γsd γp γf d (walSyncedIn (walOf w)) $$ [Hret Hc0h Hlbo]
      iframe Hret Hc0h Hlbo
    · ihave %hnr := hOpenNR $$ Hnr
      ihave #Hlbo : □ (∀ D, ⌜True⌝ → ⌜d.db = some D⌝ → monoNatLbOwn γf (uint.nat (metaIdx D))) $$ []
      · iintro !> %D - %hD
        rw [← hf0 D hD hnr]
        iexact Hlb
      iapply floorConv_ret (GF := GF) c.γsd γp γf d True $$ [Hret Hc0h Hlbo]
      iframe Hret Hc0h Hlbo
  imod floorReg_open (GF := GF) E c.γr c.γsd γp γf $$ [Hfreg Hconv] with ⟨Hfreg, -⟩
  · iframe Hfreg Hconv
  imod floorInvB_alloc (GF := GF) E c.γr c.γsd γd γf $$ Hfreg with #Hfi
  ihave #HDS : dataStoreB c img eqD L ⟨γt, γv, γR, γM, γI, γO, γK, γB, γb, γpf, γrc, γS, γT, γpv⟩ γd γf (W γf) $$ []
  · iunfold dataStoreB
    iframe Hinv
    isplitr; · ipureintro; exact ⟨hg, hfs, hdf⟩
    iframe Hfi
    iunfold dataHandB
    iframe Hh Hreg
  imodintro
  iexists γf, ⟨γt, γv, γR, γM, γI, γO, γK, γB, γb, γpf, γrc, γS, γT, γpv⟩
  isplitr; · ipureintro; exact hg
  iframe HDS
  isplitr
  · iintro !> %j %hj
    iunfold Robust.SDK
    have hA' : j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D) ∧ ¬ noRecord w) ∨ d.snaps !! j ≠ none := by
      by_cases hw : noRecord w
      · rcases hA0 hw j hj with h | h
        · exact .inl h
        · exact .inr (.inr h)
      · rcases hA j hj with h | ⟨D, hD, h⟩ | h
        · exact .inl h
        · exact .inr (.inl ⟨D, hD, h, hw⟩)
        · exact .inr (.inr h)
    rcases hA' with h0 | ⟨D, hD, hj', hw⟩ | h
    · ileft; ipureintro; exact h0
    · iright
      have e := hf0 D hD hw
      have hx : uint.nat (W64 (j : Int)) = j := by
        have : uint.nat (metaIdx D) < 2 ^ 64 := by word
        word
      iexists W64 (j : Int)
      isplitr; · ipureintro; exact hx
      iintro !>
      iunfold bkImage.srvSnapSd
      iright
      rw [hx]
      iapply monoNatLbOwn_le j (by omega) $$ Hlb
    · iright
      obtain ⟨D', hD'⟩ := Option.ne_none_iff_exists'.mp h
      icases Hsav $$ %j %D' %hD' with ⟨%k, %hk, #Hs⟩
      iexists k
      isplitr; · ipureintro; exact hk
      iintro !>
      iunfold bkImage.srvSnapSd
      ileft
      isplitr
      · have hk' : d.snaps !! uint.nat k ≠ none := by rw [hk]; exact h
        iapply (rcOfSnaps_rec γrc γf d.snaps k hrc hk') $$ Hrcs
      · iexact Hs
  isplitr; · iintro !>; iexact HBf
  isplitr; · iexact Hclosed
  isplitl [Htok]
  · iunfold dataTokB
    iexact Htok
  isplitl [Hv2]
  · iexact Hv2
  isplitl [Hpv2]
  · iexact Hpv2
  isplitl [Hpfo]
  · iexact Hpfo
  iexact Hpend

/-- **The born store opened at rest** (clean specialization of `dataOpenB_pin_rawN` at `NR := False`). -/
theorem dataOpenB_pin_raw (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ γf, walBootPin γf w -∗
        □ ∀ j, ⌜d.prov = some j ∨
          (Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))⌝ -∗ WLb γf j) ={E}=∗
      ∃ (γf : GName) (g : DataGB), ⌜gnAtB g γf⌝ ∗
        (□ ∀ j, ⌜A j⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ □ (⌜¬ noRecord w⌝ → bootClosed g.γb) ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗ dataTokB L g ∗
        ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        ghostVar g.γpv (1 : Qp).half (d.prov, d.db) ∗
        (⌜¬ noRecord w⌝ ∨ token g.γpf) ∗ walPinPend γf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd #HwlbF
  ihave HrN := RestDBwF_to_N c img eqD (fun _ => iprop(False)) w L d $$ Hr
  iapply dataOpenB_pin_rawN c img eqD L E γd d Cl A WLb (fun _ => iprop(False)) w hfs hdf hImg hA hA0 hdbw hsy
      (by iintro %hF; exact hF.elim)
    $$ HrN Hcl Hd
  iintro !> %γf #HB
  isplitr
  · iapply HwlbF $$ %γf HB
  · iintro !> %_ %hF; exact hF.elim

/-- **`dataOpenB_pin_rawN` packaging `CodeDB`**, taking `(⌜WDOk (walOf w) (dataAOf d)⌝ ∨ NR w)` directly
and instantiating the store's bound at `W* γf j := WLb γf j ∨ NRw γf`. -/
theorem dataOpenB_boot_pinN (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (WLb : GName → Nat → IProp GF)
    (NR : Robust.WalAbs → IProp GF)
    (NRw : GName → IProp GF) (w : Robust.WalAbs) [Persistent (NR w)]
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w))
    (hOpenNR : NR w ⊢ ⌜¬ noRecord w⌝)
    (hboot : ∀ γf j, Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)) →
      ⊢ walBootPin (GF := GF) γf w -∗ WLb γf j)
    (hbootNR : ∀ γf, walBootPin (GF := GF) γf w ∗ NR w ⊢ NRw γf) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    let W : GName → Nat → IProp GF := fun γf j => iprop(WLb γf j ∨ NRw γf);
    ⊢ (⌜Skel.Model.WDOk (walOf w) (dataAOf d)⌝ ∨ NR w) -∗
      RestDBwFN c img eqD NR w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d ={E}=∗
      ∃ (γf : GName) (g : DataGB), ⌜gnAtB g γf⌝ ∗
        (□ ∀ j, ⌜A j⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ □ (⌜¬ noRecord w⌝ → bootClosed g.γb) ∗
        dataStoreB c img eqD L g γd γf (W γf) ∗ dataTokB L g ∗
        CodeDB c img eqD L γd γf (W γf) ∗ (⌜¬ noRecord w⌝ ∨ token g.γpf) ∗ walPinPend γf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro W
  iintro Hjoint Hr Hcl Hd
  icases Hjoint with (%hwd | #Hn0)
  · imod dataOpenB_pin_rawN c img eqD L E γd d Cl A W NR w hfs hdf hImg hA hA0 hdbw hsy hOpenNR $$ Hr Hcl Hd []
      with ⟨%γf, %g, %hgn, #Hsd, #Hbp, #Hclb, #HDS, Htok, Hv, Hpv, Hpf, Hpend⟩
    · iintro !> %γf #HB
      isplitr
      · iintro !> %j %hj
        rcases hj with hp | hw
        · ileft; iapply hboot γf j (hwd.2 j hp) $$ HB
        · ileft; iapply hboot γf j hw $$ HB
      · iintro !> %j Hn
        iright; iapply hbootNR γf $$ [$HB $Hn]
    imodintro
    iexists γf, g
    isplitr; · ipureintro; exact hgn
    iframe Hsd Hbp Hclb HDS Htok Hpf Hpend
    iunfold CodeDB
    iexists g
    iframe HDS Hv
    iexists (d.prov, d.db)
    iexact Hpv
  · imod dataOpenB_pin_rawN c img eqD L E γd d Cl A W NR w hfs hdf hImg hA hA0 hdbw hsy hOpenNR $$ Hr Hcl Hd []
      with ⟨%γf, %g, %hgn, #Hsd, #Hbp, #Hclb, #HDS, Htok, Hv, Hpv, Hpf, Hpend⟩
    · iintro !> %γf #HB
      isplitr
      · iintro !> %j %hj
        rcases hj with _ | hw
        · iright; iapply hbootNR γf $$ [$HB $Hn0]
        · ileft; iapply hboot γf j hw $$ HB
      · iintro !> %j Hn
        iright; iapply hbootNR γf $$ [$HB $Hn]
    imodintro
    iexists γf, g
    isplitr; · ipureintro; exact hgn
    iframe Hsd Hbp Hclb HDS Htok Hpf Hpend
    iunfold CodeDB
    iexists g
    iframe HDS Hv
    iexists (d.prov, d.db)
    iexact Hpv

theorem dataOpenB_pin (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ γf, walBootPin γf w -∗
        □ ∀ j, ⌜d.prov = some j ∨
          (Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))⌝ -∗ WLb γf j) ={E}=∗
      ∃ (γf : GName) (g : DataGB), ⌜gnAtB g γf⌝ ∗
        (□ ∀ j, ⌜A j⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ □ (⌜¬ noRecord w⌝ → bootClosed g.γb) ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗ dataTokB L g ∗
        CodeDB c img eqD L γd γf (WLb γf) ∗ (⌜¬ noRecord w⌝ ∨ token g.γpf) ∗ walPinPend γf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd Hw
  imod dataOpenB_pin_raw c img eqD L E γd d Cl A WLb w hfs hdf hImg hA hA0 hdbw hsy $$ Hr Hcl Hd Hw
    with ⟨%γf, %g, %hgn, #Hsd, #Hbp, #Hclb, #HDS, Htok, Hv, Hpv, Hpf, Hpend⟩
  imodintro
  iexists γf, g
  isplitr; · ipureintro; exact hgn
  iframe Hsd Hbp Hclb HDS Htok Hpf Hpend
  iunfold CodeDB
  iexists g
  iframe HDS Hv
  iexists (d.prov, d.db)
  iexact Hpv

/-- Backwards-compatible wrapper around `dataOpenB_pin` (for callers that do not use `walPinPend γf`). -/
theorem dataOpenB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ γf, walBootPin γf w -∗
        □ ∀ j, ⌜d.prov = some j ∨
          (Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))⌝ -∗ WLb γf j) ={E}=∗
      ∃ (γf : GName) (g : DataGB), (□ ∀ j, ⌜A j⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ □ (⌜¬ noRecord w⌝ → bootClosed g.γb) ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗ dataTokB L g ∗
        CodeDB c img eqD L γd γf (WLb γf) ∗ (⌜¬ noRecord w⌝ ∨ token g.γpf) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd Hw
  imod dataOpenB_pin c img eqD L E γd d Cl A WLb w hfs hdf hImg hA hA0 hdbw hsy $$ Hr Hcl Hd Hw
    with ⟨%γf, %g, -, #Hsd, #Hbp, #Hclb, #HDS, Htok, Hcode, Hpf, -⟩
  imodintro
  iexists γf, g
  iframe Hsd Hbp Hclb HDS Htok Hcode Hpf

/-- **The inherited provenance's `WLb` from the boot pin** ((b); ledger 7af8890ff93, audit finding 2; I-S, I-W):
`WLb`'s boot disjunct (`hboot`: a pin of the at-rest WAL `w` gives `WLb γf j` for every `j` the pinned WAL's durable
commit reaches, `Pw j`), the open's facts of the provenance (`hp`, from `WDOk`) and the pinned WAL's durable commit
(`hw`: `Pw` covers it, option (A)'s removed indices) give `dataOpenB`'s premise, for every floor `γf` the open may
allocate. -/
theorem provLb_of_boot (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs) (prov : Option Nat) (Pw : Nat → Prop)
    (hboot : ∀ γf j, Pw j → ⊢ walBootPin (GF := GF) γf w -∗ WLb γf j) (hp : ∀ j, prov = some j → Pw j)
    (hw : ∀ j, Skel.Model.walDurCommitGe (walOf w) j → (0 < j → Skel.Model.walSyncedPos (walOf w)) → Pw j) :
    ⊢ □ ∀ γf, walBootPin (GF := GF) γf w -∗
      □ ∀ j, ⌜prov = some j ∨
        (Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))⌝ -∗ WLb γf j := by
  iintro !> %γf #HB !> %j %hj
  iapply hboot γf j (hj.elim (hp j) (fun h => hw j h.1 h.2)) $$ HB

/-- **`dataOpenB_pin_raw` through the boot pin**, returning `gnAtB g γf`, `ghostVar g.γv`,
`ghostVar g.γpv` at `(d.prov, d.db)`, and `walPinPend γf`. -/
theorem dataOpenB_boot_pin_raw (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs) (Pw : Nat → Prop)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w))
    (hboot : ∀ γf j, Pw j → ⊢ walBootPin (GF := GF) γf w -∗ WLb γf j) (hp : ∀ j, d.prov = some j → Pw j)
    (hw : ∀ j, Skel.Model.walDurCommitGe (walOf w) j → (0 < j → Skel.Model.walSyncedPos (walOf w)) → Pw j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d ={E}=∗
      ∃ (γf : GName) (g : DataGB), ⌜gnAtB g γf⌝ ∗
        (□ ∀ j, ⌜A j⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ □ (⌜¬ noRecord w⌝ → bootClosed g.γb) ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗ dataTokB L g ∗
        ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        ghostVar g.γpv (1 : Qp).half (d.prov, d.db) ∗
        (⌜¬ noRecord w⌝ ∨ token g.γpf) ∗ walPinPend γf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd
  iapply dataOpenB_pin_raw c img eqD L E γd d Cl A WLb w hfs hdf hImg hA hA0 hdbw hsy $$ Hr Hcl Hd
  iapply provLb_of_boot WLb w d.prov Pw hboot hp hw

/-- **`dataOpenB_pin` through the boot pin**, returning `gnAtB g γf` and `walPinPend γf`. -/
theorem dataOpenB_boot_pin (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs) (Pw : Nat → Prop)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w))
    (hboot : ∀ γf j, Pw j → ⊢ walBootPin (GF := GF) γf w -∗ WLb γf j) (hp : ∀ j, d.prov = some j → Pw j)
    (hw : ∀ j, Skel.Model.walDurCommitGe (walOf w) j → (0 < j → Skel.Model.walSyncedPos (walOf w)) → Pw j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d ={E}=∗
      ∃ (γf : GName) (g : DataGB), ⌜gnAtB g γf⌝ ∗
        (□ ∀ j, ⌜A j⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ □ (⌜¬ noRecord w⌝ → bootClosed g.γb) ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗ dataTokB L g ∗
        CodeDB c img eqD L γd γf (WLb γf) ∗ (⌜¬ noRecord w⌝ ∨ token g.γpf) ∗ walPinPend γf := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd
  iapply dataOpenB_pin c img eqD L E γd d Cl A WLb w hfs hdf hImg hA hA0 hdbw hsy $$ Hr Hcl Hd
  iapply provLb_of_boot WLb w d.prov Pw hboot hp hw

/-- **`dataOpenB` through the boot pin** ((b)): `dataOpenB` with its provenance premise from `provLb_of_boot`. -/
theorem dataOpenB_boot (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (WLb : GName → Nat → IProp GF) (w : Robust.WalAbs) (Pw : Nat → Prop)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w))
    (hboot : ∀ γf j, Pw j → ⊢ walBootPin (GF := GF) γf w -∗ WLb γf j) (hp : ∀ j, d.prov = some j → Pw j)
    (hw : ∀ j, Skel.Model.walDurCommitGe (walOf w) j → (0 < j → Skel.Model.walSyncedPos (walOf w)) → Pw j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d ={E}=∗
      ∃ (γf : GName) (g : DataGB), (□ ∀ j, ⌜A j⌝ → Robust.SDK (bkImage.srvSnapSd c.γsd γf) j) ∗
        □ walBootPin γf w ∗ □ (⌜¬ noRecord w⌝ → bootClosed g.γb) ∗
        dataStoreB c img eqD L g γd γf (WLb γf) ∗ dataTokB L g ∗
        CodeDB c img eqD L γd γf (WLb γf) ∗ (⌜¬ noRecord w⌝ ∨ token g.γpf) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd
  iapply dataOpenB c img eqD L E γd d Cl A WLb w hfs hdf hImg hA hA0 hdbw hsy $$ Hr Hcl Hd
  iapply provLb_of_boot WLb w d.prov Pw hboot hp hw

/-- **The inherited case, exercised** (audit finding 2's test): at an inherited provenance `d.prov = some j`, with a
`WLb` that holds only of a pinned floor at the provenance and the pinned WAL's durable commit (`walBootPin γf w ∗
⌜k = j ∨ walDurCommitGe (walOf w) k⌝`), the open goes through: the bound is built from the pin the open allocates. -/
example (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (d : DA)
    (Cl : List LogEntry) (A : Nat → Prop) (w : Robust.WalAbs) (j : Nat) (hprov : d.prov = some j)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImg : ∀ D, d.db = some D → Img skelP Cl (dataOf D))
    (hA : ∀ j, A j → j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none)
    (hA0 : noRecord w → ∀ j, A j → j = 0 ∨ d.snaps !! j ≠ none)
    (hdbw : d.db = none → noRecord w)
    (hsy : ¬ noRecord w → walSyncedIn (walOf w)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d ={E}=∗
      ∃ (γf : GName) (g : DataGB),
        dataStoreB c img eqD L g γd γf
          (fun k => iprop(walBootPin (GF := GF) γf w ∗ ⌜k = j ∨ Skel.Model.walDurCommitGe (walOf w) k⌝)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hr Hcl Hd
  imod dataOpenB_boot c img eqD L E γd d Cl A
    (fun γf k => iprop(walBootPin (GF := GF) γf w ∗ ⌜k = j ∨ Skel.Model.walDurCommitGe (walOf w) k⌝)) w
    (fun k => k = j ∨ Skel.Model.walDurCommitGe (walOf w) k) hfs hdf hImg hA hA0 hdbw hsy
    (fun γf k hk => by iintro #HB; iframe HB; ipureintro; exact hk)
    (fun k hk => by rw [hprov] at hk; exact .inl (Option.some.inj hk).symm) (fun k hk _ => .inr hk) $$ Hr Hcl Hd
    with ⟨%γf, %g, -, -, -, HDS, -, -, -⟩
  imodintro
  iexists γf, g
  iexact HDS

end openB

/-! ## Shared `W*` bound (`walLbN`) -/

section walLbN
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {GF : BundledGFunctors} [AllG GF] [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The generation's boot-pinned non-return witness `NRB`**: matches `ImgR.NRB` at `atCtx L`. -/
def nrBOf (NR : Robust.WalAbs → IProp GF) (L : GooseLocalGS GF) (γf : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ w0 : Robust.WalAbs, □ walBootPin γf w0 ∗ NR w0)

instance nrBOf_persistent (NR : Robust.WalAbs → IProp GF) [∀ w, Persistent (NR w)]
    (L : GooseLocalGS GF) (γf : GName) : Persistent (nrBOf NR L γf) := by
  unfold nrBOf; infer_instance

instance nrBOf_timeless (NR : Robust.WalAbs → IProp GF) [∀ w, Timeless (NR w)]
    (L : GooseLocalGS GF) (γf : GName) : Timeless (nrBOf NR L γf) := by
  unfold nrBOf; infer_instance

/-- **Shared born-store bound `W* := walLbF ∨ nrBOf NR`**: used uniformly by fresh (`FDB`), restart (`dataOpen`,
`CodeDBc`), and the unified server seam (`X04.seams` / `seamDM`), while `R.WLb` stays `walLbF` for `walKeep_crash.spec`. -/
def walLbN (NR : Robust.WalAbs → IProp GF) (L : GooseLocalGS GF) (γf : GName) (j : Nat) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(walLbF (P := skelP) walOf γf j ∨ nrBOf NR L γf)

instance walLbN_persistent (NR : Robust.WalAbs → IProp GF) [∀ w, Persistent (NR w)]
    (L : GooseLocalGS GF) (γf : GName) (j : Nat) : Persistent (walLbN (G := G) NR L γf j) := by
  unfold walLbN; infer_instance

instance walLbN_timeless (NR : Robust.WalAbs → IProp GF) [∀ w, Timeless (NR w)]
    (L : GooseLocalGS GF) (γf : GName) (j : Nat) : Timeless (walLbN (G := G) NR L γf j) := by
  unfold walLbN; infer_instance

theorem walLbN_of_walLbF (NR : Robust.WalAbs → IProp GF) (L : GooseLocalGS GF) (γf : GName) (j : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    walLbF (P := skelP) walOf γf j ⊢ walLbN (G := G) NR L γf j := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H; iunfold walLbN; ileft; iexact H

theorem walLbN_mono (NR : Robust.WalAbs → IProp GF) (L : GooseLocalGS GF) (γf : GName) (j k : Nat) (hjk : j ≤ k) :
    walLbN (G := G) NR L γf k ⊢ walLbN (G := G) NR L γf j := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold walLbN at H; iunfold walLbN
  icases H with (H | H)
  · ileft
    iunfold walLbF at H; iunfold walLbF
    icases H with (⟨%κ, #Hp, #Hl⟩ | ⟨%w0, #Hb, %hw⟩)
    · ileft; iexists κ; iframe Hp; iapply rnCommitLb_le κ.2 hjk $$ Hl
    · iright; iexists w0; iframe Hb; ipureintro
      exact ⟨fun md H m he i hi hm => Nat.le_trans hjk (hw.1 md H m he i hi hm), fun hj => hw.2 (by omega)⟩
  · iright; iexact H

/-- **Refute `nrBOf NR` using a linear frame `P` (e.g. `monoNatAuthOwn (c.tornF id) 1 0`) that refutes `NR w`**. -/
theorem nrBOf_refute_frame (NR : Robust.WalAbs → IProp GF) (L : GooseLocalGS GF) (γf : GName)
    (P : IProp GF) (hRef : ∀ w, P ∗ NR w ⊢ False) :
    P ∗ nrBOf NR L γf ⊢ False := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨HP, Hnr⟩
  iunfold nrBOf at Hnr
  icases Hnr with ⟨%w1, -, Hn⟩
  iapply hRef w1 $$ [$HP $Hn]

end walLbN

end Skel
end etcd_dist
end EtcdGrove
end Perennial
