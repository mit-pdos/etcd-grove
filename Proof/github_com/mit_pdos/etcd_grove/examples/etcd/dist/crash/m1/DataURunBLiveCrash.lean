/- Lean-first (no Rocq counterpart).

**Live running born-store crash WITHOUT zero-half refutation** (I-B, I-L, I-S, I-N, D64;
replaces `DataBorn:967-1044` and `DataURunBCrash.runB_crash`'s `U -∗ Rm k -∗ False`).
Side module: no existing spec edited.

When the running born store uses `Rm := bornRmLive γf WLb` (`DataSnapOps.lean`) and payload
`dsKBF c γf r` (carrying `bornFloor γf Dl Dn`), `ReleaseSnapDBs` is genuinely permitted during a live run:
1. `snapDirRawM_rm_floor`: against `monoNatAuthOwn γf 1 f` and `□ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k))`,
   proves the pure bound `∀ k, E !! k ≠ none → M !! k = none → uint.nat k ≤ f` and weakens
   `snapDirRawM ... Rm M E` to `snapDirRawM ... (bornRmD { d with db := some D0 }) M E` for any `D0` with
   `f ≤ uint.nat (metaIdx D0)` — replacing `snapDirRawM_refuteRm` with no `U`.
2. `snapDirRawM_savedAll_floor`: for every `(j, D') ∈ d.snaps`, either `j ≤ f` (released under the floor)
   or `∃ k D'', uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D'` (still on disk) —
   replacing `snapDirRawM_savedAll` with no `U`.
3. `dataRunBLive` and `runB_live_crash`: crosses a crash from a live running born store with `bornRmLive`
   (NO `U` refutation!) into `RestDB c img eqD r L' { d with db := some D0, snaps := survivingSnaps }`,
   where every dropped entry `j ∈ d.snaps` satisfies `j ≤ uint.nat (metaIdx D0)`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataSnapOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURunBCrash
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

/-! ### Part 1: Floor-guarded `snapDirRawM` lemmas (replacing `U -∗ Rm -∗ False`) -/

section rawFloor
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **Floor bound for every missing saved index in `snapDirRawM`** (I-S, D64):
replaces `snapDirRawM_refuteRm` without any `U -∗ Rm -∗ False` refutation.
Against `monoNatAuthOwn γf 1 f` and `□ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k))`, every saved index
absent from `M` satisfies `uint.nat k ≤ f`, and `Rm` weakens directly to `bornRmD { d with db := some D0 }`
whenever `f ≤ uint.nat (metaIdx D0)`. -/
theorem snapDirRawM_rm_floor (R : Roots) (sd : GoString) (γd γf : GName) (f : Nat)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit) (d : DA) (D0 : backend.Data)
    (hf : f ≤ uint.nat (metaIdx D0)) :
    ⊢ □ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k)) -∗
      monoNatAuthOwn γf 1 f -∗
      snapCrash.snapDirRawM R sd γd img Rm M E -∗
      monoNatAuthOwn γf 1 f ∗
      snapCrash.snapDirRawM R sd γd img (bornRmD { d with db := some D0 }) M E ∗
      ⌜∀ k : w64, E !! k ≠ none → M !! k = none → uint.nat k ≤ f⌝ := by
  iintro #HrmF Hauth Hraw
  iunfold snapCrash.snapDirRawM at Hraw
  icases Hraw with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
  have hbound : iprop(monoNatAuthOwn (GF := GF) γf 1 f ∗
      (□ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k))) ∗
      (□ (∀ i, ⌜E !! i ≠ none ∧ M !! i = none⌝ → Rm i))) ⊢
      ⌜∀ k : w64, E !! k ≠ none → M !! k = none → uint.nat k ≤ f⌝ := by
    refine (BI.forall_intro fun (k : w64) => ?_).trans BI.pure_forall.2
    by_cases hEM : E !! k ≠ none ∧ M !! k = none
    · iintro ⟨Hauth, #HrmF, #HR⟩
      ihave Hrk := HR $$ %k %hEM
      ihave #Hlb := HrmF $$ %k Hrk
      ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Hauth Hlb
      ipureintro; intro _ _; exact hv.2
    · iintro -
      ipureintro; intro hE hM; exact absurd ⟨hE, hM⟩ hEM
  icases (BI.and_intro hbound .rfl) $$ [Hauth] with ⟨%hb, ⟨Hauth, -, -⟩⟩
  · iframe Hauth HrmF HR
  iframe Hauth
  isplitl [Hd Ht Ha HM HF]
  · iunfold snapCrash.snapDirRawM
    iexists J, h, F
    iframe Hd Ht Ha HM HF HE
    isplitr; · ipureintro; exact hF
    iintro !> %i %hi
    iunfold bornRmD
    ipureintro
    intro D' hD'
    simp at hD'
    subst hD'
    exact Nat.le_trans (hb i hi.1 hi.2) hf
  · ipureintro; exact hb

/-- **Every recorded image in `S` is either on disk (`M !! k = some D''`) or covered by the floor (`j ≤ f`),
and any on-disk file at `k` whose index is in `S` agrees with `S` up to `eqD`** (I-S, D64):
replaces `snapDirRawM_savedAll` without any `U -∗ Rm -∗ False` refutation. -/
theorem snapDirRawM_savedAll_floor (R : Roots) (sd : GoString) (γd γf : GName) (f : Nat)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit)
    (S : Nat → Option backend.Data) (eqD : backend.Data → backend.Data → Prop) :
    ⊢ □ (∀ (j : Nat) (D' : backend.Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D') -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝) -∗
      □ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k)) -∗
      monoNatAuthOwn γf 1 f -∗
      snapCrash.snapDirRawM R sd γd img Rm M E -∗
      monoNatAuthOwn γf 1 f ∗ snapCrash.snapDirRawM R sd γd img Rm M E ∗
        ⌜(∀ (j : Nat) (D' : backend.Data), S j = some D' →
          (∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∨
          j ≤ f) ∧
         (∀ (k : w64) (D'' D' : backend.Data), M !! k = some D'' → S (uint.nat k) = some D' → eqD D'' D')⌝ := by
  have hone : ∀ (j : Nat) (D' : backend.Data), S j = some D' →
      iprop((□ (∀ (j : Nat) (D' : backend.Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D')) ∗
        (□ (∀ (k : w64) (D1 D2 : backend.Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k))) ∗
        monoNatAuthOwn γf 1 f ∗ snapCrash.snapDirRawM R sd γd img Rm M E) ⊢
      ⌜(∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∨
        j ≤ f⌝ := by
    intro j D' hj
    iintro ⟨#Hsv, #Hdet, #HrmF, Hauth, Hraw⟩
    icases Hsv $$ %j %D' %hj with ⟨%k, %hk, #Hs, #Hi⟩
    iunfold snapCrash.snapDirRawM at Hraw
    icases Hraw with ⟨%J, %h, %F, Hd, Ht, Ha, %hF, HM, HF, #HE, #HR⟩
    iunfold snapSaved at Hs
    icombine Ha Hs gives %hl
    have hE : E !! k ≠ none := by intro h0; simp_all
    rcases hM : M !! k with _ | D''
    · have hEM : E !! k ≠ none ∧ M !! k = none := ⟨hE, hM⟩
      ihave Hrk := HR $$ %k %hEM
      ihave #Hlb := HrmF $$ %k Hrk
      ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Hauth Hlb
      ipureintro; right; rw [← hk]; exact hv.2
    · icases (BigSepM.bigSepM_lookup_acc
        (Φ := fun (i : w64) (D : backend.Data) => snapCrash.fileOldG iprop(emp) (snapCrash.rootsIs R) sd img E i D)
        hM).1 $$ HM with ⟨Hx, _⟩
      iunfold snapCrash.fileOldG at Hx
      icases Hx with ⟨-, #Hi''⟩
      ihave %he := Hdet $$ %k %D'' %D' Hi'' Hi
      ipureintro; left; exact ⟨k, D'', hk, hE, hM, he⟩
  have hagree : ∀ (k : w64) (D'' D' : backend.Data), M !! k = some D'' → S (uint.nat k) = some D' →
      iprop((□ (∀ (j : Nat) (D' : backend.Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D')) ∗
        (□ (∀ (k : w64) (D1 D2 : backend.Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k))) ∗
        monoNatAuthOwn γf 1 f ∗ snapCrash.snapDirRawM R sd γd img Rm M E) ⊢
      ⌜eqD D'' D'⌝ := by
    intro k D'' D' hM hS
    iintro ⟨#Hsv, #Hdet, -, -, Hraw⟩
    icases Hsv $$ %(uint.nat k) %D' %hS with ⟨%k0, %hk0, -, #Hi⟩
    have heqk : k0 = k := by
      have : k0.toNat = k.toNat := hk0
      exact BitVec.eq_of_toNat_eq this
    subst heqk
    iunfold snapCrash.snapDirRawM at Hraw
    icases Hraw with ⟨%J, %h, %F, -, -, -, -, HM, -, -, -⟩
    icases (BigSepM.bigSepM_lookup_acc
      (Φ := fun (i : w64) (D : backend.Data) => snapCrash.fileOldG iprop(emp) (snapCrash.rootsIs R) sd img E i D)
      hM).1 $$ HM with ⟨Hx, _⟩
    iunfold snapCrash.fileOldG at Hx
    icases Hx with ⟨-, #Hi''⟩
    iapply Hdet $$ %k0 %D'' %D' Hi'' Hi
  have hall1 : iprop((□ (∀ (j : Nat) (D' : backend.Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D')) ∗
        (□ (∀ (k : w64) (D1 D2 : backend.Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k))) ∗
        monoNatAuthOwn γf 1 f ∗ snapCrash.snapDirRawM R sd γd img Rm M E) ⊢
      ⌜∀ (j : Nat) (D' : backend.Data), S j = some D' →
        (∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some D'' ∧ eqD D'' D') ∨
        j ≤ f⌝ := by
    refine (BI.forall_intro fun (j : Nat) => BI.forall_intro fun (D' : backend.Data) => ?_).trans
      ((BI.forall_mono fun _ => BI.pure_forall.2).trans BI.pure_forall.2)
    by_cases hj : S j = some D'
    · exact (hone j D' hj).trans (BI.pure_mono fun h _ => h)
    · iintro -; ipureintro; intro h; exact absurd h hj
  have hall2 : iprop((□ (∀ (j : Nat) (D' : backend.Data), ⌜S j = some D'⌝ →
          ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved γd k ∗ □ img k D')) ∗
        (□ (∀ (k : w64) (D1 D2 : backend.Data), img k D1 -∗ img k D2 -∗ ⌜eqD D1 D2⌝)) ∗
        (□ (∀ k, Rm k -∗ monoNatLbOwn γf (uint.nat k))) ∗
        monoNatAuthOwn γf 1 f ∗ snapCrash.snapDirRawM R sd γd img Rm M E) ⊢
      ⌜∀ (k : w64) (D'' D' : backend.Data), M !! k = some D'' → S (uint.nat k) = some D' → eqD D'' D'⌝ := by
    refine (BI.forall_intro fun (k : w64) => BI.forall_intro fun (D'' : backend.Data) =>
      BI.forall_intro fun (D' : backend.Data) => ?_).trans
      ((BI.forall_mono fun _ => (BI.forall_mono fun _ => BI.pure_forall.2).trans BI.pure_forall.2).trans
        BI.pure_forall.2)
    by_cases hM : M !! k = some D''
    · by_cases hS : S (uint.nat k) = some D'
      · exact (hagree k D'' D' hM hS).trans (BI.pure_mono fun h _ _ => h)
      · iintro -; ipureintro; intro _ h; exact absurd h hS
    · iintro -; ipureintro; intro h _; exact absurd h hM
  iintro #Hsv #Hdet #HrmF Hauth Hraw
  icases (BI.and_intro hall1 (BI.and_intro hall2 .rfl)) $$ [Hauth Hraw] with ⟨%h1, %h2, ⟨-, -, -, Hauth, Hraw⟩⟩
  · iframe Hsv Hdet HrmF Hauth Hraw
  iframe Hauth Hraw
  ipureintro; exact ⟨h1, h2⟩

end rawFloor

/-! ### Part 2: Live running born store (`dataRunBLive`) and crash lemma (`runB_live_crash`) -/

section liveCrash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A live running born store allowing `ReleaseSnapDBs`** (I-B, I-L, I-S, I-N, D64):
replaces `DataURunBCrash.dataRunB`'s zero-half refutation `U ∗ □ (∀ k, U -∗ Rm k -∗ False)` with
the live floor-gated removal predicate `bornRmLive γf WLb` and payload `dsKBF c γf r`. -/
def dataRunBLive (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (r : Option Nat)
    (γf : GName) (WLb : Nat → IProp GF) (L : GooseLocalGS GF) (d : DA) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd jm js i0 : Ino) (hd hm hs : NamesH) (γb : BNames) (P : BParams) (W Pk : IProp GF)
        (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γt : GName),
      ⌜(c.dd, jd) ∈ R ∧ namesSettled jd hd ∧ namesSettled jm hm ∧ namesSettled js hs ∧ dataLeftNamesU jd jm hd hm ∧
        hs.cur !! go!"db" = some (.file i0)⌝ ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm ∗ touchLeft hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗
      £ 1 ∗ cmtInvKc γb P W Pk i0 (dsKBF c γf r) IC Out gic gout γt ∗ token γt ∗
      □ (∀ (Dl Dn : backend.Data), dsKBF c γf r Dl Dn -∗ dsKBF c γf r Dl Dn ∗ dbCertS c.γ r Dl ∗ dbCertS c.γ r Dn) ∗
      £ 1 ∗ snapDirKeep (config.snapDirOf c.dd) c.γsd (img L) (bornRmLive γf WLb) ∗
      dataRootU c L R) ∗
    □ (∀ (j : Nat) (D' : backend.Data), ⌜d.snaps !! j = some D'⌝ →
        ∃ k : w64, ⌜uint.nat k = j⌝ ∗ snapSaved c.γsd k ∗ □ img L k D') ∗
    □ (∀ k : w64, snapSaved c.γsd k -∗ ⌜d.snaps !! uint.nat k ≠ none⌝) ∗
    idPfxInv (hG := ⟨G, atCtxD L⟩) c.gen c.pfx)

/-- **The live running born store crosses a crash with `Release` enabled** (I-B, I-L, I-S, I-N, D64):
replaces `DataURunBCrash.runB_crash` without `U` or zero-half refutation.
Produces `Dl, Dn, D0` (`D0 = Dl ∨ D0 = Dn`), `dsKBF c γf r Dl Dn`, and `RestDB` at
`{ d with db := some D0, snaps := surviving }`, where every `j ∈ d.snaps` either survives in `surviving`
or was released below the durable floor (`j ≤ uint.nat (metaIdx D0)`). -/
theorem runB_live_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (r : Option Nat) (γf : GName) (WLb : Nat → IProp GF) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataRunBLive c img r γf WLb L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ (Dl Dn D0 : backend.Data) (snaps' : GMap Nat backend.Data),
        ⌜(D0 = Dl ∨ D0 = Dn) ∧
          (∀ j D', snaps' !! j = some D' → d.snaps !! j = some D') ∧
          (∀ j D', d.snaps !! j = some D' → snaps' !! j = some D' ∨ j ≤ uint.nat (metaIdx D0))⌝ ∗
        dsKBF (hG := ⟨G, atCtxD L⟩) c γf r Dl Dn ∗
        RestDB c img eqD r L' { d with db := some D0, snaps := snaps' } := by
  classical
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro #Himg #Hdet #Hcr HR Hin Hic
  iunfold dataRunBLive at HR
  icases HR with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i, %hd, %hm, %hs, %γb, %P, %W, %Pk, %IC, %Out, %gic, %gout, %γt,
    ⟨%hrd, %ssd, %ssm, %sss, %hln, %hi⟩, #Hsdm, #Hsm, #Hsp, Hcd, Htd, Hcm, Htm, -, Hdbn, Hlc1, Hci, Htk, #HKc, Hlc2,
    Hkeep, Hroot⟩, #Hsv, #Hsc, #Hid⟩
  iunfold dataRootU at Hroot
  icases Hroot with ⟨-, -, #Hsi0, -⟩
  iunfold dataInU at Hin
  icases Hin with ⟨%Dc, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath, HJs⟩
  imod osSharedInv_roots (L := atCtxD L) R0 ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) R0 (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1, h2⟩ := memberCrash.walk_two hwk
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"snap"] jm js
    $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
  have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2 (walk_one hwm)).1
  have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
  have hk : callKey R0 (config.snapDirOf c.dd) = callKey R0 c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : Robust.dataSnapOwnJ L' (c.toN R0) $$ [Hcp]
  · iunfold Robust.dataSnapOwnJ; iframe Hos; simp only [DataNU.toN_R, DataNU.toN_dd]; rw [hk]; iexact Hcp
  ihave Htp : iprop(⌜touchP (fun b => hd.cur !! b) ∧ touchP (fun b => hm.cur !! b)⌝) $$ [Htd Htm]
  · iunfold touchLeft at Htd Htm
    icases Htd with (%ht | ⟨%i, %ht, -⟩) <;> icases Htm with (%ht' | ⟨%i', %ht', -⟩) <;> ipureintro <;>
      simp only [touchP] <;> simp_all
  icases Htp with %htp
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own 1), ((js, NameSet.only [go!"db"], hs), DFrac.own 1)]
      $$ [Hcd Hcm Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2; isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2; isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2; isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.cur !! go!".touch" :=
    (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember).trans (ssd K _)
  have eM : V'.now.entry jm go!".touch" = hm.cur !! go!".touch" :=
    (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap).trans (ssm K _)
  have eDb : V'.now.entry js go!"db" = hs.cur !! go!"db" :=
    (hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])).trans (sss K go!"db")
  have htd : touchP (V'.now.entry jd) := by
    have := htp.1; simp only [touchP] at this ⊢; rw [eD]; exact this
  have htm : touchP (V'.now.entry jm) := by
    have := htp.2; simp only [touchP] at this ⊢; rw [eM]; exact this
  have hnms := dataLeftNamesU_entry (T := V'.now) K hln
    (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb)))
    (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb)))
  have hdbV : V'.now.entry js go!"db" = some (.file i) := by rw [eDb]; exact hi
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R0) jd jm js
      iprop(£ 1 ∗ cmtInvKc (hG := ⟨G, atCtxD L⟩) γb P W Pk i (dsKBF (hG := ⟨G, atCtxD L⟩) c γf r) IC Out gic gout γt ∗ token γt)
      iprop(∃ Dl Dn D' : backend.Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗ dsKBF (hG := ⟨G, atCtxD L⟩) c γf r Dl Dn ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i D')
      iprop(∃ (M' : GMap w64 backend.Data) (E : GMap w64 Unit),
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
          (bornRmLive (hG := ⟨G, atCtxD L'⟩) γf WLb) M' E)
      hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp [Hlc1 Hci Htk] [] [Hlc2 Hkeep]
    with ⟨%D', HP, Hf', #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iframe Hlc1 Hci Htk
  · iintro %Dx %hDx Hr ⟨Hlc, Hci, Htk⟩
    have hiD : i ∉ Dx := fun hm => hDx i hm _ hdbV
    imod bkKc_crash Q L L' Dx true V' γb P W Pk i js (dsKBF (hG := ⟨G, atCtxD L⟩) c γf r) IC Out gic gout γt hQ nec hdbV hiD
      $$ Hlc Hcr Hci Htk Hr with ⟨%Dl, %Dn, %D2, %hD2, HK, Hf, Hr⟩
    imodintro
    iexists [i]
    simp only [List.singleton_append]
    iframe Hr
    isplitr [HK Hf]
    · ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun k => file_ne_of_ne hw hdbV (.inr (Robust.snapDBName_ne_db k).symm),
          file_ne_of_ne hw hdbV (.inr (by decide))⟩
      · exact ⟨fun k => hDx x h _, hDx x h _⟩
    iexists Dl, Dn, D2
    iframe HK Hf
    ipureintro; exact hD2
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    imod snapCrash.snapDir_crashRawM (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' hV2 R0 js
        (config.snapDirOf c.dd) c.γsd (img L) (img L')
        (bornRmLive (hG := ⟨G, atCtxD L⟩) γf WLb) (bornRmLive (hG := ⟨G, atCtxD L'⟩) γf WLb) hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hlc2 Hkeep Hcr [] Himg Hk Hsi Hr Hdo Hslots with ⟨%D4, %M, %M', %E, %hM', Hraw', Hr⟩
    · iintro !> %j H; iunfold bornRmLive at H; iunfold bornRmLive; iexact H
    imodintro
    iexists D4
    iframe Hr
    iexists M', E
    iexact Hraw'
  icases HP with ⟨%M', %E, Hraw'⟩
  icases Hf' with ⟨%Dl, %Dn, %D0, %hD0, HK, Hf'⟩
  icases HKc $$ HK with ⟨HK, #Hl, #Hn⟩
  ihave #Hdc : dbCertS (hG := ⟨G, atCtxD L'⟩) c.γ r D0 $$ []
  · rcases hD0 with rfl | rfl
    · iapply (dbCertS_gen G L L' c.γ r _) $$ Hl
    · iapply (dbCertS_gen G L L' c.γ r _) $$ Hn
  -- Unpack `bornFloor` from `dsKBF` to discharge BOTH `snapDirRawM_savedAll_floor` and `snapDirRawM_rm_floor`!
  iunfold dsKBF at HK
  icases HK with ⟨Hds, Hfl⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Hauth, %hf⟩
  have hfD0 : f ≤ uint.nat (metaIdx D0) := by
    rcases hD0 with rfl | rfl
    · exact hf.1
    · exact hf.2
  -- Extract `monoNatLbOwn γf (uint.nat k)` from `bornRmLive γf WLb k`
  ihave #HrmF : □ (∀ k : w64, bornRmLive (hG := ⟨G, atCtxD L'⟩) γf WLb k -∗ monoNatLbOwn γf (uint.nat k)) $$ []
  · iintro !> %k Hrm; iunfold bornRmLive at Hrm; icases Hrm with ⟨-, -, Hlb⟩; iexact Hlb
  -- Every recorded snapshot is either still on disk in `M'` (certified up to `eqD`) or `≤ f`!
  icases snapDirRawM_savedAll_floor (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd γf f (img L')
      (bornRmLive (hG := ⟨G, atCtxD L'⟩) γf WLb) M' E (fun j => d.snaps !! j) eqD $$ [] Hdet HrmF Hauth Hraw'
      with ⟨Hauth, Hraw', %hsnBoth⟩
  · iintro !> %j %D' %hj
    icases Hsv $$ %j %D' %hj with ⟨%k, %hk, #Hs, #Hi⟩
    iexists k
    isplitr; · ipureintro; exact hk
    isplitr
    · iapply (show snapSaved (hG := ⟨G, atCtxD L⟩) c.γsd k ⊢ snapSaved (hG := ⟨G, atCtxD L'⟩) c.γsd k from by
        unfold snapSaved; exact .rfl) $$ Hs
    iintro !>; iapply Himg $$ Hi
  obtain ⟨hsnAll, hsnAgree⟩ := hsnBoth
  -- Define surviving snapshot map: entries of `d.snaps` that still have a certified file in `M'`.
  let keepPred : Nat → backend.Data → Bool := fun j D' =>
    decide (∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M' !! k = some D'' ∧ eqD D'' D')
  let snaps' : GMap Nat backend.Data := GMap.filter keepPred d.snaps
  -- Weaken `bornRmLive` in `snapDirRawM` directly to `bornRmD { d with db := some D0, snaps := snaps' }`!
  icases snapDirRawM_rm_floor (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd γf f (img L')
      (bornRmLive (hG := ⟨G, atCtxD L'⟩) γf WLb) M' E { d with snaps := snaps' } D0 hfD0 $$ HrmF Hauth Hraw'
      with ⟨Hauth, Hraw', %hrmBound⟩
  icases snapCrash.snapDirRawM_savedE (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
      (bornRmD { d with db := some D0, snaps := snaps' }) M' E $$ Hraw' with ⟨Hraw', #HsE⟩
  -- Converse row: every `k` with `E !! k ≠ none` has `d.snaps !! uint.nat k ≠ none`
  ihave %hcvBase : iprop(⌜∀ k : w64, E !! k ≠ none → d.snaps !! uint.nat k ≠ none⌝) $$ []
  · by_cases hex : ∃ k : w64, E !! k ≠ none ∧ d.snaps !! uint.nat k = none
    · obtain ⟨k, hE, hn⟩ := hex
      ihave #Hk := HsE $$ %k %hE
      ihave %hk := Hsc $$ %k [Hk]
      · iapply (show snapSaved (hG := ⟨G, atCtxD L'⟩) c.γsd k ⊢ snapSaved (hG := ⟨G, atCtxD L⟩) c.γsd k from by
          unfold snapSaved; exact .rfl) $$ Hk
      iexfalso; ipureintro; exact hk hn
    · ipureintro; intro k hE hn; exact hex ⟨k, hE, hn⟩
  -- Surviving snapshots facts
  have hsub : ∀ j D', snaps' !! j = some D' → d.snaps !! j = some D' := by
    intro j D' hj
    have hfl' : (GMap.filter keepPred d.snaps) !! j = some D' := hj
    rw [GMap.lookup_filter] at hfl'
    cases hd : d.snaps !! j with
    | none => rw [hd] at hfl'; cases hfl'
    | some v =>
      rw [hd] at hfl'
      simp at hfl'
      rw [hfl'.1]
  have hsn : ∀ (j : Nat) (D' : backend.Data), snaps' !! j = some D' →
      ∃ (k : w64) (D'' : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M' !! k = some D'' ∧ eqD D'' D' := by
    intro j D' hj
    have hd := hsub j D' hj
    have hfl' : (GMap.filter keepPred d.snaps) !! j = some D' := hj
    rw [GMap.lookup_filter, hd] at hfl'
    have hkp : keepPred j D' = true := by
      cases hc : keepPred j D' <;> simp [hc] at hfl'; rfl
    simp only [keepPred, decide_eq_true_eq] at hkp
    exact hkp
  have hcv : ∀ k : w64, E !! k ≠ none → M' !! k ≠ none → snaps' !! uint.nat k ≠ none := by
    intro k hE hM
    cases hd : d.snaps !! uint.nat k with
    | none => exact absurd hd (hcvBase k hE)
    | some D' =>
      cases hm : M' !! k with
      | none => exact absurd hm hM
      | some D'' =>
        have heq := hsnAgree k D'' D' hm hd
        have hkp : keepPred (uint.nat k) D' = true := by
          simp only [keepPred, decide_eq_true_eq]
          exact ⟨k, D'', rfl, hE, hm, heq⟩
        show (GMap.filter keepPred d.snaps) !! uint.nat k ≠ none
        rw [GMap.lookup_filter, hd]
        simp [hkp]
  -- Re-bundle `dsKBF`
  ihave HK' : dsKBF (hG := ⟨G, atCtxD L⟩) c γf r Dl Dn $$ [Hds Hauth]
  · iunfold dsKBF; iframe Hds; iunfold bornFloor; iexists f; iframe Hauth; ipureintro; exact hf
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  ihave Hroot := dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath [Hsp']
  · iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
  imodintro
  iexists Dl, Dn, D0, snaps'
  iframe HK'
  isplitr
  · ipureintro
    refine ⟨hD0, hsub, fun j D' hj => ?_⟩
    rcases hsnAll j D' hj with ⟨k, D'', hk, hE, hM, heq⟩ | hjf
    · left
      show (GMap.filter keepPred d.snaps) !! j = some D'
      rw [GMap.lookup_filter, hj]
      have : keepPred j D' = true := by
        simp only [keepPred, decide_eq_true_eq]
        exact ⟨k, D'', hk, hE, hM, heq⟩
      simp [this]
    · right; exact Nat.le_trans hjf hfD0
  iunfold RestDB
  isplitr; · ipureintro; exact hpr
  iframe Hid'
  iexists R0, jd, jm, js, i, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
    namesOf V' js (.only [go!"db"]), D0, M', E
  isplitr
  · ipureintro
    refine ⟨hrd, namesOf_nil_settled V' hV2 jd _, namesOf_nil_settled V' hV2 jm _, namesOf_nil_settled V' hV2 js _,
      dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, rfl, ?_, hsn, hcv⟩
    · rw [memberCrash.namesOf_only_cur]; exact hdbV
  iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hdc Hraw' Hroot

end liveCrash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
