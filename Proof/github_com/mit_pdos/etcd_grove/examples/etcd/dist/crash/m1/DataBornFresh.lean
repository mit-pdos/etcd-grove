/- W02. Data-side updates for first start (I-F, I-B, I-L, I-S).

The open uses the physical post of opening the backend. The later updates
read the current stage from the store's representation, then move both
halves together at the commit owner's actual pair. The caller can use a
different pair at each update. No saved certificate crosses these steps.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable (c : DataNU) (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
  (γd γf : GName) (WLb : Nat → IProp GF)

/-- I-F, I-B. At the successful physical open, reassemble the data store at
stage 1 and put the other stage half in the initial commit payload. The
opened datum is the same one used in the abstract state and the payload. -/
theorem bornRep_opened (d : DA) (D : Data) (hpre : bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    let d' := { d with db := some D }
    dataAbsU γd (1 : Qp).half d' ∗ optLb WLb d.ren ∗ optLb WLb d.prov ∗ recRowB g.γrc γf WLb d' ∗
      monoNatAuthOwn g.γb (1 : Qp).half 0 ∗ monoNatAuthOwn g.γb (1 : Qp).half 0 ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none) ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none) ∗
      dataBodyB c eqD L γf g WLb 1 d' .ropen ∗ dsKBF c γf d.prov D D ⊢ |==> (
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half BornPh.ropen ∗
      kbStageB c γf g.γb d.prov D D ∗ bootOpened g.γb) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  let d' := { d with db := some D }
  iintro ⟨Hd, Hr, Hp, Hrow, Ha, Hb, Hv, Hv', Hbody, HK⟩
  have hsp := (monoNatAuthOwn_fractional (GF := GF) g.γb 0).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hsp
  ihave Hfull := hsp.2 $$ [Ha Hb]
  · iframe
  have hD : preCreateB D := ⟨bkImage.bkPreImage_metaIdxOf (D := D) hpre, hpre⟩
  imod kbStageB_open c γf g.γb d.prov D hD $$ [$Hfull $HK] with ⟨Hs, HK, #Hopened⟩
  imod ghostVar_update_halves BornPh.ropen g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv HK Hopened
  iunfold dataRepB
  iexists d'
  iframe Hd Hrow
  isplitl [Hr]; · iexact Hr
  isplitl [Hp]; · iexact Hp
  iexists 1
  iframe Hs
  isplitr; · iunfold preFinB; iright; ipureintro; decide
  iexists BornPh.ropen
  iframe

/-- I-F. The pending Finalize token rules out stages 2 and 3. The open
receipt rules out stage 0. Deposit the token and record the stage-2
lower bound without changing the directory or the pair. -/
theorem bornRep_finalize (r : Option Nat) (Dl Dn : Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half BornPh.ropen ∗
      kbStageB c γf g.γb r Dl Dn ∗ bootOpened g.γb ∗ token g.γpf ⊢ |==> (
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half BornPh.ropen ∗
      kbStageB c γf g.γb r Dl Dn ∗ monoNatLbOwn g.γb 2) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, HK, #Hopened, Ht⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hr, Hp, Hrow, %n, Hn, Hpf, %ph, Hv', Hbody⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  iunfold bootOpened at Hopened
  icases monoNatLbOwn_valid g.γb _ n 1 $$ Hn Hopened with %h1
  ihave %h2 := preFinB_lt g.γpf g.γb _ n $$ Ht Hpf Hn
  have hn : n = 1 := by omega
  subst n
  imod kbStageB_finalize c γf g.γb g.γpf r Dl Dn $$ Hn HK Ht with ⟨Hn, HK, Hpf'⟩
  ihave #Hfin := monoNatLbOwn_get g.γb _ 2 $$ Hn
  imodintro
  iframe Hv HK Hfin
  iunfold dataRepB
  iexists d
  iframe Hd Hr Hp Hrow
  iexists 2
  iframe Hn Hpf'
  iexists BornPh.ropen
  iframe Hv'
  rw [show dataBodyB c eqD L γf g WLb 2 d .ropen = dataBodyB c eqD L γf g WLb 1 d .ropen from rfl]
  iexact Hbody

/-- I-F, I-B. At Start, close the boot window on the current payload.
An opened or running backend keeps its physical resources when the
certificate narrows. If already closed, simply read the lower bound. -/
theorem bornRep_narrow (ph : BornPh) (hph : ph = .ropen ∨ ph = .run)
    (r : Option Nat) (Dl Dn : Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half ph ∗
      kbStageB c γf g.γb r Dl Dn ∗ monoNatLbOwn g.γb 2 ∗
      srvImageOn c.γ (metaIdx Dl) Dl ∗ srvImageOn c.γ (metaIdx Dn) Dn ⊢ |==> (
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half ph ∗
      kbStageB c γf g.γb r Dl Dn ∗ bootClosed g.γb) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, HK, #Hfin, #Hil, #Hin⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hr, Hp, Hrow, %n, Hn, Hpf, %ph', Hv', Hbody⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph'
  subst hph'
  icases monoNatLbOwn_valid g.γb _ n 2 $$ Hn Hfin with %h2
  by_cases hn : n = 2
  · subst n
    imod kbStageB_narrow c γf g.γb r Dl Dn $$ Hn HK Hil Hin with ⟨Hn, HK, #Hclosed⟩
    imodintro
    iframe Hv HK Hclosed
    iunfold dataRepB
    iexists d
    iframe Hd Hr Hp Hrow
    iexists 3
    iframe Hn
    isplitl [Hpf]
    · iunfold preFinB at Hpf; iunfold preFinB
      icases Hpf with (Hpair | %h)
      · ileft; iexact Hpair
      · omega
    iexists ph
    iframe Hv'
    have hsame : dataBodyB c eqD L γf g WLb 3 d ph = dataBodyB c eqD L γf g WLb 2 d ph := by
      rcases hph with rfl | rfl <;> rfl
    rw [hsame]
    iexact Hbody
  · ihave #Hlb := monoNatLbOwn_get g.γb _ n $$ Hn
    ihave #Hclosed := monoNatLbOwn_le 3 (by omega) $$ Hlb
    imodintro
    iunfold bootClosed
    iframe Hv HK Hclosed
    iunfold dataRepB
    iexists d
    iframe Hd Hr Hp Hrow
    iexists n
    iframe Hn Hpf
    iexists ph
    iframe


variable (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
  [∀ j, Timeless (WLb j)] (E : CoPset) (hE : (↑dataBN : CoPset) ⊆ E)

include hE in
/-- I-B. Apply a local update through the existing store handle. The
non-crash token excludes the crashed state and is returned to the caller. -/
private theorem bornStore_update (P Q : IProp GF)
    (step : dataRepB c eqD L g γd γf WLb ∗ P ⊢ |==> (dataRepB c eqD L g γd γf WLb ∗ Q)) :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ notCrashed -∗ P ={E}=∗ notCrashed ∗ Q := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hs Hnc HP
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod step $$ [$Hrep $HP] with ⟨Hrep, HQ⟩
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  iframe

include hE in
/-- I-F, I-B. At Finalize, the store handle and the caller's current
payload suffice to advance the stage. -/
theorem bornStore_finalize (r : Option Nat) (Dl Dn : Data) :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ notCrashed -∗
      ghostVar g.γv (1 : Qp).half BornPh.ropen ∗ kbStageB c γf g.γb r Dl Dn ∗
        bootOpened g.γb ∗ token g.γpf ={E}=∗
      notCrashed ∗ ghostVar g.γv (1 : Qp).half BornPh.ropen ∗
        kbStageB c γf g.γb r Dl Dn ∗ monoNatLbOwn g.γb 2 :=
  bornStore_update c eqD L g γd γf WLb img E hE _ _ (bornRep_finalize c eqD L g γd γf WLb r Dl Dn)

include hE in
/-- I-F, I-L. Start supplies the strict images for the current pair.
The store closes before the caller obtains permission for the first Save. -/
theorem bornStore_narrow (ph : BornPh) (hph : ph = .ropen ∨ ph = .run)
    (r : Option Nat) (Dl Dn : Data) :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ notCrashed -∗
      ghostVar g.γv (1 : Qp).half ph ∗ kbStageB c γf g.γb r Dl Dn ∗ monoNatLbOwn g.γb 2 ∗
        srvImageOn c.γ (metaIdx Dl) Dl ∗ srvImageOn c.γ (metaIdx Dn) Dn ={E}=∗
      notCrashed ∗ ghostVar g.γv (1 : Qp).half ph ∗ kbStageB c γf g.γb r Dl Dn ∗ bootClosed g.γb :=
  bornStore_update c eqD L g γd γf WLb img E hE _ _ (bornRep_narrow c eqD L g γd γf WLb ph hph r Dl Dn)

end Perennial.EtcdGrove.etcd_dist.Skel
