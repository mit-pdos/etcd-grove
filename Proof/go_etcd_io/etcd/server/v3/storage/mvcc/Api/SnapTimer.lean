/-
A snapshot temporarily needs the full backend token. Keep a quarter in a
separate invariant while the store is running. During a snapshot, replace
the quarter with the frozen writer's observation. A timer commit in either
state gets an image at its current log and compaction revision.

The invariant lies under mvccN, alongside writerN and regN. We can exchange
the resources, freeze the writer and commit the client's update in one
fancy update. No invariant is left open across the backend call.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapFreeze
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section
set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial.EtcdGrove.mvcc.api

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- A pure consequence, the resources kept. -/
private theorem keep_pure {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ P ∗ ⌜φ⌝ :=
  (and_intro .rfl h).trans persistent_and_sep_mp

/-- A frozen flag down excludes a freezer's loan of the registration (`CmpSteps`'s). -/
private theorem slotFl_regLentC (γ : StoreNames) : slotFl (GF := GF) γ 1 false ∗ regLent γ ⊢ False := by
  unfold slotFl regLent
  cases γ.kb with
  | none => simp only; iintro ⟨-, H⟩; iexact H
  | some d =>
    simp only
    iintro ⟨H1, -, H2⟩
    ihave %Hv := ghostVar_valid_2 γ.api.frz false 1 true (1 : Qp).half.half $$ H1 H2
    exact absurd Hv.1 (Qp_one_add_not_le _)

/-- **mvcc's namespace holds the writer's and the registration's invariants**, disjoint
(`mvccImage_commitE.law`'s mask). -/
theorem mvccN_writer_reg {E : CoPset} (hE : (↑mvccN : CoPset) ⊆ E) :
    (↑writerN : CoPset) ⊆ E ∧ (↑regN : CoPset) ⊆ E \ ↑writerN :=
  ⟨nclose_subseteq' "writer" hE, fun x hx => CoPset.in_diff.2 ⟨nclose_subseteq' "reg" hE x hx,
    fun hp => ndot_ne_disjoint mvccN (show "reg" ≠ "writer" by decide) x ⟨hx, hp⟩⟩⟩

theorem lateW_regdAt (E : CoPset) (h1 : ↑writerN ⊆ E) (h2 : ↑regN ⊆ E ∖ ↑writerN) (s s' : Loc) (γ : StoreNames)
    (a : AbsNames) (h : γ.api = a)
    (d : KBReal) (hk : γ.kb = some d) (q : Qp) (dq : DFrac) (o : StoreObjs) :
    ⊢ writerInv (GF := GF) s γ -∗ writerReg s' γ -∗ shareTok a q -∗ curAt γ dq o -∗
      lateW d.gx ={E}=∗ shareTok a q ∗ curAt γ dq o ∗ storeRegd s' γ ∗ writerRes s' γ := by
  have : Inhabited PhysNames := ⟨γ.phys⟩
  have : Inhabited StoreObjs := ⟨o⟩
  iintro #Hi #Hrg HF Hpin HW
  iunfold writerInv at Hi
  imod inv_acc (E := E) (N := writerN) (P := writerInvBody (GF := GF) s γ)
    h1 $$ Hi with ⟨HP, Hclose⟩
  iunfold writerInvBody at HP
  icases HP with (⟨%p, %o', >Hc, HP⟩ | ⟨-, -, >HFr, -⟩)
  rotate_left 1
  · iexfalso
    icases (slotFr_some h).1 $$ HFr with HFr
    iapply shareTok_excl a q $$ [HFr HF]
    iframe HFr HF
  ihave %Hv := curAt_pin γ p _ _ o o' $$ [Hpin Hc]
  · iframe Hpin Hc
  obtain ⟨rfl, rfl⟩ := Hv
  rw [StoreNames.withPhys_self]
  icases HP with (⟨>Hfz, HT⟩ | ⟨-, >HF'⟩)
  rotate_left 1
  · iexfalso
    icases (slotF_some h).1 $$ HF' with HF'
    iapply shareTok_excl a q $$ [HF' HF]
    iframe HF' HF
  ihave HW : storeW (GF := GF) s' γ $$ [HW]
  · unfold storeW; rw [hk]; iexact HW
  imod storeW_open s' γ (E \ ↑writerN) h2 (slotFl γ 1 false) (slotFl_regLentC γ)
    $$ Hrg Hfz HW with ⟨HWr, #Hreg, Hfz⟩
  imod Hclose $$ [Hc Hfz HT] with -
  · inext; iunfold writerInvBody; ileft; iexists γ.phys, o'; rw [StoreNames.withPhys_self]
    iframe Hc; ileft; iframe Hfz HT
  imodintro; iframe HF Hpin Hreg HWr

/-- **The batch lock's holder registers the store** (2026-12-05, `mvccRegd_open.law`): with a share
of the backend token (excluding the frozen and the restoring writer, whose deposits are the whole
token), the writer's invariant is checked in, its frozen flag down excludes a freezer's loan of the
registration, and the registration's invariant registers the store (`storeW_open`): the lock's
resource is the registered store's writer's resource. No later credit. At any mask holding
`mvccN` (`mvccN_writer_reg`). -/
theorem lateW_regd (E : CoPset) (hE : (↑mvccN : CoPset) ⊆ E) (s s' : Loc) (γ : StoreNames)
    (a : AbsNames) (h : γ.api = a)
    (d : KBReal) (hk : γ.kb = some d) (q : Qp) (dq : DFrac) (o : StoreObjs) :
    ⊢ writerInv (GF := GF) s γ -∗ writerReg s' γ -∗ shareTok a q -∗ curAt γ dq o -∗
      lateW d.gx ={E}=∗ shareTok a q ∗ curAt γ dq o ∗ storeRegd s' γ ∗ writerRes s' γ :=
  lateW_regdAt E (mvccN_writer_reg hE).1 (mvccN_writer_reg hE).2 s s' γ a h d hk q dq o

/-- Read the registered writer using only the two invariants and the
physical pin. This is the common argument for an ordinary commit and
a timer commit outside a snapshot. -/
theorem commitAt (E : CoPset) (hw : ↑writerN ⊆ E) (hr : ↑regN ⊆ E ∖ ↑writerN)
    (s s' : Loc) (γ : StoreNames) (p : PhysNames) (o : StoreObjs) (d : KBReal)
    (hk : (γ.withPhys p).kb = some d) (hcm : d.cm = true)
    (σ : MvccState) (q : Qp) (S : backend.Data) (X : backend.VData) :
    let P := iprop(mvccStateI (GF := GF) γ.api σ ∗ shareTok γ.api q ∗
      curAt (γ.withPhys p) (DFrac.own q.half.half.half) o ∗ mvccW d.gx ∗
      backend.viewAtD d.γB d.P (backend.sData d.P S) X ∗ backend.dlsOwn d.γB X ∗
      backend.fkdOwn d.γB (backend.fkVals S))
    writerInv s (γ.withPhys p) ∗ writerReg s' (γ.withPhys p) ∗ P ={E}=∗
      P ∗ ⌜σ.pending = none⌝ ∗ □ mvccRegd d ∗ ∃ u : Bool, □ mvccImage S σ.log σ.crev u := by
  intro P
  unfold P
  iintro ⟨#Hwp,#Hrg,Hσ,HF,Hcur,HW,Hva,Hdl,Hfk⟩
  unfold mvccW
  imod lateW_regdAt E hw hr s s' ((γ : StoreNames).withPhys p) (γ : StoreNames).api rfl d hk q _ o $$
    Hwp Hrg HF Hcur HW with ⟨HF, Hcur, #Hreg, HWr⟩
  ihave #Hr := (storeRegd_some ((γ : StoreNames).withPhys p) d hk s').1 $$ Hreg
  ihave #Hrd : mvccRegd (GF := GF) d $$ []
  · iunfold mvccRegd
    iexists s', ((γ : StoreNames).withPhys p)
    iframe Hr
    ipureintro; exact ⟨hk, hcm⟩
  -- the writer's invariant again: checked in, its slot at the client's state
  have : Inhabited PhysNames := ⟨γ.phys⟩
  have : Inhabited StoreObjs := ⟨o⟩
  ihave #Hwp' := Hwp
  iunfold writerInv at Hwp'
  imod inv_acc (E := E) (N := writerN)
    (P := writerInvBody (GF := GF) s ((γ : StoreNames).withPhys p))
    hw $$ Hwp' with ⟨HP, Hclose⟩
  iunfold writerInvBody at HP
  icases HP with (⟨%p', %o', >Hc, HP⟩ | ⟨-, -, >HFr, -⟩)
  rotate_left 1
  · iexfalso
    icases (slotFr_some (γ := (γ : StoreNames).withPhys p) (a := (γ : StoreNames).api) rfl).1 $$ HFr with HFr
    iapply shareTok_excl (γ : StoreNames).api q $$ [HFr HF]
    iframe HFr HF
  ihave %Hv := curAt_pin ((γ : StoreNames).withPhys p) p' _ _ o o' $$ [Hcur Hc]
  · iframe Hcur Hc
  obtain ⟨rfl, hp'⟩ := Hv
  subst hp'
  rw [StoreNames.withPhys_self]
  icases HP with (⟨>Hfz, HT⟩ | ⟨-, >HF'⟩)
  rotate_left 1
  · iexfalso
    icases (slotF_some (γ := (γ : StoreNames).withPhys p) (a := (γ : StoreNames).api) rfl).1 $$ HF' with HF'
    iapply shareTok_excl (γ : StoreNames).api q $$ [HF' HF]
    iframe HF' HF
  icases HT with (⟨HwL, HwReg⟩ | ⟨>Hwk', HT⟩)
  rotate_left 1
  · iexfalso
    iunfold writerRes at HWr
    icases HWr with ⟨%Lb, Hwk, -⟩
    iunfold writerKey at Hwk Hwk'
    ihave %Hv := ghostVar_valid_2 _ () 1 () 1 $$ Hwk Hwk'
    exact absurd Hv.1 (Qp_one_add_not_le _)
  ihave HwL := later_mono (writerL_split s ((γ : StoreNames).withPhys p)).1 $$ HwL
  icases HwL with ⟨%L, >Hwv, >HY, >#Hcert, HLR⟩
  icases (slotY_some (γ := (γ : StoreNames).withPhys p) rfl L).1 $$ HY with ⟨%c, Hac, Hpw, Hrc, Hwc⟩
  iunfold mvccStateI at Hσ
  icases Hσ with ⟨Ha, Hp, Hcr, Hnl, %Hreach, #Hrcm⟩
  iunfold absPart at Ha Hac
  simp only [StoreNames.withPhys_api]
  icombine Ha Hac gives %Hag
  obtain ⟨-, Hag⟩ := Hag
  have hL : L = σ.log := (Prod.mk.inj Hag).1.symm
  have hc : c = σ.crev := (Prod.mk.inj Hag).2.symm
  subst hL hc
  iunfold pndPart at Hp Hpw
  icombine Hp Hpw gives %Hpe
  obtain ⟨-, Hpe⟩ := Hpe
  -- the lock's writer's resource observed at the state, kept
  icases keep_pure (snapObs_writerRes s' ((γ : StoreNames).withPhys p) d hk hcm σ.log σ.crev
    (backend.sData d.P S) X (backend.fkVals S)) $$ [HWr Hwv Hrc Hva Hdl Hfk]
    with ⟨⟨HWr, Hwv, Hrc, Hva, Hdl, Hfk⟩, %Hobs⟩
  · iframe HWr Hwv Hrc Hva Hdl Hfk
  ihave #Hc2 := Hcert
  iunfold idxCert at Hc2
  icases Hc2 with ⟨-, %Hlwf, -, #Hrcp⟩
  obtain ⟨u, hu⟩ := imageOk_of_snapObsOk σ Hreach ⟨Hlwf.2.1, Hlwf.2.2⟩ d.P
    (by simp [KBReal.P]) S Hobs
  imod Hclose $$ [Hc Hfz Hwv HLR Hac Hpw Hrc Hwc HwReg] with -
  · inext
    iunfold writerInvBody
    ileft
    iexists ((γ : StoreNames).withPhys p).phys, o'
    rw [StoreNames.withPhys_self]
    iframe Hc
    ileft
    iframe Hfz
    ileft
    iframe HwReg
    iapply (writerL_split s ((γ : StoreNames).withPhys p)).2
    iexists σ.log
    iframe Hwv HLR Hcert
    iapply (slotY_some (γ := (γ : StoreNames).withPhys p) (a := (γ : StoreNames).api) rfl σ.log).2
    iexists σ.crev
    isplitl [Hac]
    · iunfold absPart; iexact Hac
    isplitl [Hpw]
    · iunfold pndPart; iexact Hpw
    isplitl [Hrc]
    · iexact Hrc
    iexact Hwc
  imodintro
  isplitl [Ha Hp Hcr Hnl HF Hcur HWr Hva Hdl Hfk]
  · iframe HF Hcur Hva Hdl Hfk
    isplitl [Ha Hp Hcr Hnl]
    · iunfold mvccStateI
      iunfold absPart
      iunfold pndPart
      iframe
      iframe Hrcm; ipureintro; exact Hreach
    unfold lateW
    iright
    iexists s', ((γ : StoreNames).withPhys p)
    iframe Hr HWr
  isplitr
  · ipureintro; exact Hpe
  iframe Hrd
  iexists u
  imodintro
  iunfold mvccImage
  iframe Hrcp
  ipureintro; exact hu

namespace TimerSlot

abbrev timerN := mvccN .@ "timer"

variable (H : IProp GF)

/-- The timer has the persistent handles H. With the contents T it can
observe the actual state at a commit and put all linear resources back. -/
def usable (a : AbsNames) (d : KBReal) (T : IProp GF) : Prop :=
  Timeless T ∧ ∀ (τ : MvccState) (Pk : IProp GF) (S : backend.Data) (X : backend.VData)
    (E : CoPset), (↑writerN : CoPset) ⊆ E → (↑regN : CoPset) ⊆ E ∖ ↑writerN →
    let O := backend.obsInX d.γB d.P (mvccW d.gx) Pk S X
    □ H ∗ T ∗ mvccStateI a τ ∗ O ={E}=∗
      (∃ u : Bool, □ mvccImage S τ.log τ.crev u) ∗ T ∗ mvccStateI a τ ∗ O

abbrev live (r : GName) : IProp GF := dghostVar r (DFrac.own (1 : Qp).half) false
variable {K : Type} [Pos.Countable K] [Inhabited K] (F : K → IProp GF)
abbrev key (g : GName) (k : K) : IProp GF := dghostVar g (DFrac.own (1 : Qp).half) (some k)

/-- The live half stays with the timer and the matching key with the
snapshot caller. Only both halves together permit retirement. The
countable index identifies T without spending a later credit. -/
abbrev slotBody (a : AbsNames) (d : KBReal) (r g : GName) : IProp GF :=
  iprop((dghostVar r DFrac.discard true ∗ dghostVar g DFrac.discard (none : Option K)) ∨
    live r ∗ ∃ k : K, key g k ∗ ⌜usable H a d (F k)⌝ ∗ F k)
abbrev slot (a : AbsNames) (d : KBReal) (r g : GName) : IProp GF :=
  inv timerN (slotBody H F a d r g)

theorem startSlot (a : AbsNames) (d : KBReal) (k : K) (h : usable H a d (F k)) (E : CoPset) :
    F k ={E}=∗ ∃ r g : GName, slot H F a d r g ∗ live r ∗ key g k := by
  iintro HT
  imod dghostVar_alloc (GF := GF) (some k) with ⟨%g, Hg⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%r, Hr⟩
  icases dghostVar_halves g (some k) $$ Hg with ⟨Hg, Hg'⟩
  icases dghostVar_halves r false $$ Hr with ⟨Hr, Hr'⟩
  iexists r, g
  isplitr [Hr Hg]
  · iunfold slot; iapply inv_alloc; iunfold slotBody
    inext; iright; isplitl [Hr']; · iexact Hr'
    iexists k; iframe Hg' HT; ipureintro; exact h
  imodintro; isplitl [Hr]; · iexact Hr
  iexact Hg

theorem readSlot (a : AbsNames) (d : KBReal) (r g : GName) (τ : MvccState)
    (Pk : IProp GF) (S : backend.Data) (X : backend.VData) (E : CoPset)
    (hE : (↑mvccN : CoPset) ⊆ E) :
    let O := backend.obsInX d.γB d.P (mvccW d.gx) Pk S X
    slot H F a d r g ∗ □ H ∗ live r ∗ mvccStateI a τ ∗ O ={E}=∗
      (∃ u : Bool, □ mvccImage S τ.log τ.crev u) ∗ live r ∗ mvccStateI a τ ∗ O := by
  intro O
  iunfold slot; iunfold slotBody
  iintro ⟨#Hi, #Hhandle, Hr, Hσ, Ho⟩
  imod inv_acc (N := timerN) (nclose_subseteq' "timer" hE) $$ Hi with ⟨H, Hclose⟩
  icases H with (⟨>Hdone, -⟩ | ⟨Hr', %k, Hg, >%ht, HT⟩)
  · iexfalso
    ihave %he := dghostVar_agree r _ _ _ _ $$ Hr Hdone
    cases he
  haveI := ht.1
  imod HT
  imod ht.2 τ Pk S X (E ∖ ↑timerN) ?_ ?_ $$ [$Hhandle $HT $Hσ $Ho] with ⟨Himg, HT, Hσ, Ho⟩
  · intro p hp
    exact CoPset.in_diff.2 ⟨nclose_subseteq' "writer" hE p hp,
      fun e => ndot_ne_disjoint mvccN (show "writer" ≠ "timer" by decide) p ⟨hp, e⟩⟩
  · intro p hp
    exact CoPset.in_diff.2 ⟨CoPset.in_diff.2 ⟨nclose_subseteq' "reg" hE p hp,
      fun e => ndot_ne_disjoint mvccN (show "reg" ≠ "timer" by decide) p ⟨hp, e⟩⟩,
      fun e => ndot_ne_disjoint mvccN (show "reg" ≠ "writer" by decide) p ⟨hp, e⟩⟩
  imod Hclose $$ [Hr' Hg HT] with -
  · iright; iframe Hr'; iexists k; iframe Hg; inext; iframe HT; ipureintro; exact ht
  imodintro; iframe Himg Hr Hσ Ho

/-- With the key, the caller gets the exact resource it deposited.
Replace it with another usable observation, or retire the slot by
surrendering the timer's live half as well. -/
theorem openSlot (a : AbsNames) (d : KBReal) (r g : GName) (k : K)
    (E : CoPset) (hE : ↑timerN ⊆ E) :
    slot H F a d r g ∗ key g k ={E, E ∖ ↑timerN}=∗ F k ∗
      ((∀ j : K, ⌜usable H a d (F j)⌝ -∗ F j ={E ∖ ↑timerN, E}=∗ key g j) ∧
       (live r ={E ∖ ↑timerN, E}=∗ emp)) := by
  iunfold slot; iunfold slotBody
  iintro ⟨#Hi, Hg⟩
  imod inv_acc hE $$ Hi with ⟨H, Hclose⟩
  icases H with (⟨-, >Hdone⟩ | ⟨>Hr, %k', >Hg', >%ht, HT⟩)
  · iexfalso
    ihave %he := dghostVar_agree g _ _ _ _ $$ Hg Hdone
    cases he
  ihave %he := dghostVar_agree g _ _ _ _ $$ Hg Hg'
  cases he
  haveI := ht.1
  imod HT
  imodintro
  iframe HT
  isplit
  · iintro %j %hu HU
    imod dghostVar_update_halves (some j) g _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
    imod Hclose $$ [Hr Hg' HU] with -
    · inext; iright; iframe Hr; iexists j; iframe Hg' HU; ipureintro; exact hu
    imodintro; iexact Hg
  · iintro Hr'
    imod dghostVar_update_halves true r _ _ $$ Hr Hr' with ⟨Hr, -⟩
    imod dghostVar_persist r _ _ $$ Hr with #Hr
    imod dghostVar_update_halves (none : Option K) g _ _ $$ Hg Hg' with ⟨Hg, -⟩
    imod dghostVar_persist g _ _ $$ Hg with #Hg
    imod Hclose $$ [] with -
    · inext; ileft; iframe Hr Hg
    imodintro; itrivial

abbrev exchangeMask := (⊤ : CoPset) ∖ ↑timerN
theorem writerMask : (↑writerN : CoPset) ⊆ exchangeMask :=
  fun p hp => CoPset.in_diff.2 ⟨CoPset.mem_full,
    fun e => ndot_ne_disjoint mvccN (show "writer" ≠ "timer" by decide) p ⟨hp, e⟩⟩
theorem regMask : (↑regN : CoPset) ⊆ exchangeMask :=
  fun p hp => CoPset.in_diff.2 ⟨CoPset.mem_full,
    fun e => ndot_ne_disjoint mvccN (show "reg" ≠ "timer" by decide) p ⟨hp, e⟩⟩
theorem regMaskWithinWriter : (↑regN : CoPset) ⊆ exchangeMask ∖ ↑writerN :=
  fun p hp => CoPset.in_diff.2 ⟨regMask p hp,
    fun e => ndot_ne_disjoint mvccN (show "reg" ≠ "writer" by decide) p ⟨hp, e⟩⟩
theorem clientMask : (⊤ : CoPset) ∖ ↑mvccN ⊆ exchangeMask :=
  fun p hp => CoPset.in_diff.2 ⟨CoPset.mem_full, fun e =>
    (CoPset.in_diff.1 hp).2 (nclose_subseteq' "timer" (CoPset.subseteq_refl : (↑mvccN : CoPset) ⊆ ↑mvccN) p e)⟩

/-- The active tag is none. A frozen tag records both store locations
and the names needed to recover the snapshot's observation. -/
abbrev Tag := Option (Loc × Loc × PhysNames × FrozenIndex)
abbrev quarter := (1 : Qp).half.half
abbrev callerShare := (1 : Qp).half + quarter

theorem shares_add : callerShare + quarter = 1 := by
    rw [show callerShare + quarter = (1 : Qp).half + (quarter + quarter) from Subtype.ext (Rat.add_assoc _ _ _)]
    unfold quarter; rw [Qp.half_add_half, Qp.half_add_half]

abbrev active (γ : StoreNames) (p₀ : PhysNames) (o : StoreObjs) : IProp GF :=
  iprop(shareTok γ.api quarter ∗ curAt (γ.withPhys p₀) (.own quarter.half.half.half) o)
def resources (γ : StoreNames) (p₀ : PhysNames) (o : StoreObjs) (d : KBReal) : Tag → IProp GF
  | none => active γ p₀ o
  | some (s, s', p, i) => frozenRead s s' (γ.withPhys p) d i

abbrev handles (s s' : Loc) (γ : StoreNames) (p : PhysNames) : IProp GF :=
  iprop(writerInv s (γ.withPhys p) ∗ writerReg s' (γ.withPhys p))

theorem active_usable (s s' : Loc) (γ : StoreNames) (p : PhysNames) (o : StoreObjs)
    (d : KBReal) (hk : (γ.withPhys p).kb = some d) (hc : d.cm = true) :
    usable (handles (GF := GF) s s' γ p) γ.api d (active γ p o) := by
  refine ⟨by unfold active; infer_instance, ?_⟩
  intro σ Pk S X E h1 h2 O
  unfold O backend.obsInX
  iintro ⟨#Hh, ⟨Ht, Hcur⟩, Hs, HW, HPk, Hva, Hdl, Hhk, Hrb, Hfk, %hwf⟩
  iunfold handles at Hh
  icases Hh with ⟨#Hwi, #Hrg⟩
  imod commitAt E h1 h2 s s' γ p o d hk hc σ quarter S X $$
    [Ht Hcur Hs HW Hva Hdl Hfk] with ⟨⟨Hs, Ht, Hcur, HW, Hva, Hdl, Hfk⟩, -, -, Himg⟩
  · iframe Hwi Hrg Ht Hcur Hs HW Hva Hdl Hfk
  imodintro
  iunfold active
  iframe Himg Ht Hcur Hs HW HPk Hva Hdl Hhk Hrb Hfk
  ipureintro; exact hwf

end TimerSlot
end Perennial.EtcdGrove.mvcc.api
