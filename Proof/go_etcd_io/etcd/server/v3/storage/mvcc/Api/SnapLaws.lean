/-
**The snapshot image's laws of mvcc's API** (stage 2, M2, 2026-11-05: `notes/mvcc-api-risk.md`,
M2), over the sealed definitions (`Api.lean`: `mvccImage`, its pure part `snap.imageOk`,
`Api/SnapImage.lean`). Lean-first (no Rocq counterpart).
- `mvccImage_fresh.law_holds`: a fresh backend's data is the empty history's image, its receipt
  `⧖ 0` allocated (`preceipt_zero`);
- `mvccW_alloc.law_holds` (M3): the registration slot, unset, in two halves.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapFreeze
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **`mvccImage_fresh.law`**: no change, so the receipt `⧖ 0`; the facts `snap.imageOk_fresh`. -/
theorem mvccImage_fresh.law_holds : mvccImage_fresh.law (GF := GF) := by
  intro D hk hs hf
  iintro
  imod preceipt_zero (GF := GF) with #H0
  imodintro
  unfold mvccImage
  isplitl
  · rw [show logCh mvccStart.log = 0 from rfl]
    iexact H0
  · ipureintro; exact snap.imageOk_fresh D hk hs hf

instance isMvcc_persistent (kv : GoInterface) (γ : MvccName) :
    Persistent (isMvcc (GF := GF) kv γ) := by
  unfold isMvcc; infer_instance

/-- **A store's handle is a store's** (a plain store, or the watchable store's inner one). -/
private theorem isMvcc_store (kv : GoInterface) (γ : MvccName) :
    isMvcc (GF := GF) kv γ ⊢ ∃ s : Loc, isStore s (γ : StoreNames) := by
  iintro Hmv
  iunfold isMvcc at Hmv
  icases Hmv with #(⟨Hmv, %Hwq⟩ | Hmv)
  · iunfold isMvccPlain at Hmv
    icases Hmv with ⟨%s, -, #Hs, -, -⟩
    iexists s; iexact Hs
  · iunfold isMvccWatchable at Hmv
    icases Hmv with ⟨%s, %st, %γw, %Hk, #Hws, -, -⟩
    iexists st
    ihave #Hs := isWatchableStore_isStore s st γw $$ Hws
    obtain ⟨-, hγ⟩ := Hk
    rw [← hγ]
    iexact Hs

/-- **The backend share is fractional** (`persistent.law`'s last conjunct): the token's and the
writer's fragment's parts split and join, the two parts' physical names agreeing. -/
instance mvccBackend_fractional (γ : MvccName) (B : MvccStorage) (Pk : IProp GF) :
    Fractional (fun q => mvccBackend (GF := GF) γ q B Pk) where
  fractional q1 q2 := by
    unfold mvccBackend
    have ht := (dghostVar_fractional (GF := GF) ((γ : StoreNames).api).tok ()).fractional q1 q2
    have hq : (q1 + q2).half.half.half = q1.half.half.half + q2.half.half.half := by
      rw [Qp_half_add, Qp_half_add, Qp_half_add]
    constructor
    · iintro ⟨HF, %p, %o, %d, Hc, %Hd, #Hb, #Hrg, #Hhp, #Hwt⟩
      iunfold shareTok at HF
      icases ht.1 $$ HF with ⟨HF1, HF2⟩
      rw [hq]
      icases ((curAt_fractional (GF := GF) ((γ : StoreNames).withPhys p) o).fractional
        q1.half.half.half q2.half.half.half).1 $$ Hc with ⟨Hc1, Hc2⟩
      isplitl [HF1 Hc1]
      · iunfold shareTok; iframe HF1; iexists p, o, d; iframe Hc1 Hb Hrg Hhp Hwt; ipureintro; exact Hd
      · iunfold shareTok; iframe HF2; iexists p, o, d; iframe Hc2 Hb Hrg Hhp Hwt; ipureintro; exact Hd
    · iintro ⟨⟨HF1, %p, %o, %d, Hc1, %Hd, #Hb, #Hrg, #Hhp, #Hwt⟩, ⟨HF2, %p', %o', %d', Hc2, %Hd', -, -, -⟩⟩
      ihave %Hv := curAt_agree ((γ : StoreNames).withPhys p) ((γ : StoreNames).withPhys p') rfl
        _ _ o o' $$ [Hc1 Hc2]
      · iframe Hc1 Hc2
      obtain ⟨ho, hp⟩ := Hv
      have hp' : p = p' := hp
      subst hp' ho
      have hdd : d = d' := by
        have h1 := Hd.1; have h2 := Hd'.1; rw [h1] at h2; cases h2; rfl
      subst hdd
      iunfold shareTok at HF1 HF2
      isplitl [HF1 HF2]
      · iunfold shareTok; iapply ht.2; iframe HF1 HF2
      iexists p, o, d
      rw [hq]
      isplitl [Hc1 Hc2]
      · iapply ((curAt_fractional (GF := GF) ((γ : StoreNames).withPhys p) o).fractional
          q1.half.half.half q2.half.half.half).2
        iframe Hc1 Hc2
      iframe Hb Hrg Hhp Hwt
      ipureintro; exact Hd

/-- **`mvccBackend_agree.law`**: two shares hold parts of the store's current physical names,
which agree, so the same backend. -/
theorem mvccBackend_agree.law_holds : mvccBackend_agree.law (GF := GF) := by
  intro γ q q' B B' Pk Pk'
  unfold mvccBackend
  iintro ⟨⟨-, %p, %o, %d, Hc1, %Hd, -, -, -⟩, ⟨-, %p', %o', %d', Hc2, %Hd', -, -, -⟩⟩
  ihave %Hv := curAt_agree (((γ : StoreNames)).withPhys p) ((γ : StoreNames).withPhys p') rfl
    _ _ o o' $$ [Hc1 Hc2]
  · iframe Hc1 Hc2
  ipureintro
  obtain ⟨-, hp⟩ := Hv
  have hp' : p = p' := hp
  subst hp'
  obtain ⟨h1, -, rfl⟩ := Hd
  obtain ⟨h2, -, rfl⟩ := Hd'
  rw [h1] at h2
  cases h2
  rfl

/-- **`mvccBackend_join.law`** (B3, 2026-12-06): the fractional join, keeping the first share's
persistent parts (its `isBackend`, registration, `hookP` and write-back supply at `P1`); the second share's token and
fragment are timeless, so they come out of the later. -/
theorem mvccBackend_join.law_holds : mvccBackend_join.law (GF := GF) := by
  intro γ q1 q2 B P1 P2
  unfold mvccBackend
  have ht := (dghostVar_fractional (GF := GF) ((γ : StoreNames).api).tok ()).fractional q1 q2
  have hq : (q1 + q2).half.half.half = q1.half.half.half + q2.half.half.half := by
    rw [Qp_half_add, Qp_half_add, Qp_half_add]
  iintro ⟨⟨HF1, %p, %o, %d, Hc1, %Hd, #Hb, #Hrg, #Hhp, #Hwt⟩, H2⟩
  icases H2 with ⟨HF2, H2⟩
  imod HF2
  imod later_exists_except0 $$ H2 with ⟨%p', H2⟩
  imod later_exists_except0 $$ H2 with ⟨%o', H2⟩
  imod later_exists_except0 $$ H2 with ⟨%d', H2⟩
  icases H2 with ⟨Hc2, Hd', -⟩
  imod Hc2
  imod Hd' with %Hd'
  imodintro
  ihave %Hv := curAt_agree ((γ : StoreNames).withPhys p) ((γ : StoreNames).withPhys p') rfl
    _ _ o o' $$ [Hc1 Hc2]
  · iframe Hc1 Hc2
  obtain ⟨ho, hp⟩ := Hv
  have hp' : p = p' := hp
  subst hp' ho
  have hdd : d = d' := by
    have h1 := Hd.1; have h2 := Hd'.1; rw [h1] at h2; cases h2; rfl
  subst hdd
  iunfold shareTok at HF1 HF2
  isplitl [HF1 HF2]
  · iunfold shareTok; iapply ht.2; iframe HF1 HF2
  iexists p, o, d
  rw [hq]
  isplitl [Hc1 Hc2]
  · iapply ((curAt_fractional (GF := GF) ((γ : StoreNames).withPhys p) o).fractional
      q1.half.half.half q2.half.half.half).2
    iframe Hc1 Hc2
  iframe Hb Hrg Hhp Hwt
  ipureintro; exact Hd

/-- **`mvccBackend_excl.law`** (B3, 2026-12-06): the share tokens' fractions add up past 1. -/
theorem mvccBackend_excl.law_holds : mvccBackend_excl.law (GF := GF) := by
  intro γ q B B' P P'
  unfold mvccBackend
  iintro ⟨⟨HF1, -⟩, H2⟩
  icases H2 with ⟨HF2, -⟩
  imod HF2
  iunfold shareTok at HF1 HF2
  ihave %Hv := dghostVar_valid_2 _ () _ () _ $$ HF1 HF2
  exact absurd (DFrac.valid_own.1 Hv.1) (Qp_one_add_not_le q)

/-- **`mvccBackend_isBackend.law`** (the server's migration, 2026-11-05): the share's body records
`isBackend` at `mvccW d.gx`. -/
theorem mvccBackend_isBackend.law_holds : mvccBackend_isBackend.law (GF := GF) := by
  intro γ q bk Pk
  unfold mvccBackend
  iintro ⟨-, %p, %o, %d, -, %Hd, #Hb, -, -⟩
  have hd : d = bk := Hd.2.2
  subst hd
  unfold mvccW
  iexact Hb

/-- **`mvccW_alloc.law`** (M3, 2026-11-05): the registration slot allocated unset, its halves the
right to register (`lateReg`) and the batch lock's late-bound resource (`lateW`'s unset branch). -/
theorem mvccW_alloc.law_holds : mvccW_alloc.law (GF := GF) := by
  iintro
  imod dghostVar_alloc (GF := GF) (none : Option (Loc × StoreNames)) with ⟨%gx, H⟩
  rw [dfrac_own_half_half 1]
  icases (dghostVar_split (GF := GF) gx (none : Option (Loc × StoreNames)) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half)) $$ H with ⟨H1, H2⟩
  imodintro
  iexists gx
  unfold mvccWReg mvccW lateReg lateW
  iframe H1
  ileft; iexact H2

/-- **`backendRest_open.law`** (the tester's migration, 2026-11-06, G1): `backendRest` is its parts. -/
theorem backendRest_open.law_holds : backendRest_open.law (GF := GF) := by
  intro γB P K b D
  unfold backendRest
  exact .rfl

/-- **`errVars.law`** (the tester's migration, 2026-11-06, G2; mvccfull's Freeze, 2026-11-10): the
error variables' facts of the package's initialization (`mvccInit`: conjuncts 31-33 and 35-36, and
the last), and two different variables apart: their message cells, and their messages differ
(`errVarApart_of`). -/
theorem errVars.law_holds : errVars.law (GF := GF) := by
  iintro #Hpkg
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, #N1, #N2, #N3, -, #C1, #C2, -, -, -, -, -, -, ⟨#N4, #C3, #C4, -⟩⟩
  iframe N1 N2 N3 N4
  imodintro
  iintro %X %Y %hm
  obtain ⟨hX, hY, hne⟩ := hm
  -- the messages, the proof's: each variable's cell, and two different variables' messages differ
  let ms : List (GoString × GoString) :=
    [(ErrCompacted, go!"mvcc: required revision has been compacted"),
     (ErrFutureRev, go!"mvcc: required revision is a future revision"),
     (ErrEmptyWatcherRange, go!"mvcc: watcher range is empty"),
     (ErrWatcherNotExist, go!"mvcc: watcher does not exist")]
  have key : ∃ m m' : GoString, (X, m) ∈ ms ∧ (Y, m') ∈ ms ∧ m ≠ m' := by
    simp only [errVarNames, List.mem_cons, List.not_mem_nil, or_false] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | exact ⟨_, _,
          by first
            | exact List.mem_cons_self
            | exact List.mem_cons_of_mem _ List.mem_cons_self
            | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)),
          by first
            | exact List.mem_cons_self
            | exact List.mem_cons_of_mem _ List.mem_cons_self
            | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)),
          by decide⟩
  obtain ⟨m, m', hXm, hYm, hmm⟩ := key
  ihave #Hcells : (EtcdGrove.errVarCells ms : IProp GF) $$ []
  · unfold EtcdGrove.errVarCells EtcdGrove.errVarCells EtcdGrove.errVarCells EtcdGrove.errVarCells
      EtcdGrove.errVarCells
    iframe C1 C2 C3 C4
  ihave #HX := EtcdGrove.errVarCells_mem (GF := GF) hXm $$ Hcells
  ihave #HY := EtcdGrove.errVarCells_mem (GF := GF) hYm $$ Hcells
  iapply EtcdGrove.errVarApart_of X Y m m' hmm $$ HX HY

end laws

section snapshot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- I-L. The snapshot and a concurrent commit can observe the same frozen
writer. The snapshot needs a pure observation at the frozen state. The
commit gets a timeless resource it can keep in an invariant and reuse
until thaw. Its observation is indexed by the state it finds at commit.
Only log and compaction revision must agree with the snapshot. -/
theorem snapFrozen_share (s s' : Loc) (γ : StoreNames) (d : KBReal) (hk : γ.kb = some d)
    (hc : d.cm = true) (σ : MvccState) (b : Bool) :
    snapFrozen (GF := GF) s s' γ σ b ⊢
    ∃ (P T : IProp GF),
      ⌜∀ (vd X : backend.VData) (v : backend.FkVals),
        P ∗ lateW d.gx ∗ backend.viewAtD d.γB d.P vd X ∗ backend.dlsOwn d.γB X ∗
          backend.fkdOwn d.γB v ⊢ ⌜b = true ∧ snapObsOk σ.log σ.crev vd v⌝⌝ ∗
      ⌜Timeless T ∧ ∀ (τ : MvccState) (Pk : IProp GF) (S : backend.Data) (X : backend.VData),
        let O := backend.obsInX d.γB d.P (mvccW d.gx) Pk S X
        T ∗ mvccStateI γ.api τ ∗ O ⊢
          (∃ u : Bool, □ mvccImage S τ.log τ.crev u) ∗ T ∗ mvccStateI γ.api τ ∗ O⌝ ∗
      P ∗ T ∗ (P -∗ T -∗ snapFrozen s s' γ σ b) := by
  let A := if b then iprop(absPart (GF := GF) γ.api (1 : Qp).half.half σ.log σ.crev ∗
    idxCert γ.idx σ.log) else iprop(emp)
  iintro H
  icases snapFrozen_split s s' γ d hk hc σ b $$ H with ⟨%P, %hP, Hp, Ht, Ha, Hback⟩
  iexists P, iprop(P ∗ A)
  isplitr; · ipureintro; exact hP.2
  isplitr
  · ipureintro
    haveI := hP.1
    refine ⟨by unfold A; split <;> infer_instance, ?_⟩
    intro τ Pk S X O
    apply persistent_entails_right
    iintro ⟨⟨Ht, Ha⟩, Hσ, Ho⟩
    dsimp only [O]
    iunfold backend.obsInX at Ho
    icases Ho with ⟨HW, -, Hva, Hdl, -, -, Hfk⟩
    iunfold mvccW at HW
    ihave %he := hP.2 (backend.sData d.P S) X (backend.fkVals S) $$ [$Ht $HW $Hva $Hdl $Hfk]
    obtain ⟨rfl, hobs⟩ := he
    isimp only [A, ↓reduceIte] at Ha
    icases Ha with ⟨Ha, #Hcert⟩
    iunfold mvccStateI at Hσ
    icases Hσ with ⟨Hτ, -, -, -, %hr, #Hrc⟩
    iunfold absPart at Ha Hτ
    ihave %he := ghostVar_agree γ.api.abs _ _ _ _ $$ Ha Hτ
    obtain ⟨hL, hc'⟩ := Prod.mk.inj he
    iunfold idxCert at Hcert
    icases Hcert with ⟨-, %hwf, -⟩
    rw [hL, hc'] at hobs
    rw [hL] at hwf
    obtain ⟨u, hu⟩ := imageOk_of_snapObsOk τ hr ⟨hwf.2.1, hwf.2.2⟩ d.P
      (by simp [KBReal.P]) S hobs
    iexists u
    iintro !>
    iunfold mvccImage
    iframe Hrc
    ipureintro; exact hu
  isplitl [Hp]; · iexact Hp
  isplitl [Ht Ha]; · iframe Ht; iexact Ha
  iintro Hp ⟨Ht, Ha⟩
  iapply Hback $$ Hp Ht Ha

/-- **`mvccImage_snapshot.law`** (see the file header): the writer frozen with the whole share, the
registration lent if pending (`writerInv_freezeR`); the client's update committed at once (the state
unchanged, nothing pending), the frozen writer's slot agreeing with `mvccState`; the snapshot taken
with the frozen writer's state lent to the observation (`snapObs`: the batch lock's writer's
resource pins the tracked compaction); the registration given back (`reg_unlend`) and the writer
thawed (`writerInv_thawNL`); the image from the observation (`imageOk_of_snapObsOk`) and the
frozen writer's certificate (the receipt). -/
theorem mvccImage_snapshot.law_holds : mvccImage_snapshot.law (GF := GF) := by
  intro hSnap _ kv
  intro (γ : StoreNames)
  intro bk Pk qo R Q Φ
  iintro %Ψ ⟨#Hpkg, Hmv, HB, Ho, Hwb, Htok, Hrd, HR, #HQ, HAU⟩ HΨ
  ihave ⟨%s, #Hs⟩ := isMvcc_store kv γ $$ Hmv
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p, %o, %d, Hcur, %Hd, #Hbk, #⟨%s', #Hrg⟩, #Hhp, #Hwt⟩
  obtain ⟨hpk, hcm, hd⟩ := Hd
  have hd' : d = bk := hd
  subst hd'
  simp only []
  have hk : ((γ : StoreNames).withPhys p).kb = some d := hpk
  ihave #Hs0 := Hs
  iunfold isStore at Hs0
  iNamed Hs0
  -- freeze the writer with the whole share, the registration lent if pending (no later credit)
  imod writerInv_freezeR s s' ((γ : StoreNames).withPhys p) (γ : StoreNames).api rfl d hk _ o $$
    [Hwi] Hrg HF Hcur with ⟨Hcur, HT⟩
  · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
    iexact Hwi
  -- the client's update at the frozen writer's state: committed now, the state unchanged
  ihave Hst : iprop(|={⊤}=> ∃ (σ : MvccState) (bb : Bool), Φ σ ∗
      snapFrozen s s' ((γ : StoreNames).withPhys p) σ bb ∗ ⌜MvccReachable σ⌝) $$ [HT HAU]
  · ihave HAU := atomic_update_mask_weaken (Eo2 := ⊤) CoPset.subseteq_top $$ HAU
    ihave Hacc := aupd_aacc $$ HAU
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, ⟨Hσ, %Hpn⟩, Hucl⟩
    icases Hucl with ⟨-, Hcommit⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    iunfold mvccState at Hσ
    iunfold mvccStateI at Hσ
    icases Hσ with ⟨Ha, Hp, Hcr, Hnl, %Hreach, #Hrcm⟩
    icases HT with (⟨⟨HwL, HwR⟩, Hfz, HRg⟩ | ⟨Hfz, HK⟩)
    rotate_left 1
    · icases HK with ⟨>HK, >Hd, >Hreg⟩
      imod Hcommit $$ [Ha Hp Hcr Hnl] with HΦσ
      · iunfold mvccState
        iunfold mvccStateI
        iframe
        iframe Hrcm; ipureintro; exact Hreach
      imodintro
      iexists σ, false
      iframe HΦσ
      isplitl
      · iunfold snapFrozen
        simp only [StoreNames.withPhys_api, Bool.false_eq_true, ↓reduceIte]
        iframe Hfz HK Hd Hreg
      · ipureintro; exact Hreach
    · ihave HwL := later_mono (writerL_split s ((γ : StoreNames).withPhys p)).1 $$ HwL
      icases HwL with ⟨%L, >Hwv, >HY, >Hcert, HLR⟩
      icases (slotY_some (γ := (γ : StoreNames).withPhys p) rfl L).1 $$ HY with ⟨%c, Hac, Hpw, Hrc, Hwc⟩
      iunfold absPart at Ha Hac
      simp only [StoreNames.withPhys_api]
      icombine Ha Hac gives %Hag
      obtain ⟨-, Hag⟩ := Hag
      have hL : L = σ.log := (Prod.mk.inj Hag).1.symm
      have hc : c = σ.crev := (Prod.mk.inj Hag).2.symm
      subst hL hc
      imod Hcommit $$ [Ha Hp Hcr Hnl] with HΦσ
      · iunfold mvccState
        iunfold mvccStateI
        iunfold absPart
        iframe
        iframe Hrcm; ipureintro; exact Hreach
      imodintro
      iexists σ, true
      iframe HΦσ
      isplitl
      · iunfold snapFrozen
        simp only [StoreNames.withPhys_api, ↓reduceIte]
        iframe Hwv Hcert HLR HwR Hpw Hrc Hwc Hfz HRg
        iunfold absPart; iexact Hac
      · ipureintro; exact Hreach
  imod Hst with ⟨%σ, %bb, HΦσ, HFR, %Hreach⟩
  -- The ordinary snapshot keeps the second observation until thaw.
  icases snapFrozen_share s s' ((γ : StoreNames).withPhys p) d hk hcm σ bb $$ HFR with
    ⟨%P, %T, %hobsP, -, HFR, Htimer, Hthaw⟩
  iapply wp_fupd
  icases Hbk with ⟨%PrB, #Hbk⟩
  iapply (hSnap d.γB d.P (lateW d.gx) Pk PrB d.be qo
    iprop(R ∗ P)
    (fun vd dd r v => Q dd r ∧ bb = true ∧ snapObsOk σ.log σ.crev vd v)) $$ [Ho Hwb Htok Hrd HR HFR]
  · iframe Hpkg Hbk Ho Hwb Htok Hrd HR HFR
    iintro !> %vd %dd %r %v %X ⟨HR', HFR'⟩ HW HPk Hva Hdl Hhk Hrb Hfk
    ihave %H1 := HQ $$ %dd %r HR' HPk Hhk Hrb
    ihave %H2 := hobsP vd X v $$
      [HFR' HW Hva Hdl Hfk]
    · iframe
    ipureintro; exact ⟨H1, H2.1, H2.2⟩
  iintro !> %sp %D ⟨Hsn, Ho, Hrd, ⟨HR, HFR⟩, -, %HQD⟩
  ihave HFR := Hthaw $$ HFR Htimer
  obtain ⟨hQ, hbb, hobs⟩ := HQD
  subst hbb
  iunfold snapFrozen at HFR
  simp only [↓reduceIte]
  icases HFR with ⟨Hwv, Hac, Hpw, Hrc, Hwc, #Hcert, HLR, HwR, Hfz, HRg⟩
  -- the registration given back
  ihave Hfz2 : iprop(|={⊤}=> ghostVar ((γ : StoreNames).withPhys p).api.frz (1 : Qp).half.half true)
    $$ [HRg]
  · icases HRg with (⟨-, Hfz2⟩ | ⟨Ht, HWr⟩)
    · imodintro; iexact Hfz2
    · iapply reg_unlend s' ((γ : StoreNames).withPhys p) d hk ⊤ (by solve_ndisj) $$ Hrg
      iframe Ht HWr
  imod Hfz2 with Hfz2
  ihave Hfz := (ghostVar_split_half (GF := GF) ((γ : StoreNames).withPhys p).api.frz
    (1 : Qp).half true).2 $$ [Hfz Hfz2]
  · iframe Hfz Hfz2
  -- thaw
  ihave HT : iprop(▷ writerTaken s ((γ : StoreNames).withPhys p)) $$ [Hwv Hac Hpw Hrc Hwc HLR HwR]
  · inext
    iunfold writerTaken
    ileft
    isplitl [Hwv Hac Hpw Hrc Hwc HLR]
    · iapply (writerL_split s ((γ : StoreNames).withPhys p)).2
      iexists σ.log
      iframe Hwv HLR Hcert
      iapply (slotY_some (γ := (γ : StoreNames).withPhys p) rfl σ.log).2
      iexists σ.crev
      iframe Hac Hpw Hrc Hwc
    · iexact HwR
  simp only [StoreNames.withPhys_api]
  imod writerInv_thawNL s ((γ : StoreNames).withPhys p) (γ : StoreNames).api rfl _ o $$
    [Hwi] HT Hfz Hcur with ⟨HF, Hcur⟩
  · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
    iexact Hwi
  imodintro
  iapply HΨ
  iframe Hsn Ho Hrd HR
  isplitl [HF Hcur]
  · iunfold mvccBackend
    iframe HF
    iexists p, o, d
    iframe Hcur Hbk
    isplitr
    · ipureintro; exact ⟨hpk, hcm, rfl⟩
    iframe Hhp Hwt
    iexists s'; iexact Hrg
  isplitr
  · ipureintro; exact hQ
  iunfold idxCert at Hcert
  icases Hcert with ⟨-, %Hlwf, -, #Hrc⟩
  obtain ⟨u, hu⟩ := imageOk_of_snapObsOk σ Hreach ⟨Hlwf.2.1, Hlwf.2.2⟩ d.P
    (by simp [KBReal.P]) D hobs
  iexists σ, u
  iframe HΦσ
  iunfold mvccImage
  iframe Hrc
  ipureintro; exact hu

end snapshot

section stop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- A pure consequence, the resources kept. -/
private theorem keep_pure {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ P ∗ ⌜φ⌝ :=
  (and_intro .rfl h).trans persistent_and_sep_mp

/-- **`mvccImage_stop.law`** (2026-11-07; see its statement): as `mvccImage_snapshot.law_holds`,
with the stopped lock's resources in place of the snapshot's observation. The writer frozen with
the whole share, the registration lent if pending (`writerInv_freezeR`); the client's update
committed at once, the frozen writer's slot agreeing with `mvccState`; the stopped lock's resource
(the writer's, `lateW`), its view quarter with the deleted entries (`viewAtD`, `dlsOwn`) and its
half of the compaction keys' values observed with the frozen writer's state (`snapObs`, kept); the
registration given back (`reg_unlend`), the writer thawed (`writerInv_thawNL`); the image from the
observation (`imageOk_of_snapObsOk`) and the frozen writer's certificate (the receipt). -/
theorem mvccImage_stop.law_holds : mvccImage_stop.law (GF := GF) := by
  intro kv
  intro (γ : StoreNames)
  intro bk Pk D Φ
  iintro ⟨Hmv, HB, Hsv, HAU⟩
  ihave ⟨%s, #Hs⟩ := isMvcc_store kv γ $$ Hmv
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p, %o, %d, Hcur, %Hd, #Hbk, #⟨%s', #Hrg⟩, #Hhp, #Hwt⟩
  obtain ⟨hpk, hcm, hd⟩ := Hd
  have hd' : d = bk := hd
  subst hd'
  simp only []
  have hk : ((γ : StoreNames).withPhys p).kb = some d := hpk
  ihave #Hs0 := Hs
  iunfold isStore at Hs0
  iNamed Hs0
  -- freeze the writer with the whole share, the registration lent if pending (no later credit)
  imod writerInv_freezeR s s' ((γ : StoreNames).withPhys p) (γ : StoreNames).api rfl d hk _ o $$
    [Hwi] Hrg HF Hcur with ⟨Hcur, HT⟩
  · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
    iexact Hwi
  -- the client's update at the frozen writer's state: committed now, the state unchanged
  ihave Hst : iprop(|={⊤}=> ∃ (σ : MvccState) (bb : Bool), Φ σ ∗
      snapFrozen s s' ((γ : StoreNames).withPhys p) σ bb ∗ ⌜MvccReachable σ⌝) $$ [HT HAU]
  · ihave HAU := atomic_update_mask_weaken (Eo2 := ⊤) CoPset.subseteq_top $$ HAU
    ihave Hacc := aupd_aacc $$ HAU
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, ⟨Hσ, %Hpn⟩, Hucl⟩
    icases Hucl with ⟨-, Hcommit⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    iunfold mvccState at Hσ
    iunfold mvccStateI at Hσ
    icases Hσ with ⟨Ha, Hp, Hcr, Hnl, %Hreach, #Hrcm⟩
    icases HT with (⟨⟨HwL, HwR⟩, Hfz, HRg⟩ | ⟨Hfz, HK⟩)
    rotate_left 1
    · icases HK with ⟨>HK, >Hd, >Hreg⟩
      imod Hcommit $$ [Ha Hp Hcr Hnl] with HΦσ
      · iunfold mvccState
        iunfold mvccStateI
        iframe
        iframe Hrcm; ipureintro; exact Hreach
      imodintro
      iexists σ, false
      iframe HΦσ
      isplitl
      · iunfold snapFrozen
        simp only [StoreNames.withPhys_api, Bool.false_eq_true, ↓reduceIte]
        iframe Hfz HK Hd Hreg
      · ipureintro; exact Hreach
    · ihave HwL := later_mono (writerL_split s ((γ : StoreNames).withPhys p)).1 $$ HwL
      icases HwL with ⟨%L, >Hwv, >HY, >Hcert, HLR⟩
      icases (slotY_some (γ := (γ : StoreNames).withPhys p) rfl L).1 $$ HY with ⟨%c, Hac, Hpw, Hrc, Hwc⟩
      iunfold absPart at Ha Hac
      simp only [StoreNames.withPhys_api]
      icombine Ha Hac gives %Hag
      obtain ⟨-, Hag⟩ := Hag
      have hL : L = σ.log := (Prod.mk.inj Hag).1.symm
      have hc : c = σ.crev := (Prod.mk.inj Hag).2.symm
      subst hL hc
      imod Hcommit $$ [Ha Hp Hcr Hnl] with HΦσ
      · iunfold mvccState
        iunfold mvccStateI
        iunfold absPart
        iframe
        iframe Hrcm; ipureintro; exact Hreach
      imodintro
      iexists σ, true
      iframe HΦσ
      isplitl
      · iunfold snapFrozen
        simp only [StoreNames.withPhys_api, ↓reduceIte]
        iframe Hwv Hcert HLR HwR Hpw Hrc Hwc Hfz HRg
        iunfold absPart; iexact Hac
      · ipureintro; exact Hreach
  imod Hst with ⟨%σ, %bb, HΦσ, HFR, %Hreach⟩
  -- the stopped lock's resources observed with the frozen writer's state, kept
  iunfold backend.bStopView at Hsv
  icases Hsv with ⟨HW, HPk, ⟨%X, Hva, Hdl⟩, Hhk, Hrb, Hfkd, HfR⟩
  unfold mvccW
  icases keep_pure (snapObs s s' ((γ : StoreNames).withPhys p) d hk hcm σ bb
    (backend.sData d.P D) X (backend.fkVals D)) $$ [HFR HW Hva Hdl Hfkd]
    with ⟨⟨HFR, HW, Hva, Hdl, Hfkd⟩, %Hobs⟩
  · iframe HFR HW Hva Hdl Hfkd
  obtain ⟨hbb, hobs⟩ := Hobs
  subst hbb
  iunfold snapFrozen at HFR
  simp only [↓reduceIte]
  icases HFR with ⟨Hwv, Hac, Hpw, Hrc, Hwc, #Hcert, HLR, HwR, Hfz, HRg⟩
  -- the registration given back
  ihave Hfz2 : iprop(|={⊤}=> ghostVar ((γ : StoreNames).withPhys p).api.frz (1 : Qp).half.half true)
    $$ [HRg]
  · icases HRg with (⟨-, Hfz2⟩ | ⟨Ht, HWr⟩)
    · imodintro; iexact Hfz2
    · iapply reg_unlend s' ((γ : StoreNames).withPhys p) d hk ⊤ (by solve_ndisj) $$ Hrg
      iframe Ht HWr
  imod Hfz2 with Hfz2
  ihave Hfz := (ghostVar_split_half (GF := GF) ((γ : StoreNames).withPhys p).api.frz
    (1 : Qp).half true).2 $$ [Hfz Hfz2]
  · iframe Hfz Hfz2
  -- thaw
  ihave HT : iprop(▷ writerTaken s ((γ : StoreNames).withPhys p)) $$ [Hwv Hac Hpw Hrc Hwc HLR HwR]
  · inext
    iunfold writerTaken
    ileft
    isplitl [Hwv Hac Hpw Hrc Hwc HLR]
    · iapply (writerL_split s ((γ : StoreNames).withPhys p)).2
      iexists σ.log
      iframe Hwv HLR Hcert
      iapply (slotY_some (γ := (γ : StoreNames).withPhys p) rfl σ.log).2
      iexists σ.crev
      iframe Hac Hpw Hrc Hwc
    · iexact HwR
  simp only [StoreNames.withPhys_api]
  imod writerInv_thawNL s ((γ : StoreNames).withPhys p) (γ : StoreNames).api rfl _ o $$
    [Hwi] HT Hfz Hcur with ⟨HF, Hcur⟩
  · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
    iexact Hwi
  imodintro
  isplitl [HF Hcur]
  · iunfold mvccBackend
    iframe HF
    iexists p, o, d
    iframe Hcur Hbk
    isplitr
    · ipureintro; exact ⟨hpk, hcm, rfl⟩
    iframe Hhp Hwt
    iexists s'; iexact Hrg
  isplitl [HW HPk Hva Hdl Hhk Hrb Hfkd HfR]
  · iunfold backend.bStopView
    iframe HW HPk Hhk Hrb Hfkd HfR
    iexists X
    iframe Hva Hdl
  iunfold idxCert at Hcert
  icases Hcert with ⟨-, %Hlwf, -, #Hrc⟩
  obtain ⟨u, hu⟩ := imageOk_of_snapObsOk σ Hreach ⟨Hlwf.2.1, Hlwf.2.2⟩ d.P
    (by simp [KBReal.P]) D hobs
  iexists σ, u
  iframe HΦσ
  iunfold mvccImage
  iframe Hrc
  ipureintro; exact hu

end stop

section commit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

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
      lateW d.gx ={E}=∗ shareTok a q ∗ curAt γ dq o ∗ storeRegd s' γ ∗ writerRes s' γ := by
  have : Inhabited PhysNames := ⟨γ.phys⟩
  have : Inhabited StoreObjs := ⟨o⟩
  iintro #Hi #Hrg HF Hpin HW
  iunfold writerInv at Hi
  imod inv_acc (E := E) (N := writerN) (P := writerInvBody (GF := GF) s γ)
    (mvccN_writer_reg hE).1 $$ Hi with ⟨HP, Hclose⟩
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
  imod storeW_open s' γ (E \ ↑writerN) (mvccN_writer_reg hE).2 (slotFl γ 1 false) (slotFl_regLentC γ)
    $$ Hrg Hfz HW with ⟨HWr, #Hreg, Hfz⟩
  imod Hclose $$ [Hc Hfz HT] with -
  · inext; iunfold writerInvBody; ileft; iexists γ.phys, o'; rw [StoreNames.withPhys_self]
    iframe Hc; ileft; iframe Hfz HT
  imodintro; iframe HF Hpin Hreg HWr

/-- **`mvccRegd_open.law`** (2026-12-05; see its statement): `lateW_regd` at the store's writer's
invariant (`isMvcc`) and the backend's registration invariant and share (`mvccBackend`). -/
theorem mvccRegd_open.law_holds : mvccRegd_open.law (GF := GF) := by
  intro kv
  intro (γ : StoreNames)
  intro q bk Pk
  iintro ⟨Hmv, HB, HW⟩
  ihave ⟨%s, #Hs⟩ := isMvcc_store kv γ $$ Hmv
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p, %o, %d, Hcur, %Hd, #Hbk, #⟨%s', #Hrg⟩, #Hhp, #Hwt⟩
  obtain ⟨hpk, hcm, hd⟩ := Hd
  have hd' : d = bk := hd
  subst hd'
  have hk : ((γ : StoreNames).withPhys p).kb = some d := hpk
  ihave #Hs0 := Hs
  iunfold isStore at Hs0
  iNamed Hs0
  ihave #Hwp : writerInv (GF := GF) s ((γ : StoreNames).withPhys p) $$ []
  · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
    iexact Hwi
  unfold mvccW
  imod lateW_regd ⊤ (by exact CoPset.subseteq_top) s s' ((γ : StoreNames).withPhys p)
    (γ : StoreNames).api rfl d hk q _ o $$
    Hwp Hrg HF Hcur HW with ⟨HF, Hcur, #Hreg, HWr⟩
  ihave #Hr := (storeRegd_some ((γ : StoreNames).withPhys p) d hk s').1 $$ Hreg
  imodintro
  isplitl [HF Hcur]
  · iunfold mvccBackend
    iframe HF
    iexists p, o, d
    iframe Hcur Hbk
    isplitr
    · ipureintro; exact ⟨hpk, hcm, rfl⟩
    iframe Hhp Hwt
    iexists s'; iexact Hrg
  isplitl [HWr]
  · unfold lateW
    iright
    iexists s', ((γ : StoreNames).withPhys p)
    iframe Hr HWr
  imodintro
  iunfold mvccRegd
  iexists s', ((γ : StoreNames).withPhys p)
  iframe Hr
  ipureintro; exact ⟨hk, hcm⟩

/-- **`mvccImage_commit.law`** (2026-12-05; see its statement): the lock's resource is the
registered store's writer's resource (the registration agrees), whose observation at its own history
(`snapObs_writerResC`) and certificate give the image (`imageOk_of_snapObsOkS`) with the receipt,
and the lower bound. -/
theorem mvccImage_commit.law_holds : mvccImage_commit.law (GF := GF) := by
  intro bk S X
  iintro ⟨#Hreg, HW, Hva, Hdl, Hfk⟩
  iunfold mvccRegd at Hreg
  icases Hreg with ⟨%s, %γ, #Hr, %Hk⟩
  obtain ⟨hk, hc⟩ := Hk
  unfold mvccW lateW
  icases HW with (Hu | ⟨%s', %γ', #Hr', HWr⟩)
  · ihave %Hc := dghostVar_agree bk.gx _ _ _ _ $$ Hr Hu
    cases Hc
  ihave %Hc := dghostVar_agree bk.gx _ _ _ _ $$ Hr Hr'
  cases Hc
  icases snapObs_writerResC s γ bk hk hc (backend.sData bk.P S) X (backend.fkVals S) $$
    [HWr Hva Hdl Hfk] with ⟨%L, %c, %Hobs, #Hcert, #Hlb⟩
  · iframe HWr Hva Hdl Hfk
  obtain ⟨hobs, hsh⟩ := Hobs
  ihave #Hc2 := Hcert
  iunfold idxCert at Hc2
  icases Hc2 with ⟨-, %Hlwf, -, #Hrc⟩
  obtain ⟨u, hu⟩ := imageOk_of_snapObsOkS L c hsh Hlwf.1
    ⟨Hlwf.2.1, Hlwf.2.2⟩ bk.P (by simp [KBReal.P]) S hobs
  iexists L, c, u
  isplitr
  · imodintro
    iunfold mvccImage
    iframe Hrc
    ipureintro; exact hu
  iunfold mvccStLb
  iexists s, γ
  iframe Hr Hcert Hlb

/-- **`mvccStLb_prefix.law`** (2026-12-05): one registered store's certificates (`idxCert_prefix`). -/
theorem mvccStLb_prefix.law_holds : mvccStLb_prefix.law (GF := GF) := by
  intro bk L c L' c'
  iintro ⟨H1, H2⟩
  iunfold mvccStLb at H1 H2
  icases H1 with ⟨%s, %γ, #Hr, #Hc, -⟩
  icases H2 with ⟨%s', %γ', #Hr', #Hc', -⟩
  ihave %He := dghostVar_agree bk.gx _ _ _ _ $$ Hr Hr'
  cases He
  iapply idxCert_prefix γ.idx L L'
  iframe Hc Hc'

/-- **`mvccImage_commitE.law`** (2026-12-05; see its statement): the store registered
(`lateW_regd`, at `E`); the writer's invariant opened again at `E`, checked in (the frozen and
restoring writer excluded by the share, the open one by the writer's key, the lock's resource's),
its slot agreeing with the client's state (its pending part at `none`: nothing pending); the lock's writer's resource observed at the state's history and
compaction (`snapObs_writerRes`, kept), the image from the reachable state (`imageOk_of_snapObsOk`)
with the certificate's receipt. -/
theorem mvccImage_commitE.law_holds : mvccImage_commitE.law (GF := GF) := by
  intro E kv
  intro (γ : StoreNames)
  intro σ q bk Pk S X hE
  iintro ⟨Hmv, Hσ, HB, HW, Hva, Hdl, Hfk⟩
  ihave ⟨%s, #Hs⟩ := isMvcc_store kv γ $$ Hmv
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p, %o, %d, Hcur, %Hd, #Hbk, #⟨%s', #Hrg⟩, #Hhp, #Hwt⟩
  obtain ⟨hpk, hcm, hd⟩ := Hd
  have hd' : d = bk := hd
  subst hd'
  have hk : ((γ : StoreNames).withPhys p).kb = some d := hpk
  ihave #Hs0 := Hs
  iunfold isStore at Hs0
  iNamed Hs0
  ihave #Hwp : writerInv (GF := GF) s ((γ : StoreNames).withPhys p) $$ []
  · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
    iexact Hwi
  unfold mvccW
  imod lateW_regd E hE s s' ((γ : StoreNames).withPhys p) (γ : StoreNames).api rfl d hk q _ o $$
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
    (mvccN_writer_reg hE).1 $$ Hwp' with ⟨HP, Hclose⟩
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
  iunfold mvccState at Hσ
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
  isplitl [Ha Hp Hcr Hnl]
  · iunfold mvccState
    iunfold mvccStateI
    iunfold absPart
    iunfold pndPart
    iframe
    iframe Hrcm; ipureintro; exact Hreach
  isplitl [HF Hcur]
  · iunfold mvccBackend
    iframe HF
    iexists p, o', d
    iframe Hcur Hbk
    isplitr
    · ipureintro; exact ⟨hpk, hcm, rfl⟩
    iframe Hhp Hwt
    iexists s'; iexact Hrg
  isplitl [HWr]
  · unfold lateW
    iright
    iexists s', ((γ : StoreNames).withPhys p)
    iframe Hr HWr
  iframe Hva Hdl Hfk
  isplitr
  · ipureintro; exact Hpe
  iframe Hrd
  iexists u
  imodintro
  iunfold mvccImage
  iframe Hrcp
  ipureintro; exact hu

end commit

#print axioms mvccImage_fresh.law_holds
#print axioms mvccImage_snapshot.law_holds
#print axioms mvccImage_stop.law_holds
#print axioms mvccRegd_open.law_holds
#print axioms mvccImage_commit.law_holds
#print axioms mvccStLb_prefix.law_holds
#print axioms mvccImage_commitE.law_holds
#print axioms mvccBackend_agree.law_holds
#print axioms mvccBackend_join.law_holds
#print axioms mvccBackend_excl.law_holds
#print axioms mvccBackend_fractional
#print axioms mvccBackend_isBackend.law_holds

end api
end mvcc
end EtcdGrove
end Perennial
