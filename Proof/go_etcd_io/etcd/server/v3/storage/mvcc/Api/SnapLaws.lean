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
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapTimer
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
  imod saved_pred_alloc (GF := GF) (fun _ : backend.Data => iprop(True)) (DFrac.own 1)
    DFrac.valid_own_one with ⟨%g, Hslot⟩
  imod dghostVar_alloc_strong (GF := GF) (none : Option (Loc × StoreNames)) _
    (prSlot_infinite g) with ⟨%gx, %Hg, H⟩
  rw [dfrac_own_half_half 1]
  icases (dghostVar_split (GF := GF) gx (none : Option (Loc × StoreNames)) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half)) $$ H with ⟨H1, H2⟩
  imodintro
  iexists gx
  unfold mvccWReg mvccW lateReg lateW
  rw [Hg, ← dfrac_own_half_half 1]
  iframe H1 Hslot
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
      ⌜(∃ i, T = frozenRead s s' γ d i) ∧ Timeless T ∧
      ∀ (τ : MvccState) (Pk : IProp GF) (S : backend.Data) (X : backend.VData),
        let O := backend.obsInX d.γB d.P (mvccW d.gx) Pk S X
        T ∗ mvccStateI γ.api τ ∗ O ⊢
          (∃ u : Bool, □ mvccImage S τ.log τ.crev u) ∗ T ∗ mvccStateI γ.api τ ∗ O⌝ ∗
      P ∗ T ∗ (P -∗ T -∗ snapFrozen s s' γ σ b) := by
  let A := if b then iprop(absPart (GF := GF) γ.api (1 : Qp).half.half σ.log σ.crev ∗
    idxCert γ.idx σ.log) else iprop(emp)
  iintro H
  icases snapFrozen_split s s' γ d hk hc σ b $$ H with ⟨%P, %hP, Hp, Ht, Ha, Hback⟩
  iexists P, iprop(P ∗ A)
  isplitr; · ipureintro; exact hP.2.2
  isplitr
  · ipureintro
    obtain ⟨hi,ht,hP⟩ := hP
    haveI := ht
    refine ⟨hi, by unfold A; split <;> infer_instance, ?_⟩
    intro τ Pk S X O
    apply persistent_entails_right
    iintro ⟨⟨Ht, Ha⟩, Hσ, Ho⟩
    dsimp only [O]
    iunfold backend.obsInX at Ho
    icases Ho with ⟨HW, -, Hva, Hdl, -, -, Hfk, -⟩
    iunfold mvccW at HW
    ihave %he := hP (backend.sData d.P S) X (backend.fkVals S) $$ [$Ht $HW $Hva $Hdl $Hfk]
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


namespace TimerSlot

variable (H : IProp GF)

/-- Freeze and publish the timer observation before returning to the
caller. The client update has already committed when the snapshot starts.
Its observation of the backend permits thaw and supplies the image.
The same continuation works for a stopped backend. -/
private theorem freezeForRead (p₀ : PhysNames) (o₀ : StoreObjs) (r g : GName)
    (kv : GoInterface) (γ : StoreNames) (bk : KBReal) (Pk : IProp GF)
    (Φ : MvccState → IProp GF) (ha : usable H γ.api bk (active γ p₀ o₀)) :
    isMvcc kv γ ∗ slot H (resources γ p₀ o₀ bk) γ.api bk r g ∗ key g (none : Tag) ∗
    mvccBackend γ callerShare (etcdStorage bk) Pk ∗
    AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.pending = none⌝ }>
      @ ⊤ ∖ ↑mvccN, ∅ <{ mvccState γ σ, COMM Φ σ }> ={⊤}=∗
    (□ ∃ Pr : GMap GoString backend.BktData → IProp GF,
      backend.isBackend bk.γB bk.P (lateW bk.gx) Pk bk.be Pr) ∗
    ∃ (σ : MvccState) (bb : Bool) (P : IProp GF),
      ⌜∀ (vd X : backend.VData) (v : backend.FkVals),
        P ∗ lateW bk.gx ∗ backend.viewAtD bk.γB bk.P vd X ∗ backend.dlsOwn bk.γB X ∗
          backend.fkdOwn bk.γB v ⊢ ⌜bb = true ∧ snapObsOk σ.log σ.crev vd v⌝⌝ ∗
      Φ σ ∗ P ∗ (∀ D : backend.Data,
        ⌜bb = true ∧ snapObsOk σ.log σ.crev (backend.sData bk.P D) (backend.fkVals D)⌝ -∗
        P ={⊤}=∗ key g (none : Tag) ∗ mvccBackend γ callerShare (etcdStorage bk) Pk ∗
          ∃ u : Bool, mvccImage D σ.log σ.crev u) := by
  iintro ⟨Hmv, #Hi, Hg, HB, HAU⟩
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
  imod openSlot H (resources γ p₀ o₀ d) γ.api d r g none ⊤ CoPset.subseteq_top $$ [$Hi $Hg] with
    ⟨Hact, ⟨Hswap, -⟩⟩
  isimp only [resources, active] at Hact
  icases Hact with ⟨Hqt, Hpin⟩
  have hsum := shares_add
  have ht := (dghostVar_fractional (GF := GF) γ.api.tok ()).fractional callerShare quarter
  iunfold shareTok at HF Hqt
  ihave HF := ht.2 $$ [$HF $Hqt]
  isimp only [hsum] at HF
  ihave HF : shareTok (GF := GF) γ.api 1 $$ [HF]
  · iunfold shareTok; iexact HF
  -- freeze the writer with the whole share, the registration lent if pending (no later credit)
  imod writerInv_freezeRAt exchangeMask writerMask regMaskWithinWriter s s' ((γ : StoreNames).withPhys p) (γ : StoreNames).api rfl d hk _ o $$
    [Hwi] Hrg HF Hcur with ⟨Hcur, HT⟩
  · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
    iexact Hwi
  -- the client's update at the frozen writer's state: committed now, the state unchanged
  ihave Hst : iprop(|={exchangeMask}=> ∃ (σ : MvccState) (bb : Bool), Φ σ ∗
      snapFrozen s s' ((γ : StoreNames).withPhys p) σ bb ∗ ⌜MvccReachable σ⌝) $$ [HT HAU]
  · ihave HAU := atomic_update_mask_weaken (Eo2 := exchangeMask) clientMask $$ HAU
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

  icases snapFrozen_share s s' ((γ : StoreNames).withPhys p) d hk hcm σ bb $$ HFR with
    ⟨%P, %T, %hobsP, %hobsT, HFR, Htimer, Hthaw⟩
  obtain ⟨⟨i, rfl⟩, hti, hrd⟩ := hobsT
  let j : Tag := some (s, s', p, i)
  have hj : usable H γ.api d (resources γ p₀ o₀ d j) := by
    simp only [j, resources, StoreNames.withPhys_api] at hrd ⊢
    refine ⟨hti, ?_⟩
    intro τ Pk S X E _ _ O
    iintro ⟨-, HT, Hσ, Ho⟩
    imodintro
    iapply hrd τ Pk S X $$ [$HT $Hσ $Ho]
  imod Hswap $$ %j %hj [Htimer] with Hg
  · simp only [resources, j]; iexact Htimer
  imodintro
  isplitr; · iexact Hbk
  iexists σ, bb, P
  isplitr; · ipureintro; exact hobsP
  iframe HΦσ HFR
  iintro %D %hD HFR
  imod openSlot H (resources γ p₀ o₀ d) γ.api d r g j ⊤ CoPset.subseteq_top $$ [$Hi $Hg] with
    ⟨Htimer, ⟨Hswap, -⟩⟩
  isimp only [j, resources] at Htimer
  ihave HFR := Hthaw $$ HFR Htimer
  obtain ⟨hbb, hobs⟩ := hD
  subst hbb
  iunfold snapFrozen at HFR
  simp only [↓reduceIte]
  icases HFR with ⟨Hwv, Hac, Hpw, Hrc, Hwc, #Hcert, HLR, HwR, Hfz, HRg⟩
  -- the registration given back
  ihave Hfz2 : iprop(|={exchangeMask}=> ghostVar ((γ : StoreNames).withPhys p).api.frz (1 : Qp).half.half true)
    $$ [HRg]
  · icases HRg with (⟨-, Hfz2⟩ | ⟨Ht, HWr⟩)
    · imodintro; iexact Hfz2
    · iapply reg_unlend s' ((γ : StoreNames).withPhys p) d hk exchangeMask regMask $$ Hrg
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
  imod writerInv_thawNLAt exchangeMask writerMask s ((γ : StoreNames).withPhys p) (γ : StoreNames).api rfl _ o $$
    [Hwi] HT Hfz Hcur with ⟨HF, Hcur⟩
  · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
    iexact Hwi
  icases shareTok_split γ.api callerShare quarter $$ [HF] with ⟨HF, Hqt⟩
  · rw [hsum]; iexact HF
  imod Hswap $$ %(none : Tag) %ha [Hqt Hpin] with Hg
  · isimp only [resources, active]; iframe Hqt Hpin
  imodintro
  iframe Hg
  isplitl [HF Hcur]
  · iunfold mvccBackend
    iframe HF
    iexists p, o, d
    iframe Hcur Hbk
    isplitr
    · ipureintro; exact ⟨hpk, hcm, rfl⟩
    iframe Hhp Hwt
    iexists s'; iexact Hrg
  iunfold idxCert at Hcert
  icases Hcert with ⟨-, %Hlwf, -, #Hrc⟩
  obtain ⟨u, hu⟩ := imageOk_of_snapObsOk σ Hreach ⟨Hlwf.2.1, Hlwf.2.2⟩ d.P
    (by simp [KBReal.P]) D hobs
  iexists u
  iunfold mvccImage
  iframe Hrc
  ipureintro; exact hu

/-- The caller holds the phase key. The timer's live permission is
separate, so a commit needs no resources from the snapshot thread. -/
@[no_expose] def observing (γ : MvccName) (d : KBReal) (g : GName) : IProp GF :=
  iprop(∃ (p : PhysNames) (o : StoreObjs) (r : GName) (C : IProp GF),
    ⌜usable C (γ : StoreNames).api d (active γ p o)⌝ ∗
    slot C (resources γ p o d) (γ : StoreNames).api d r g ∗ key g (none : Tag))

/-- A live observer accounts for a quarter even while the server is
returning its loan. The server cannot simultaneously hold a full share. -/
theorem observing_excl (γ : MvccName) (d : KBReal) (g : GName) (P : IProp GF)
    (E : CoPset) (he : ↑mvccN ⊆ E) :
    observing γ d g ∗ mvccBackend γ 1 (etcdStorage d) P ={E}=∗ False := by
  iintro ⟨Hobs, HB⟩
  iunfold observing at Hobs
  icases Hobs with ⟨%p, %o, %r, %C, -, #Hi, Hkey⟩
  iunfold mvccBackend at HB
  icases HB with ⟨HF, -⟩
  imod openSlot C (resources γ p o d) (γ : StoreNames).api d r g none E
    (nclose_subseteq' "timer" he) $$ [$Hi $Hkey] with ⟨Ha, -⟩
  isimp only [resources, active] at Ha
  icases Ha with ⟨Ht, -⟩
  iexfalso; iapply shareTok_excl (γ : StoreNames).api quarter $$ [$HF $Ht]

/-- The snapshot borrows the last quarter only while the timer invariant
is open. During the backend call the timer owns the frozen observation. -/
theorem snapshotLive (g : GName) :
  backend.backend.Snapshot.spec (GF := GF) (hG := hG) →
  ∀ [ThreadBoundLe GF (2 ^ 29)] (kv : GoInterface) (γ : MvccName) (bk : KBReal) (Pk : IProp GF)
    (qo : Qp) (R : IProp GF)
    (Q : GMap (GoString × GoString) GoString → GMap GoString backend.BktData → Prop)
    (Φ : MvccState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isMvcc kv γ ∗ (observing γ bk g ∗ mvccBackend γ callerShare (etcdStorage bk) Pk) ∗
      backend.bOpen bk.γB qo ∗ backend.wbTok bk.γB ∗
      threadTok ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      □ (∀ (d : GMap (GoString × GoString) GoString) (r : GMap GoString backend.BktData),
        R -∗ Pk -∗ backend.hkOwn bk.γB d -∗ backend.rbOwn bk.γB r -∗ ⌜Q d r⌝) ∗
      AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.pending = none⌝ }>
        @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ, COMM Φ σ }> }}
    (App (Val (bk.be @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty
      @!! go!"Snapshot")) (Val #()))
  {{ (sp : Loc) (D : backend.Data),
      RET #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.snapshot.ty) #sp);
      backend.snapOpen sp D ∗ backend.bOpen bk.γB qo ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      (observing γ bk g ∗ mvccBackend γ callerShare (etcdStorage bk) Pk) ∗
      ⌜Q (backend.hkData bk.P D) (backend.rbData bk.P D)⌝ ∗
      (backend.hvV bk.γB true -∗ ⌜backend.hvWfD bk.P D⌝) ∗
      ∃ (σ : MvccState) (u : Bool), Φ σ ∗ mvccImage D σ.log σ.crev u }} := by
  intro hSnap _ kv
  intro (γ : StoreNames)
  intro d Pk qo R Q Φ
  iintro %Ψ ⟨#Hpkg, Hmv, ⟨Hobs, HB⟩, Ho, Hwb, Htok, Hrd, HR, #HQ, HAU⟩ HΨ
  iunfold observing at Hobs
  icases Hobs with ⟨%p₀, %o₀, %r, %C, %ha, #Hi, Hg⟩
  imod freezeForRead C p₀ o₀ r g kv γ d Pk Φ ha $$ [$Hmv $Hi $Hg $HB $HAU]
    with ⟨#Hbk, %σ, %bb, %P, %hobsP, HΦσ, HFR, Hthaw⟩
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
  iintro !> %sp %D ⟨Hsn, Ho, Hrd, ⟨HR, HFR⟩, HfkD, %HQD⟩
  obtain ⟨hQ, hobs⟩ := HQD
  imod Hthaw $$ %D %hobs HFR with ⟨Hg, HB, %u, Himg⟩
  imodintro; iapply HΨ
  iframe Hsn Ho Hrd HR HB
  isplitl [Hg]
  · iunfold observing; iexists p₀, o₀, r, C; iframe Hi Hg; ipureintro; exact ha
  isplitr; · ipureintro; exact hQ
  isplitl [HfkD]
  · iintro Hbit
    ihave %Hwf := backend.hvRd_wf d.γB d.P (D, ⟨∅, W64 0⟩) $$ [$Hbit $HfkD]
    ipureintro; exact backend.hvWfRv_data Hwf
  iexists σ, u; iframe HΦσ Himg

/-- A pure consequence, the resources kept. -/
private theorem keepStop {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ P ∗ ⌜φ⌝ :=
  (and_intro .rfl h).trans persistent_and_sep_mp

/-- Shutdown has the stopped batch lock's observation immediately. -/
theorem stopLive (g : GName) :
  ∀ (kv : GoInterface) (γ : MvccName) (bk : KBReal) (Pk : IProp GF) (D : backend.Data)
    (Φ : MvccState → IProp GF),
  isMvcc kv γ ∗ (observing γ bk g ∗ mvccBackend γ callerShare (etcdStorage bk) Pk) ∗
    backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ∗
    AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.pending = none⌝ }>
      @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ, COMM Φ σ }> ={⊤}=∗
  (observing γ bk g ∗ mvccBackend γ callerShare (etcdStorage bk) Pk) ∗
    backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ∗
    ∃ (σ : MvccState) (u : Bool), Φ σ ∗ mvccImage D σ.log σ.crev u := by
  intro kv (γ : StoreNames) d Pk D Φ
  iintro ⟨Hmv, ⟨Hobs, HB⟩, Hsv, HAU⟩
  iunfold observing at Hobs
  icases Hobs with ⟨%p₀, %o₀, %r, %C, %ha, #Hi, Hg⟩
  imod freezeForRead C p₀ o₀ r g kv γ d Pk Φ ha $$ [$Hmv $Hi $Hg $HB $HAU]
    with ⟨-, %σ, %bb, %P, %hobsP, HΦσ, HFR, Hthaw⟩
  iunfold backend.bStopView at Hsv
  icases Hsv with ⟨HW, HPk, ⟨%X, Hva, Hdl⟩, Hhk, Hrb, Hfk, HfR⟩
  iunfold mvccW at HW
  icases keepStop (hobsP (backend.sData d.P D) X (backend.fkVals D)) $$
    [$HFR $HW $Hva $Hdl $Hfk] with ⟨⟨HFR, HW, Hva, Hdl, Hfk⟩, %hobs⟩
  imod Hthaw $$ %D %hobs HFR with ⟨Hg, HB, %u, Himg⟩
  imodintro; iframe HB
  isplitl [Hg]
  · iunfold observing; iexists p₀, o₀, r, C; iframe Hi Hg; ipureintro; exact ha
  isplitr [HΦσ Himg]
  · iunfold backend.bStopView; iunfold mvccW
    iframe HW HPk Hhk Hrb Hfk HfR
    iexists X; iframe Hva Hdl
  iexists σ, u; iframe HΦσ Himg

/-- The timer can use the current batch observation, even if its lock
predicate differs from the one used to register the quarter. Reading
returns the permission, the MVCC state and every part of the observation. -/
def readRule (γ : MvccName) (d : KBReal) (r : GName) : IProp GF :=
  iprop(∀ (σ : MvccState) (P : IProp GF) (S : backend.Data) (X : backend.VData)
    (E : CoPset), ⌜↑mvccN ⊆ E⌝ -∗
    live r ∗ mvccState γ σ ∗ backend.obsInX d.γB d.P (mvccW d.gx) P S X ={E}=∗
      (∃ u : Bool, □ mvccImage S σ.log σ.crev u) ∗ live r ∗ mvccState γ σ ∗
        backend.obsInX d.γB d.P (mvccW d.gx) P S X)

/-- The server gives the timer one quarter. It keeps the observation
key across snapshots. Reclaiming the quarter needs both that key and
the live permission that allows the timer to read. -/
theorem activate (kv : GoInterface) (γ : MvccName) (d : KBReal) (Pk : IProp GF) (E₀ : CoPset) :
    isMvcc kv γ ∗ mvccBackend γ quarter (etcdStorage d) Pk ={E₀}=∗
    ∃ r g : GName, observing γ d g ∗ live r ∗ □ readRule γ d r ∗
      □ (∀ E : CoPset, ⌜↑mvccN ⊆ E⌝ -∗ live r -∗ observing γ d g ={E}=∗
        mvccBackend γ quarter (etcdStorage d) Pk) := by
  iintro ⟨#Hmv, Hq⟩
  ihave ⟨%s, #Hs⟩ := isMvcc_store kv γ $$ Hmv
  iunfold isStore at Hs
  iNamed Hs
  iunfold mvccBackend at Hq
  icases Hq with ⟨Ht, %p, %o, %bk, Hcur, %hd, #Hbk, #⟨%s', #Hrg⟩, #Hhp, #Hwt, %hl⟩
  have he : bk = d := hd.2.2
  subst bk
  let C := handles (GF := GF) s s' (γ : StoreNames) p
  have hu : usable C (γ : StoreNames).api d (active γ p o) := active_usable s s' γ p o d hd.1 hd.2.1
  imod startSlot C (resources γ p o d) (γ : StoreNames).api d none hu E₀ $$ [Ht Hcur] with ⟨%r, %g, #Hi, Hlive, Hkey⟩
  · simp only [resources, active]; iframe Ht Hcur
  imodintro
  iexists r, g
  isplitl [Hkey]
  · iunfold observing
    iexists p, o, r, C
    isplitr; · ipureintro; exact hu
    iframe Hi Hkey
  isplitl [Hlive]; · iexact Hlive
  isplitr
  · iunfold readRule
    iintro !> %σ %P %S %X %E %he ⟨Hr, Hσ, Ho⟩
    ihave #Hwp : writerInv (GF := GF) s ((γ : StoreNames).withPhys p) $$ []
    · rw [show writerInv (GF := GF) s ((γ : StoreNames).withPhys p) = writerInv s γ from rfl]
      iexact Hwi
    iunfold mvccState at Hσ
    iunfold mvccState
    iapply readSlot C (resources γ p o d) (γ : StoreNames).api d r g σ P S X E he
    iframe Hi Hr Hσ Ho
    imodintro; unfold C handles; iframe Hwp Hrg
  iintro !> %E %he Hlive Hobs
  iunfold observing at Hobs
  icases Hobs with ⟨%_, %_, %_, %_, -, -, Hkey⟩
  imod openSlot C (resources γ p o d) (γ : StoreNames).api d r g none E (nclose_subseteq' "timer" he) $$
    [$Hi $Hkey] with ⟨Ha, ⟨-, Hcancel⟩⟩
  imod Hcancel $$ Hlive with -
  isimp only [resources, active] at Ha
  icases Ha with ⟨Ht, Hcur⟩
  imodintro
  iunfold mvccBackend; iframe Ht
  iexists p, o, d
  iframe Hcur Hbk Hhp Hwt
  isplitr; · ipureintro; exact hd
  isplit; · iintro !>; iexists s'; iexact Hrg
  ipureintro; exact hl

/-- A whole-share caller can create the observer locally. Its live
permission stays with this caller and cancels the observer after thaw. -/
private theorem localObserver (kv : GoInterface) (γ : MvccName) (d : KBReal) (Pk : IProp GF) :
    isMvcc kv γ ∗ mvccBackend γ 1 (etcdStorage d) Pk ={⊤}=∗
    ∃ g : GName, observing γ d g ∗ mvccBackend γ callerShare (etcdStorage d) Pk ∗
      (observing γ d g -∗ mvccBackend γ callerShare (etcdStorage d) Pk ={⊤}=∗
        mvccBackend γ 1 (etcdStorage d) Pk) := by
  iintro ⟨#Hmv, HB⟩
  have hsum := shares_add
  have hf := (mvccBackend_fractional (GF := GF) γ (etcdStorage d) Pk).fractional callerShare quarter
  rw [hsum] at hf
  icases hf.1 $$ HB with ⟨HB, Hq⟩
  imod activate kv γ d Pk ⊤ $$ [$Hmv $Hq] with ⟨%r, %g, Hobs, Hr, -, #Hback⟩
  imodintro; iexists g
  isplitl [Hobs]; · iexact Hobs
  isplitl [HB]; · iexact HB
  iintro Hobs HB
  imod Hback $$ %⊤ %CoPset.subseteq_top Hr Hobs with Hq
  imodintro; iapply hf.2; iframe HB Hq

end TimerSlot

theorem mvccImage_snapshot.law_holds : mvccImage_snapshot.law (GF := GF) := by
  intro hSnap _ kv
  intro γ
  intro d Pk qo R Q Φ
  iintro %Ψ ⟨#Hpkg, #Hmv, HB, Ho, Hwb, Htok, Hrd, HR, #HQ, HAU⟩ HΨ
  imod TimerSlot.localObserver kv γ d Pk $$ [$Hmv $HB] with
    ⟨%g, Hobs, HB, Hback⟩
  iapply wp_fupd
  iapply TimerSlot.snapshotLive g hSnap kv γ d Pk qo R Q Φ $$
    [Hobs HB Ho Hwb Htok Hrd HR HAU]
  · iframe Hpkg Hmv Hobs HB Ho Hwb Htok Hrd HR HQ HAU
  iintro !> %sp %D ⟨Hsn, Ho, Hrd, HR, ⟨Hkey, HB⟩, HQd, Hwf, Himg⟩
  imod Hback $$ Hkey HB with HB
  imodintro; iapply HΨ; iframe Hsn Ho Hrd HR HB HQd Hwf Himg

theorem mvccImage_stop.law_holds : mvccImage_stop.law (GF := GF) := by
  intro kv
  intro γ
  intro d Pk D Φ
  iintro ⟨#Hmv, HB, Hsv, HAU⟩
  imod TimerSlot.localObserver kv γ d Pk $$ [$Hmv $HB] with
    ⟨%g, Hobs, HB, Hback⟩
  imod TimerSlot.stopLive g kv γ d Pk D Φ $$ [$Hmv $Hobs $HB $Hsv $HAU]
    with ⟨⟨Hkey, HB⟩, Hsv, Himg⟩
  imod Hback $$ Hkey HB with HB
  imodintro; iframe HB Hsv Himg

end snapshot

section commit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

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
  iunfold mvccState at Hσ
  imod commitAt E (mvccN_writer_reg hE).1 (mvccN_writer_reg hE).2 s s' γ p o d hk hcm σ q S X $$
    [Hσ HF Hcur HW Hva Hdl Hfk] with ⟨⟨Hσ,HF,Hcur,HW,Hva,Hdl,Hfk⟩,Hnone,Hreg,Himg⟩
  · iframe Hwp Hrg Hσ HF Hcur HW Hva Hdl Hfk
  imodintro
  iunfold mvccState; iframe Hσ HW Hva Hdl Hfk Hnone Hreg Himg
  iunfold mvccBackend; iframe HF; iexists p,o,d
  iframe Hcur Hbk
  isplitr; · ipureintro; exact ⟨hpk,hcm,rfl⟩
  iframe Hhp Hwt
  iexists s'; iexact Hrg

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
