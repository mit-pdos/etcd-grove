/-
**`applySnapshot`'s open of the snapshot's backend** (D22 receiver epochs, S8d, 2026-10-26;
`notes/snapshot-s8-plan.md`): lemmas outside the spec/proof discipline (ghost steps, no code).

* `snap_create`: `OpenSnapshotBackend`'s creation step (`openPre`'s wand) for the backend the apply
  thread opens: the store's late registration slot, the batch lock's resource at the announced
  physical names (`ci_announce`) and what `applySnapshot` keeps (`snapOpenK`).
* `boot_create` (2026-11-01): the same step at the boot open, without the announcement: what
  `bootOk`'s `#Hmeta` is the output of.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
/- (T10 session 10) Generic over the apply protocol's image row `Rw` (`consInv γA Rw`). -/
variable {Rw : TRow GF}
-- (keepfix-d) the consistent index's pair predicate (`isCI ci γ CP`)
variable {CP : w64 → w64 → w64 → IProp GF}

/-- **What `applySnapshot` keeps of a backend it opens** (D22 receiver epochs, S8d): the
announcement of the fresh physical names `futPhys π0 γB` in the protocol's futures (its claim
token and index), which `ci_swap_au` turns into the registration at `SetBackend`, and the new
backend's close right (`γB.cls`, which the futures' deposit does not name); (J8a-4, 2026-11-01)
the meta reads of the new backend at those names (`applySnapshot.specSnapM`'s premise at its fresh
keys and payment rights, `snap_create`). -/
def snapOpenK (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams) (D : backend.Data)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) (γB : backend.BNames) : IProp GF :=
  iprop(ghostVar γB.cls 1 () ∗
    -- (claim tie step 4, ledger 2026-12-08) the apply thread's half of the backend's claim ghost, at the claim of
    -- the opened data `D`
    dghostVar π0.ck (DFrac.own (1 : Qp).half)
      (claimOfP P D) ∗
    (∀ (W : IProp GF) (b : Loc),
      backend.isBackend γB P W
        (batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB))) b -∗
      metaSlot γB P b -∗
      applyMetaAt (γA.withPh (futPhys π0 γB)) γB P b (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    ∃ (j : Nat) (γc : GName), token γc ∗ monoListIdxOwn γA.fut j (futPhys π0 γB, γc))

/-- **The creation step of the backend `applySnapshot` opens** (`openPre`'s wand): the fresh
backend's own keys (at the image `D`, whose meta keys are `π0.m0`) and payment rights give the
open's write invariant `W` back (strict M1: the store's `mvccW gx`; until then `lateW gx`), the batch lock's resource at the announced names
(`ci_announce`: the payment rights deposited in the futures) and the announcement; (J8a-4,
2026-11-01) with `applySnapshot.specSnapM`'s meta premise `HmS`, applied to the fresh keys and
payment rights before they go, the new backend's meta reads. -/
theorem snap_create (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams)
    (D : backend.Data) (W : IProp GF) (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) :
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
      ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn⌝ -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
        backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
        applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ⊢
    -- (keepfix (c), S5) the image's stored pair committed, or its index 0
    (⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
    inv applyN (consInv (GF := GF) γA Rw Lk) -∗ token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
      -- (claim tie step 4) the backend's claim ghost, fresh, at the claim of `D`
      dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗
      W -∗
      -- (d6 §13.10, D2) the caller's row, at the backend's names: the batch lock's resource carries it
      (∀ γB : backend.BNames, Ir γB) -∗
      -- (d6 4a′) the caller's index-indexed row at the image's stored index, at the backend's names
      (∀ γB : backend.BNames, Q γB π0.m0.1) -∗
      -- (I-L, backend-il lead 13) the lock generation's floor `π0.q` at the image's stored index
      srvLockQ π0.q π0.m0.1 -∗
      ∀ γB : backend.BNames, backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ={⊤}=∗
        W ∗ batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)) ∗
        snapOpenK cl γA π0 P D Ir Q γB := by
  iintro #HmS #Hpr #Hinv Hpend Hmt Hck HW HIr HQ HL %γB ⟨Hk, Hfr⟩
  icases ck_halves π0.ck _ $$ Hck with ⟨Hck1, Hck2⟩
  ispecialize HIr $$ %γB
  ispecialize HQ $$ %γB
  have hc : ciKeys P ∧ metaIs D (futPhys π0 γB).m0 ∧ metaRaftTermOf D = (futPhys π0 γB).rk0 ∧
      (futPhys π0 γB).bwb = γB.wb ∧ (futPhys π0 γB).bopn = γB.opn := ⟨hP, hm, hr, rfl, rfl⟩
  icases HmS $$ %(futPhys π0 γB) %γB %P %D %hc Hk Hfr with ⟨Hk, Hfr, HmB⟩
  ispecialize HmB $$ %(Ir γB) %(Q γB)
  ihave HTM : metaTMR (GF := GF) cl (futPhys π0 γB) γB P (Ir γB) (Q γB) (m := π0.m0) $$ [Hk HIr HQ HL Hck1]
  · iunfold metaTMR
    iframe HIr HQ HL
    iexists D; iframe Hk Hck1
    isplitr; · ipureintro; exact hm
    isplitr; · iexact Hpr
    ileft; ipureintro; exact ⟨rfl, hr⟩
  imod ci_announce (Lk := Lk) γA (futPhys π0 γB) γB (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)) π0.m0 rfl rfl rfl
    $$ Hinv Hfr Hpend Hmt HTM with ⟨Hbl, Hcls, %j, %γc, Htc, #Hidx⟩
  imodintro
  iframe HW Hbl
  iunfold snapOpenK
  iframe Hcls HmB Hck2
  iexists j, γc
  iframe Htc Hidx

/-- (I-L, Track (ii)) **`snapOpenK` at a caller's batch-lock resource `Pr`**: the meta-read wand accepts `isBackend` at
`Pr γB` (`snapOpenK` is its instance at `Pr := fun _ _ => iprop(True)`, definitionally). -/
def snapOpenKR (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams) (D : backend.Data)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (γB : backend.BNames) : IProp GF :=
  iprop(ghostVar γB.cls 1 () ∗
    dghostVar π0.ck (DFrac.own (1 : Qp).half)
      (claimOfP P D) ∗
    (∀ (W : IProp GF) (b : Loc),
      backend.isBackend γB P W
        (batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB))) b (Pr γB) -∗
      metaSlot γB P b -∗
      applyMetaAt (γA.withPh (futPhys π0 γB)) γB P b (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    ∃ (j : Nat) (γc : GName), token γc ∗ monoListIdxOwn γA.fut j (futPhys π0 γB, γc))

theorem snapOpenK_eq_R (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams) (D : backend.Data)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF) :
    snapOpenK (GF := GF) cl γA π0 P D Ir Q = snapOpenKR cl γA π0 P D Ir Q (fun _ _ => iprop(True)) := rfl

/-- (I-L, Track (ii)) **`snap_create` at a caller's batch-lock resource `Pr`**: as `snap_create`, producing `snapOpenKR`
over a `HmS` at `Pr γB`. -/
theorem snap_createR (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams)
    (D : backend.Data) (W : IProp GF) (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True)) :
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
      ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn⌝ -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
        backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b (Pr γB) -∗ metaSlot γB P b -∗
        applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ⊢
    (⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
    inv applyN (consInv (GF := GF) γA Rw Lk) -∗ token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
      dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗
      W -∗
      (∀ γB : backend.BNames, Ir γB) -∗
      (∀ γB : backend.BNames, Q γB π0.m0.1) -∗
      srvLockQ π0.q π0.m0.1 -∗
      ∀ γB : backend.BNames, backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ={⊤}=∗
        W ∗ batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)) ∗
        snapOpenKR cl γA π0 P D Ir Q Pr γB := by
  iintro #HmS #Hpr #Hinv Hpend Hmt Hck HW HIr HQ HL %γB ⟨Hk, Hfr⟩
  icases ck_halves π0.ck _ $$ Hck with ⟨Hck1, Hck2⟩
  ispecialize HIr $$ %γB
  ispecialize HQ $$ %γB
  have hc : ciKeys P ∧ metaIs D (futPhys π0 γB).m0 ∧ metaRaftTermOf D = (futPhys π0 γB).rk0 ∧
      (futPhys π0 γB).bwb = γB.wb ∧ (futPhys π0 γB).bopn = γB.opn := ⟨hP, hm, hr, rfl, rfl⟩
  icases HmS $$ %(futPhys π0 γB) %γB %P %D %hc Hk Hfr with ⟨Hk, Hfr, HmB⟩
  ispecialize HmB $$ %(Ir γB) %(Q γB)
  ihave HTM : metaTMR (GF := GF) cl (futPhys π0 γB) γB P (Ir γB) (Q γB) (m := π0.m0) $$ [Hk HIr HQ HL Hck1]
  · iunfold metaTMR
    iframe HIr HQ HL
    iexists D; iframe Hk Hck1
    isplitr; · ipureintro; exact hm
    isplitr; · iexact Hpr
    ileft; ipureintro; exact ⟨rfl, hr⟩
  imod ci_announce (Lk := Lk) γA (futPhys π0 γB) γB (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)) π0.m0 rfl rfl rfl
    $$ Hinv Hfr Hpend Hmt HTM with ⟨Hbl, Hcls, %j, %γc, Htc, #Hidx⟩
  imodintro
  iframe HW Hbl
  iunfold snapOpenKR
  iframe Hcls HmB Hck2
  iexists j, γc
  iframe Htc Hidx

/-- **The boot open's creation step** (2026-11-01, the user's decision, `notes/decisions.md`,
"bootOk's boot metadata"): `snap_create` without the announcement (the boot backend's names are the
registry's first). At the open of data `D` whose meta keys are `γA.m0`, the fresh backend's own keys
and payment rights (`OpenBackend`'s `openPre` wand arguments), with the protocol's pieces
`consInv_alloc` gives (at `bwb := γB.wb`, `bopn := γB.opn`), make the batch lock's resource
`batchLockInv γA (metaTMR cl γA.ph γB P)`, give the payment rights back, and through `bootOk`'s
`#HmetaSnap` at `π := γA.ph` give the meta reads of every backend with that lock resource:
`bootOk`'s `#Hmeta` is this step's output at `bootstrap`'s open (names-only, so `bootOk` states it). -/
theorem boot_create (cl : Cluster) (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (D : backend.Data) (hP : ciKeys P) (hm : metaIs D γA.m0) (hr : metaRaftTermOf D = γA.rk0)
    (hwb : γA.ph.bwb = γB.wb) (hopn : γA.ph.bopn = γB.opn) :
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
      ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn⌝ -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
        backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
        applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ⊢
    (⌜γA.m0.1 = W64 0⌝ ∨ □ srvCIPair cl γA.m0.1 γA.m0.2) -∗
    token γA.pend -∗ ghostVar γA.mt (1 : Qp).half γA.m0.1 -∗ applyRegd γA -∗
      -- (I-L, backend-il lead 13) the lock generation's floor at the opened stored index
      srvLockQ γA.ph.q γA.m0.1 -∗
      -- (claim tie step 4) the batch lock's half of the backend's claim ghost, at the claim of `D`
      metaCk γA.ph P D -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      batchLockInv (GF := GF) γA (metaTMR cl γA.ph γB P) ∗ backend.bFresh γB ∗
        ∀ (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv γA (metaTMR cl γA.ph γB P)) b -∗ metaSlot γB P b -∗
          applyMetaAt γA γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) := by
  iintro #HmS #Hpr Hpend Hmt #Hreg HL Hck Hk Hfr
  have hc : ciKeys P ∧ metaIs D γA.ph.m0 ∧ metaRaftTermOf D = γA.ph.rk0 ∧ γA.ph.bwb = γB.wb ∧
      γA.ph.bopn = γB.opn := ⟨hP, hm, hr, hwb, hopn⟩
  icases HmS $$ %γA.ph %γB %P %D %hc Hk Hfr with ⟨Hk, Hfr, HmB⟩
  ispecialize HmB $$ %(iprop(True) : IProp GF) %(fun _ => (iprop(True) : IProp GF))
  iframe Hfr HmB
  iunfold batchLockInv
  iexists γA.m0
  iframe Hmt Hpend
  isplitl [Hk Hck HL]
  · iunfold metaTMR
    isplitl [Hk Hck]
    rotate_left
    · iframe HL
    iexists D; iunfold metaCk at Hck; iframe Hk Hck
    isplitr; · ipureintro; exact hm
    isplitr; · iexact Hpr
    ileft; ipureintro; exact ⟨rfl, hr⟩
  isplitr
  · iunfold applyRegdF; ileft; iexact Hreg
  ileft; ipureintro; rfl

/-- **Two watchable stores over one inner store are one** (persistent facts only): the inner store's
`ReadView` field names one read view, whose `kv` names its watchable store. -/
theorem isWatchableStore_agree [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (s1 s2 st : Loc) (γ1 γ2 : mvcc.WsNames) :
    mvcc.isWatchableStore (GF := GF) s1 st γ1 ∗ mvcc.isWatchableStore s2 st γ2 ⊢ ⌜s1 = s2⌝ := by
  iintro ⟨H1, H2⟩
  iunfold mvcc.isWatchableStore at H1 H2
  icases H1 with ⟨%vc1, %stc1, %rv1, %γv1, H1⟩
  icases H2 with ⟨%vc2, %stc2, %rv2, %γv2, H2⟩
  iNamed H1
  icases H2 with ⟨-, -, #Hrv', #Hrvkv', -⟩
  icombine Hrv Hrv' gives %Heq
  have h1 : rv1 = rv2 := by
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at Heq
    exact GoGlobalContext.intoVal_inj_loc Heq
  subst h1
  icombine Hrvkv Hrvkv' gives %Heq2
  ipureintro
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at Heq2
  exact GoGlobalContext.intoVal_inj_loc Heq2

/-- **The readers' tokens' open shares** (W7): each reader token of the backend carries the share
`rdOpen` of its open token. -/
theorem bkRTx_shares (γB : backend.BNames) (P : backend.BParams) (b : Loc) : ∀ n : Nat,
    ([∗list] _x ∈ List.replicate n (), mvcc.bkRTx (GF := GF) γB P b) ⊢
      [∗list] _x ∈ List.replicate n (), backend.bOpen γB backend.rdOpen
  | 0 => by simp only [List.replicate]; iintro -; iapply BigSepL.bigSepL_nil.2; itrivial
  | n + 1 => by
    simp only [List.replicate]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    iunfold mvcc.bkRTx at H1
    icases H1 with ⟨-, H1⟩
    iapply BigSepL.bigSepL_cons.2
    iframe H1
    iapply bkRTx_shares γB P b n $$ H

section swap
variable [cindex_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

/-- **`ci.SetBackend(newbe)` by the apply thread** (`ci_swap_au` at `SetBackend`'s linearization
point): the protocol moves to the announced names `π'` at the state `s'`; the apply thread gets its
state there, their registration, the new backend's deposited payment rights (`futStash`) and the
consistent index's owner share at `newbe`. -/
theorem wp_ci_swapR (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ Rw) ∗ □ Rw.IR s'.eff s'.p ∗ bootEnded γ ∗ applyThread γ s ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ dghostVar π'.wr (DFrac.own 1) false ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc)) -∗
      (applyThread (γ.withPh π') s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt -∗
        Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, #Hir, #Hend, Hst, Hown, Hrt, Hmt, Hwr, Hls, Htc, #Hidx⟩ HΦ
  iapply (hSB ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hst Hmt Hwr Hls Htc]
  · iframe Hpkg Hci Hown Hrt
  iapply ci_swap_auR γ s s' π' j γc (iprop(ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())) hk' hps' hok hle
    $$ Hinv Hir Hend Hst Hmt Hwr Hls Htc Hidx
  iintro Hst Hreg Hfs Hown Hrt
  iapply HΦ
  iframe

/-- (bootstrap restart S4-A, 2026-12-02) **`ci.SetBackend(newbe)` in the boot** (`ci_swap_bootR` at
`SetBackend`'s linearization point): the booting thread's token, given back, and the old names'
batch-lock mirror half (the closed backend's, or the never-opened placeholder's), which makes them
dead. -/
theorem wp_ci_swapBootR (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt x : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hp' : s'.p = π'.m0.1) (Lk : TLink GF := TLink.triv) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ Rw Lk) ∗ □ Rw.IR s'.eff s'.p ∗ bootTok γ ∗
        ghostVar γ.mt (1 : Qp).half x ∗ applyThread γ s ∗ ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ dghostVar π'.wr (DFrac.own 1) false ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc)) -∗
      (applyThread (γ.withPh π') s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗ bootTok γ ∗
        ciOwner ci be ∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, #Hir, Htok, Hx, Hst, Hown, Hrt, Hmt, Hwr, Hls, Htc, #Hidx⟩ HΦ
  iapply (hSB ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Htok Hx Hst Hmt Hwr Hls Htc]
  · iframe Hpkg Hci Hown Hrt
  iapply ci_swap_bootR (Lk := Lk) γ s s' π' j γc (iprop(ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())) x hk' hps' hok hle hp'
    $$ Hinv Hir Htok Hx Hst Hmt Hwr Hls Htc Hidx
  iintro Hst Hreg Hfs Htok Hown Hrt
  iapply HΦ
  iframe

/-- `wp_ci_swapR` at the trivial image row. -/
theorem wp_ci_swap (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ) ∗ bootEnded γ ∗ applyThread γ s ∗ ciOwner ci b ∗
        ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ dghostVar π'.wr (DFrac.own 1) false ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc)) -∗
      (applyThread (γ.withPh π') s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt -∗
        Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, #Hend, Hst, Hown, Hrt, Hmt, Hwr, Hls, Htc, #Hidx⟩ HΦ
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (wp_ci_swapR (Rw := TRow.triv) hSB γ ci s s' π' j γc b be rt hk' hps' hok hle)
    $$ [Hst Hown Hrt Hmt Hwr Hls Htc] HΦ
  iframe Hpkg Hci Hinv Ht Hend Hst Hown Hrt Hmt Hwr Hls Htc Hidx

/-- `wp_ci_swapBootR` at the trivial image row. -/
theorem wp_ci_swapBoot (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt x : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hp' : s'.p = π'.m0.1) (Lk : TLink GF := TLink.triv) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootTok γ ∗ ghostVar γ.mt (1 : Qp).half x ∗
        applyThread γ s ∗ ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ dghostVar π'.wr (DFrac.own 1) false ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc)) -∗
      (applyThread (γ.withPh π') s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗ bootTok γ ∗
        ciOwner ci be ∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Htok, Hx, Hst, Hown, Hrt, Hmt, Hwr, Hls, Htc, #Hidx⟩ HΦ
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (wp_ci_swapBootR (Rw := TRow.triv) hSB γ ci s s' π' j γc b be rt x hk' hps' hok hle hp' Lk)
    $$ [Htok Hx Hst Hown Hrt Hmt Hwr Hls Htc] HΦ
  iframe Hpkg Hci Hinv Ht Htok Hx Hst Hown Hrt Hmt Hwr Hls Htc Hidx

end swap

end lemmas

end EtcdGrove
end Perennial
