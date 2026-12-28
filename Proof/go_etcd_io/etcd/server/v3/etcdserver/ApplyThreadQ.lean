/- Lean-first (no Rocq counterpart). I-L, I-B, I-CU.
**Split apply-thread ownership `applyThreadQ γ q s` for agreement-only consumers**
(codex-1 #92 7684815474, 7685082831):
- Plain `applyThread γ s` (`curOwn γ` at `1/2`) and `bootView` stay 100% unchanged.
- `applyThreadQ γ q s := ghostVar γ.st (1/2) s ∗ ghostVar γ.cur q γ.ph` (coinciding definitionally
  with `applyThread γ s` at `q = 1/2`), with `consInv_openQ`, `boot_mintQ`, `ci_read_auQ`,
  `read_boot_auQ`, `read_ci_boot_auQ`, `ci_load_store_auQ`, `ci_get_auQ`, `wp_ci_getAtQ`,
  `ci_reset_auQ`, `vse_wp_ci_resetQ`, `bootLendQ`, `bootMetaAt_gateQ`, `rt_curQ`,
  `bootMetaAtRT0Q` / `bootstrapBackend.metaRT0Q_real`, `ci_swap_bootR_E`, `bootBackendRowsRXQ`,
  and `bootBackendRowsRAtXQ`.
Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaRT0
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaRT0Law
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOpen
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std backend go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex

section coreQ
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem applyThread_splitQ (γ : ApplyNames) (s : ApplyState) :
    applyThread (GF := GF) γ s ⊣⊢
      applyThreadQ γ (1 : Qp).half.half s ∗ ghostVar γ.cur (1 : Qp).half.half γ.ph := by
  unfold applyThread applyThreadQ curOwn
  constructor
  · iintro ⟨Hs, Hcu⟩
    icases (ghostVar_split_half γ.cur (1 : Qp).half γ.ph).1 $$ Hcu with ⟨Ha, Hb⟩
    iframe Hs Ha Hb
  · iintro ⟨⟨Hs, Ha⟩, Hb⟩
    iframe Hs
    iapply (ghostVar_split_half γ.cur (1 : Qp).half γ.ph).2 $$ [$Ha $Hb]

theorem applyThreadQ_split (γ : ApplyNames) (q : Qp) (s : ApplyState) :
    applyThreadQ (GF := GF) γ q s ⊣⊢
      applyThreadQ γ q.half s ∗ ghostVar γ.cur q.half γ.ph := by
  unfold applyThreadQ
  constructor
  · iintro ⟨Hs, Hcu⟩
    icases (ghostVar_split_half γ.cur q γ.ph).1 $$ Hcu with ⟨Ha, Hb⟩
    iframe Hs Ha Hb
  · iintro ⟨⟨Hs, Ha⟩, Hb⟩
    iframe Hs
    iapply (ghostVar_split_half γ.cur q γ.ph).2 $$ [$Ha $Hb]

theorem applyThread_of_Q18 (γ : ApplyNames) (s : ApplyState) :
    applyThreadQ (GF := GF) γ (1 : Qp).half.half.half s ∗
      ghostVar γ.cur (1 : Qp).half.half.half γ.ph ∗
      ghostVar γ.cur (1 : Qp).half.half γ.ph ⊢ applyThread γ s := by
  iintro ⟨H1, H2, H3⟩
  ihave Hq := (applyThreadQ_split γ (1 : Qp).half.half s).2 $$ [$H1 $H2]
  iapply (applyThread_splitQ γ s).2 $$ [$Hq $H3]

/-- `boot_mint` at any fraction `q` of `γ.cur`. -/
theorem boot_mintQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ bootTok γ -∗ ghostVar γ.cur q γ.ph ={⊤}=∗
      bootTok γ ∗ ghostVar γ.cur q γ.ph ∗ bootIdx γ.reg γ.dn γ.m0.1 := by
  iintro #Hinv Htok Hcu
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  iunfold consRest at Hr
  icases Hr with ⟨Ha, Hret, Hfut, Hbr⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨%Hsort, %nd, Hdn, %Hnd, Hdead, Hflag⟩
  icases Hflag with (⟨Hh, %Hnl⟩ | #Hend)
  rotate_left
  · iexfalso; iapply bootTok_ended_false γ $$ [$Htok $Hend]
  ihave #Hlb := monoListLbOwn_get γ.reg 1 (l ++ [γ.ph]) $$ Ha
  ihave #Hnlb := monoNatLbOwn_get γ.dn 1 nd $$ Hdn
  imod Hclose $$ [HL Hci Hi Ha Hret Hfut Hdn Hdead Hh] with -
  · inext
    iunfold consInv; iexists γ.ph, l, s0, mi, w
    iunfold curOwn at Hci; iframe Hci Hi Hir HL
    iunfold consRest; iframe Ha Hret Hfut
    iunfold bootRest; isplitr; · ipureintro; exact Hsort
    iexists nd; iframe Hdn Hdead; isplitr; · ipureintro; exact Hnd
    ileft; iframe Hh; ipureintro; exact Hnl
  imodintro; iframe Htok Hcu
  iunfold bootIdx; iexists l, γ.ph; rw [← Hnl]; iframe Hlb Hnlb; ipureintro; rfl

/-- `ci_read_au` at any fraction `q` of `γ.cur`. -/
theorem ci_read_auQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (Ψ : w64 → IProp GF)
    (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThreadQ γ q s -∗ (applyThreadQ γ q s -∗ Ψ s.k) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗ Ψ k) := by
  iintro #Hinv Hst HΨ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hrel Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL; ileft; iunfold consInvAt; iframe Hfzt; iframe
    ipureintro; exact ⟨Hmk, Hk0, Hw0⟩
  imodintro
  iapply HΨ; iunfold applyThreadQ; iframe Hst Hcu

/-- `read_boot_au` at any fraction `q` of `γ.cur`, preserving `bootView` untouched (since `bootView`
lends the invariant's own `curOwn`, never the caller's share). -/
theorem read_boot_auQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (hs : bootWinSt γ s)
    (Ψ : MetaCI → IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThreadQ γ q s -∗ (applyThreadQ γ q s -∗ Ψ γ.m0) -∗
      readAU (⊤ \ ↑applyN) (bootView γ) Ψ := by
  iintro #Hinv Hst HΨ
  unfold readAU
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  have hmi : mi = γ.m0.1 := mi_win Hmk Hk0 Hw0 hs
  iunfold hkcP at Hhc
  icases Hhc with ⟨%d, Hd, %Hok, #Hrr⟩
  rw [hmi] at Hok
  imodintro
  iexists γ.m0
  isplitl [Hs Hci Hd]
  · iunfold bootView
    isplitl [Hs Hci]
    · iexists s; iframe Hs Hci; ipureintro; exact ⟨hs, rfl⟩
    iexists d; iframe Hd Hrr; ipureintro; exact hkcOk_win Hok
  iintro Hbv
  iunfold bootView at Hbv
  icases Hbv with ⟨⟨%s1, Hs, Hci, %hs1⟩, %d1, Hd, %Hm', #Hrr'⟩
  icombine Hst Hs gives %Heq1
  obtain ⟨_, rfl⟩ := Heq1
  imod Hclose $$ [Hci Hk Hs Hm Hw Hrel Hfzt Hd Hr HL] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL; ileft; iunfold consInvAt
    iframe Hk Hs Hm Hw Hrel Hfzt
    isplitr; · ipureintro; exact Hmk
    isplitr; · ipureintro; exact Hk0
    isplitr; · ipureintro; exact Hw0
    isplitl [Hd]
    · iunfold hkcP; iexists d1; iframe Hd Hrr'
      ipureintro; rw [hmi]; exact ⟨γ.m0, Hm', Int.le_refl _, Int.le_refl _, fun _ => rfl⟩
    ipureintro; exact Hwm
  imodintro
  iapply HΨ; iunfold applyThreadQ; iframe Hst Hcu

/-- `read_ci_boot_au` at any fraction `q` of `γ.cur`. -/
theorem read_ci_boot_auQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (hs : bootWinSt γ s)
    (Ψ : MetaCI → IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThreadQ γ q s -∗ (applyThreadQ γ q s -∗ Ψ (loadedMeta γ.m0)) -∗
      readCIAU (⊤ \ ↑applyN) (bootView γ) Ψ := by
  iintro #Hinv Hst HΨ
  iunfold readCIAU
  iapply read_boot_auQ (Lk := Lk) γ q s hs $$ Hinv Hst
  iintro Hst
  unfold loadedMeta
  by_cases h0 : γ.m0.1 = W64 0
  · simp only [h0, ↓reduceIte]
    iapply HΨ $$ Hst
  · simp only [h0, ↓reduceIte]
    iapply read_boot_auQ (Lk := Lk) γ q s hs $$ Hinv Hst
    iintro Hst
    iapply HΨ $$ Hst

/-- `ci_load_store_au` at any fraction `q` of `γ.cur`. -/
theorem ci_load_store_auQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (hk : s.k = W64 0)
    (hp : s.pending = false) (Φ : IProp GF) (Lk : TLink GF := TLink.triv)
    (M : IProp GF := iprop(True)) (hM : lkMoveK γ Lk M := by exact lkMoveK_triv _) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThreadQ γ q s -∗ M -∗
      (applyThreadQ γ q { s with k := γ.m0.1 } -∗ M -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci γ.m0.1 ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst Hbt HΦ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  have hmi : mi = γ.m0.1 := Hk0 hk
  subst hmi
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with %Hok
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves { s with k := γ.m0.1 } $$ Hst Hs with ⟨Hst, Hs⟩
  icases hM _ γ.m0.1 $$ [$Hbt $HL] with ⟨Hbt, HL⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s { s with k := γ.m0.1 } γ.m0.1 w (ciEff_load_le γ s.k hk) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL; ileft; iunfold consInvAt; iframe Hfzt; iframe
    iunfold flightInv; dsimp only; (try rw [hp])
    ipureintro
    unfold stOk ciEff at Hok ⊢
    simp only [hk, ↓reduceIte] at Hok
    refine ⟨fun _ => Int.le_refl _, fun _ => rfl, Int.le_refl _, ?_⟩
    split <;> simp_all
  imodintro
  iapply HΦ $$ [Hst Hcu] Hbt
  iunfold applyThreadQ; iframe Hcu; (try rw [hp]); iexact Hst

/-- `ci_get_au` at any fraction `q` of `γ.cur`. -/
theorem ci_get_auQ {Rw : TRow GF} (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (q : Qp)
    (ci : Loc) (b : GoInterface) (rt : w64) (st : ApplyState) (hp : st.pending = false)
    (Φ : val → IProp GF) (Lk : TLink GF := TLink.triv) (M : IProp GF := iprop(True))
    (hM : lkMoveK γ Lk M := by exact lkMoveK_triv _) :
    inv applyN (consInv γ Rw Lk) ⊢
      (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) -∗ applyThreadQ γ q st -∗ M -∗
      (applyThreadQ γ q (stLoaded γ st) -∗ M -∗ ciOwner ci b -∗ ciRaftTerm γ.ci rt -∗ Φ #(ciEff γ st.k)) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗
        if k = W64 0 then
          readCIAU (⊤ \ ↑applyN) (bootView γ) (fun m => iprop((⌜m.1 = W64 0⌝ ∨ □ P m.1 m.2 rt) ∗
            |={⊤ \ ↑ciN, ∅}=> ∃ k' : w64,
            ciIdx γ.ci k' ∗ (ciIdx γ.ci m.1 ={∅, ⊤ \ ↑ciN}=∗ (ciOwner ci b -∗ ciRaftTerm γ.ci rt -∗ Φ #m.1))))
        else (ciOwner ci b -∗ ciRaftTerm γ.ci rt -∗ Φ #k)) := by
  iintro #Hinv #HP0 Hst HM HΦ
  iapply ci_read_auQ (Lk := Lk) γ q st _ $$ Hinv Hst
  iintro Hst
  by_cases hk : st.k = W64 0
  · ihave #HP1 : iprop(⌜γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) $$ []
    · icases HP0 with (%h | #HP0)
      · ileft; ipureintro; exact h hk
      · iright; iexact HP0
    iclear HP0
    simp only [stLoaded, ciEff, hk, ↓reduceIte]
    iapply read_ci_boot_auQ (Lk := Lk) γ q st ⟨hp, Or.inl hk⟩ $$ Hinv Hst
    iintro Hst
    rw [loadedMeta_fst]
    isplitr
    · unfold loadedMeta
      by_cases h0 : γ.m0.1 = W64 0
      · simp only [h0, ↓reduceIte]; ileft; ipureintro; simp
      · icases HP1 with (%h | #HP1)
        · exact absurd h h0
        · simp only [h0, ↓reduceIte]; iright; imodintro; iexact HP1
    iapply ci_load_store_auQ (Lk := Lk) (M := M) (hM := hM) γ q st hk hp $$ Hinv Hst HM
    iintro Hst HM
    iapply HΦ $$ Hst HM
  · simp only [stLoaded, ciEff, hk, ↓reduceIte]
    iapply HΦ $$ Hst HM

/-- `wp_ci_getAt` at any fraction `q` of `γ.cur`. -/
theorem wp_ci_getAtQ {Rw : TRow GF} [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (q : Qp) (ci : Loc) (γB : backend.BNames)
    (Pb : backend.BParams) (bl : Loc) (b : GoInterface) (rt : w64) (st : ApplyState)
    (hp : st.pending = false) (Lk : TLink GF := TLink.triv) (M : IProp GF := iprop(True))
    (hM : lkMoveK γ Lk M := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ q st ∗ ciOwner ci b ∗
      applyMetaAt γ γB Pb bl b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) ∗ M) -∗
      (applyThreadQ γ q (stLoaded γ st) ∗ ciOwner ci b ∗ applyMetaAt γ γB Pb bl b ∗
        ciRaftTerm γ.ci rt ∗ M -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hown, Hat, Hrt, #HP0, HM⟩ HΦ
  iunfold applyMetaAt at Hat
  icases Hat with ⟨%Hb, Hslot, #Hmb⟩
  ihave #Hmb0 := Hmb $$ %Loc.null %(default : backend.DBNames) %((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf))
  iapply (hC ci γ.ci P b rt (⊤ \ ↑applyN) (bootView γ) (metaSlot γB Pb bl)
      (metaBL γ γB Pb bl Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)))) $$ [Hown Hrt Hslot] [HΦ Hst HM]
  · iframe Hpkg Hci Hown Hmb0 Hrt Hslot
  iapply ci_get_auQ (Lk := Lk) (M := M) (hM := hM) P γ q ci b rt st hp
    (fun v => iprop(metaSlot γB Pb bl -∗ Φ v)) $$ Hinv HP0 Hst HM
  iintro Hst HM Hown Hrt Hslot
  iapply HΦ
  iframe Hst Hown Hrt HM
  iunfold applyMetaAt
  isplitr; · ipureintro; exact Hb
  iframe Hslot Hmb

/-- `wp_ci_get` at any fraction `q` of `γ.cur`. -/
theorem wp_ci_getQ {Rw : TRow GF} (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (q : Qp) (ci : Loc) (b : GoInterface) (rt : w64)
    (st : ApplyState) (hp : st.pending = false) (Lk : TLink GF := TLink.triv)
    (hM : lkMoveK γ Lk iprop(True) := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ q st ∗ applyBackend γ ci b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt)) -∗
      (applyThreadQ γ q (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Hrt, #HP0⟩ HΦ
  iunfold applyBackend at Hbe
  icases Hbe with ⟨Hown, Hmb⟩
  iunfold applyMeta at Hmb
  icases Hmb with ⟨%γB, %Pb, %bl, %Hn, Hat⟩
  iapply wp_ci_getAtQ (Lk := Lk) (M := iprop(True)) (hM := hM) hC P γ q ci γB Pb bl b rt st hp $$
      [Hst Hown Hat Hrt] [HΦ]
  · iframe Hpkg Hci Hinv Hst Hown Hat Hrt HP0
  iintro ⟨Hst, Hown, Hat, Hrt, -⟩
  iapply HΦ
  iframe Hst Hrt
  iunfold applyBackend; iframe Hown
  iunfold applyMeta; iexists γB, Pb, bl; isplitr; · ipureintro; exact Hn
  iexact Hat

/-- `ci_reset_au` at any fraction `q` of `γ.cur`. -/
theorem ci_reset_auQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (hs : bootWinSt γ s)
    (Φ : IProp GF) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThreadQ γ q s -∗ bootTok γ -∗
      (applyThreadQ γ q { s with k := W64 0 } -∗ bootTok γ -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst Hbt HΦ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  have hp : s.pending = false := hs.1
  have hmi : mi = γ.m0.1 := by
    by_cases h0 : s.k = W64 0
    · exact Hk0 h0
    · have h1 : s.k = γ.m0.1 := hs.2.resolve_left h0
      have := Hmk h0
      rw [h1] at this
      exact uint_Z_inj.mp (by omega)
  subst hmi
  have hce : ciEff γ s.k = γ.m0.1 := bootWinSt_ciEff hs
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with %Hok
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves { s with k := W64 0 } $$ Hst Hs with ⟨Hst, Hs⟩
  icases consLk_move γ Lk s { s with k := W64 0 } rfl $$ [$Hbt $HL] with ⟨Hbt, HL⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s { s with k := W64 0 } γ.m0.1 w
      (by rw [hce]; unfold ciEff; simp) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL; ileft; iunfold consInvAt; iframe Hfzt; iframe
    iunfold flightInv; dsimp only; (try rw [hp])
    ipureintro
    unfold stOk at Hok ⊢
    rw [hce] at Hok
    refine ⟨fun h => absurd rfl h, fun _ => rfl, Int.le_refl _, ?_⟩
    unfold ciEff; simp only [↓reduceIte]; exact Hok
  imodintro
  iapply HΦ $$ [Hst Hcu] Hbt
  iunfold applyThreadQ; iframe Hcu; (try rw [hp]); iexact Hst

/-- `vse_wp_ci_reset` at any fraction `q` of `γ.cur`. -/
theorem vse_wp_ci_resetQ [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (q : Qp) (ci : Loc) (CP : w64 → w64 → w64 → IProp GF) (s : ApplyState)
    (b be : GoInterface) (rt : w64) (hs : bootWinSt γ s) (Lk : TLink GF := TLink.triv) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ applyThreadQ γ q s ∗ ciOwner ci b ∗
        ciRaftTerm γ.ci rt ∗ bootTok γ) -∗
      (applyThreadQ γ q { s with k := W64 0 } ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ bootTok γ -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hown, Hrt, Hbt⟩ HΦ
  iapply (hSB ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hst Hbt]
  · iframe Hpkg Hci Hown Hrt
  iapply ci_reset_auQ γ q s hs (iprop(ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())) Lk $$ Hinv Hst Hbt
  iintro Hst Hbt Hown Hrt
  iapply HΦ; iframe

/-- `bootLend` at any fraction `q` of `γ.cur` (preserving `bootView` unchanged). -/
theorem bootLendQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (hs : bootWinSt γ s)
    (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢
      metaLend (⊤ \ ↑applyN) (pureMeta γ.m0) (bootView γ) (applyThreadQ γ q s) := by
  iintro #Hinv
  iunfold metaLend
  iintro !> %Ψ Hst HAU
  iapply readAU_fupd
  iunfold readAU at HAU
  imod HAU with ⟨%m, %hm, Hcl⟩
  ihave HΨ := Hcl $$ %hm
  imod HΨ with HΨ
  imodintro
  subst hm
  iapply read_boot_auQ (Lk := Lk) γ q s hs (fun m => iprop(applyThreadQ γ q s ∗ Ψ m)) $$ Hinv Hst
  iintro Hst
  try dsimp only
  iframe Hst HΨ

/-- `bootMetaAt_gate` at any fraction `q` of `γ.cur`. -/
theorem bootMetaAt_gateQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) (s : ApplyState) (hs : bootWinSt γ s) (Lk : TLink GF := TLink.triv)
    (rtx : Loc := Loc.null) (nm : backend.DBNames := default)
    (rv : backend.RView := ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf))) :
    inv applyN (consInv γ Rw Lk) ⊢ bootMetaAt γ γB P bl b -∗
      isMetaBackend b (⊤ \ ↑applyN) (pureMeta γ.m0) iprop(metaSlot γB P bl ∗ applyThreadQ γ q s)
        iprop(metaBL γ γB P bl rtx nm rv ∗ applyThreadQ γ q s) := by
  iintro #Hinv Hm
  iunfold bootMetaAt at Hm
  icases Hm with ⟨-, #Hmb⟩
  ihave #Hmb0 := Hmb $$ %rtx %nm %rv
  ihave #HL := bootLendQ (Lk := Lk) γ q s hs $$ Hinv
  iapply isMetaBackend_gate $$ HL Hmb0

/-- `rt_cur` at any fraction `q` of `γ.cur`. -/
theorem rt_curQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (γB : backend.BNames) (P : backend.BParams)
    (D : backend.Data) (s : ApplyState) (hhkc : γ.ph.hkc = γB.hkc) (hrs : γ.ph.rs = γ.ci.rs)
    (R : IProp GF)
    (hR : ∀ d, R ∗ backend.hkcOwn γB d ⊢ R ∗ backend.hkcOwn γB d ∗ ⌜d = backend.hkData P D⌝)
    (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThreadQ γ q s -∗ ciRaftTerm γ.ci (W64 0) -∗ R ={⊤}=∗
      applyThreadQ γ q s ∗ ciRaftTerm γ.ci (W64 0) ∗ R ∗ ⌜hkRk (backend.hkData P D) = γ.ph.rk0⌝ := by
  iintro #Hinv Hst Hrt HR
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  iunfold hkcP at Hhc
  icases Hhc with ⟨%d, Hd, %Hok, #Hrr⟩
  ihave Hd : backend.hkcOwn γB d $$ [Hd]
  · iunfold backend.hkcOwn; rw [← hhkc]; iexact Hd
  icases (hR d) $$ [$HR $Hd] with ⟨HR, Hd, %Heq⟩
  iunfold ciRaftTerm at Hrt
  icases Hrt with ⟨Hrt, Hra⟩
  iunfold rsA at Hra
  icases Hra with (⟨-, Hp⟩ | ⟨%Hne, -⟩)
  rotate_left
  · exact absurd rfl Hne
  ihave Hp : rsPend (GF := GF) γ.ph.rs $$ [Hp]
  · rw [hrs]; iexact Hp
  icases hkcRt_pend γ.ph d $$ [$Hp $Hrr] with ⟨Hp, %Hrk⟩
  imod Hclose $$ [Hci Hr HL Hk Hs Hm Hw Hrel Hfzt Hd] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s0 s0 mi w (Int.le_refl _) s0.eff s0.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL; ileft; iunfold consInvAt
    iframe Hk Hs Hm Hw Hrel Hfzt
    isplitr; · ipureintro; exact Hmk
    isplitr; · ipureintro; exact Hk0
    isplitr; · ipureintro; exact Hw0
    isplitl [Hd]
    · iunfold hkcP; iexists d; iunfold backend.hkcOwn at Hd; rw [← hhkc]; iframe Hd Hrr; ipureintro; exact Hok
    ipureintro; exact Hwm
  imodintro
  iframe HR
  isplitl [Hst Hcu]; · iunfold applyThreadQ; iframe Hst Hcu
  isplitl [Hrt Hp]
  · iunfold ciRaftTerm; iframe Hrt; iunfold rsA; ileft; isplitr; · ipureintro; rfl
    rw [← hrs]; iexact Hp
  ipureintro; rw [← Heq]; exact Hrk

/-- **Pre-`SetRaftTerm` boot-window reads (`bootMetaAtRT0`) quantified over any `γ.cur` share `q`**:
works for both plain `applyThread` (`q = 1/2`) and split `applyThreadQ γ (1/4) s`. -/
def bootMetaAtRT0Q (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) : IProp GF :=
  iprop(⌜b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗
    □ ∀ (q : Qp) (s : ApplyState), ⌜bootWinSt γ s⌝ -∗
      isMetaBackendRL (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl) (⊤ \ ↑applyN) (pureMeta γ.m0)
        iprop(iprop(metaSlot γB P bl ∗ ciRaftTerm γ.ci (W64 0)) ∗ applyThreadQ γ q s)
        (fun x => iprop(⌜x = γ.ph.rk0⌝)))

instance bootMetaAtRT0Q_persistent (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) : Persistent (bootMetaAtRT0Q (GF := GF) γ γB P bl b) := by
  unfold bootMetaAtRT0Q; infer_instance

theorem bootMetaAtRT0Q_be (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b b' : GoInterface) :
    bootMetaAtRT0Q (GF := GF) γ γB P bl b ⊢ ⌜b' = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ -∗ bootMetaAtRT0Q γ γB P bl b' := by
  iintro #H %Hb
  iunfold bootMetaAtRT0Q at H
  icases H with ⟨%Hb0, #H⟩
  subst Hb0 Hb
  iunfold bootMetaAtRT0Q
  isplitr; · ipureintro; rfl
  iexact H

/-- `bootMetaAtRT0Q` specializes to plain `bootMetaAtRT0` at `q = 1/2`. -/
theorem bootMetaAtRT0Q_to_plain (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) :
    bootMetaAtRT0Q (GF := GF) γ γB P bl b ⊢ bootMetaAtRT0 γ γB P bl b := by
  iintro #H
  iunfold bootMetaAtRT0Q at H
  icases H with ⟨%Hb, #H⟩
  iunfold bootMetaAtRT0
  isplitr; · ipureintro; exact Hb
  iintro !> %s %hs
  ihave #H1 := H $$ %(1 : Qp).half %s %hs
  iExactEq H1; rfl

/-- `bootstrapBackend.metaRT0.law` quantified over any `q` (`bootMetaAtRT0Q`). -/
abbrev bootstrapBackend.metaRT0Q.law : Prop :=
  ∀ (γA : ApplyNames) (Rw : TRow GF) (Lk : TLink GF),
    inv applyN (consInv (GF := GF) γA Rw Lk) ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (γB : backend.BNames) (P : backend.BParams),
        ⌜ciKeys P ∧ γA.ph.hkc = γB.hkc ∧ γA.ph.rs = γA.ci.rs⌝ -∗
        ∀ (W Pk : IProp GF) (b : Loc) (Pr : GMap GoString backend.BktData → IProp GF),
          backend.isBackend γB P W Pk b Pr -∗
          bootMetaAtRT0Q γA γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

/-- `bootstrapBackend.metaRT0Q.law` proved from the exact same 7 real backend specs as `metaRT0_real`. -/
theorem bootstrapBackend.metaRT0Q_real
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.metaRT0Q.law (GF := GF) := by
  intro γA Rw Lk
  iintro ⟨#Hinv, #Hepkg⟩
  iintro !> %γB %P %Hp %W %Pk %b %Pr #Hb
  obtain ⟨hci, hhkc, hrs⟩ := Hp
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootMetaAtRT0Q
  isplitr; · ipureintro; rfl
  iintro !> %q %s %hs
  iunfold isMetaBackendRL
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #b⟩
  isplitr; · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT γB P W Pk Pr b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  iunfold metaReadTxR
  iintro !> %Φ' !> ⟨⟨Hsl, Hrt0⟩, Hthr⟩ HΦ'
  iunfold metaSlot at Hsl
  icases Hsl with ⟨Hrd, Ho⟩
  iapply wp_fupd
  wp_apply (hRL γB P W Pk Pr b rt rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  icases rtHeldN_fkRd γB P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  ihave %HhR := fkRd_hkRdV γB P rv $$ Hfk
  imod (rt_curQ (Rw := Rw) γA q γB P rv.1 s hhkc hrs (rtHeldN γB P b rtx nm rv)
      (fun d => rtHeldN_hkc γB P b rtx rv d) Lk) $$ Hinv Hthr Hrt0 Hh with ⟨Hthr, Hrt0, Hh, %Hrk⟩
  have hrk : metaRaftTermOf rv.1 = γA.ph.rk0 := by rw [← hkRk_hkData hci]; exact Hrk
  have hv : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes =
      dget rv.1 go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes :=
    HhR _ _ (ciKeys_hk_rt hci) (BParams.ok_of_not_okKey (by decide))
  iapply HΦ'
  iexists iprop(iprop(mvcc.rtTok γB P b rtx nm rv rdOpen ∗ ciRaftTerm γA.ci (W64 0)) ∗
    applyThreadQ γA q s)
  isplitl [Hh Ho Hrt0 Hthr]
  · iunfold mvcc.rtTok; iframe Hh Ho Hrt0 Hthr
  isplitr
  · ihave #HL := bootLendQ (Lk := Lk) γA q s hs $$ Hinv
    iapply metaReader_gate $$ HL
    iunfold metaReader
    isplitr
    · repeat imodintro
      iapply rt_metaView hUR hID hName hSafe γA γB P hci hhkc W Pk Pr b rt rtx rv rdOpen _ Prod.fst
        (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) (ciRaftTerm γA.ci (W64 0))
        $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · repeat imodintro
      iapply rt_metaView hUR hID hName hSafe γA γB P hci hhkc W Pk Pr b rt rtx rv rdOpen _ Prod.snd
        (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) (ciRaftTerm γA.ci (W64 0))
        $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  isplitr
  · repeat imodintro
    iapply svRangeSpec_frame
    iapply svRangeSpec_frame
    iapply rt_svRangeP hUR hID hName hSafe γB P hci W Pk b rt rtx rv rdOpen Pr $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  isplitr
  · repeat imodintro
    iapply metaRangeSpecR_frame
    rw [← hrk]
    iapply rt_metaRangeR hUR hID hName hSafe γB P hci W Pk Pr b rt rtx rv rdOpen rv.1
      (ciRaftTerm γA.ci (W64 0)) hv $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · iintro !> %Φ'' !> !> ⟨⟨Ht, Hrt0⟩, Hthr⟩ HΦ''
    iunfold mvcc.rtTok at Ht
    icases Ht with ⟨Hh, Ho⟩
    ihave Hh := rtHeld_intro γB P b rtx rv $$ Hh
    wp_apply (hRU γB P W Pk Pr b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
    iapply HΦ''
    iunfold metaSlot
    iframe Hrd Ho Hrt0 Hthr

/-- Mask-generalized `ci_swap_bootR` at any mask `E` with `↑applyN ⊆ E`. -/
theorem ci_swap_bootR_E (E : CoPset) (hE : (↑applyN : CoPset) ⊆ E)
    (γ : ApplyNames) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (Φ : IProp GF) (x : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hp' : s'.p = π'.m0.1) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ TRow.triv Lk) ⊢ bootTok γ -∗ ghostVar γ.mt (1 : Qp).half x -∗
      applyThread γ s -∗ ghostVar π'.mt (1 : Qp).half π'.m0.1 -∗
      dghostVar π'.wr (DFrac.own 1) false -∗ lsOwn π' -∗ token γc -∗ monoListIdxOwn γ.fut j (π', γc) -∗
      (applyThread (γ.withPh π') s' -∗ applyRegd (γ.withPh π') -∗ futStash π' -∗ bootTok γ -∗ Φ) -∗
      |={E, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci (W64 0) ={∅, E}=∗ Φ) := by
  iintro #Hinv Htok Hx Hst Hm1 Hwr' Hls' Htc #Hjdx HΦ
  iapply ci_swap_auG_E E hE (Lk := Lk) true γ s s' π' j γc Φ hk' hps' hok hle (fun _ => hp') $$ Hinv [] Hst Hm1 Hwr' Hls' Htc Hjdx
    [Htok Hx] [] [HΦ]
  · iintro !>; itrivial
  · simp only [↓reduceIte]
    iframe Htok
    iexists x
    iexact Hx
  · simp only [↓reduceIte]; itrivial
  simp only [↓reduceIte]
  iexact HΦ

/-- (I-L, I-S) The live swap uses the old half recovered on retirement. Inside SetBackend,
open the incoming commit payload for its unwritten flag and close it with the new quarter.
The link moves in the same update and returns X for the caller's restore. -/
theorem wp_ci_swapLive_au (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (Lk : TLink GF) (X : IProp GF)
    (P_in P_out : IProp GF) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootEnded γ ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗
        (lsOwn π' -∗ consLk γ Lk s ==∗ consLk (γ.withPh π') Lk s' ∗ X) ∗ P_in ∗
        (P_in -∗ |NC={⊤ \ ↑ciN, E_swap}=>
          applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
          (ghostVar γ.cur (1 : Qp).half.half π' ={E_swap, ⊤ \ ↑ciN}=∗ P_out))) -∗
      (applyThreadQ (γ.withPh π') (1 : Qp).half.half s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗
        X ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ P_out -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, #Hend, Hown, Hrt, Hmt, Hls, Htc, #Hidx, Hlink, Hpin, Hswap⟩ HΦ
  iapply (hSBNC ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hlink Hmt Hls Htc Hpin Hswap]
  · iframe Hpkg Hci Hown Hrt
  iintro Hnc
  imod Hswap $$ Hpin Hnc with ⟨Hnc, Hst, Hwr', Hclose⟩
  imod (ci_swap_auG_E E_swap hE_swap false γ s s' π' j γc
      iprop(|={E_swap, ⊤ \ ↑ciN}=> ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())
      hk' hps' hok hle (fun h => absurd h (by decide)) Lk X)
    $$ Hinv [] Hst Hmt Hwr' Hls Htc Hidx [] [Hlink] [HΦ Hclose] with ⟨%k0, Hk, Hkback⟩
  · iintro !>; itrivial
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hend
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hlink
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hst' #Hreg' Hfs' HX
    icases (applyThread_splitQ (γ.withPh π') s').1 $$ Hst' with ⟨HstQ, HcurQ⟩
    imod Hclose $$ HcurQ with Hpout
    imodintro
    iintro Hown Hrt
    iapply HΦ
    iframe HstQ Hreg' Hfs' HX Hown Hrt Hpout
  imodintro
  iframe Hnc
  iexists k0
  iframe Hk
  iintro Hk0
  imod Hkback $$ Hk0 with Hres
  imod Hres with Hres
  imodintro; iexact Hres

/-- **`bootBackendRowsRX` at split `applyThreadQ γA q` and `bootMetaAtRT0Q`** (selected restart row only;
plain `bootBackendRowsRX` stays unchanged at `applyThread`). -/
def bootBackendRowsRXQ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Hp : IProp GF)
    (Lk : TLink GF := TLink.triv) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (srvCIP cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA TRow.triv Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ (∃ k : w64, applyThreadQ γA q ⟨k, γA.m0.1, W64 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗
      ciLoadSup cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "#HbootM" ∷ bootMetaAt γA d.γB d.P d.be bk.be' ∗
    "#HbootRT0" ∷ bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ Hp ∗
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir'))

/-- **`bootBackendRowsRAtX` at split `applyThreadQ γA q` and `bootMetaAtRT0Q`** (selected restart row
after `SetRaftTerm`; plain `bootBackendRowsRAtX` stays unchanged at `applyThread`). -/
def bootBackendRowsRAtXQ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF)
    (Lk : TLink GF := TLink.triv) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (srvCIP cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA TRow.triv Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ (∃ k : w64, applyThreadQ γA q ⟨k, γA.m0.1, W64 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗
      ciLoadSup cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci t ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "#HbootM" ∷ bootMetaAt γA d.γB d.P d.be bk.be' ∗
    "#HbootRT0" ∷ bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ Hp ∗
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir'))

/-- `skip_doneR` at any fraction `q` of `γ.cur` (agreement only: the thread's share is only compared
with the invariant's, through `consInv_openQ`; `γ.cur` is never updated). `skip_doneR` is its instance
at `q = 1/2` (`skip_doneR_of_Q`). -/
theorem skip_doneRQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (i : w64)
    (hp : s.pending = false) (_hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (Lk : TLink GF)
    (R : IProp GF) (hL : lkStep γ Lk R s { s with p := i }) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ (□ Rw.IR s.eff s.p -∗ □ Rw.IR s.eff i) -∗ R -∗
      applyThreadQ γ q s ={⊤}=∗ applyThreadQ γ q { s with p := i } := by
  iintro #Hinv Hrow HR Hst
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  ihave #Hir' := Hrow $$ Hir
  icases Hrel with %Hok
  imod ghostVar_update_halves { s with p := i } $$ Hst Hs with ⟨Hst, Hs⟩
  imod hL $$ [$HR $HL] with HL
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ s with p := i }) mi w (Int.le_refl _) s.eff i ⟨rfl, rfl⟩
    iframe Hci Hr Hir'
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    refine ⟨Hmk, Hk0, Hw0, ?_⟩
    unfold stOk at Hok ⊢
    dsimp only
    omega
  imodintro
  iunfold applyThreadQ
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- `skip_doneR` is `skip_doneRQ` at `q = 1/2` (`applyThreadQ_half` is `rfl`): no caller of the plain
form changes. -/
theorem skip_doneR_of_Q {Rw : TRow GF} (γ : ApplyNames) (s : ApplyState) (i : w64)
    (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (Lk : TLink GF)
    (R : IProp GF) (hL : lkStep γ Lk R s { s with p := i }) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ (□ Rw.IR s.eff s.p -∗ □ Rw.IR s.eff i) -∗ R -∗
      applyThread γ s ={⊤}=∗ applyThread γ { s with p := i } :=
  skip_doneRQ γ (1 : Qp).half s i hp hi hlt Lk R hL

/-- `hook_set_auR` at any fraction `q` of `γ.cur` (agreement only, through `consInv_openQ`). -/
theorem hook_set_auRQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (i : w64) (Φ : IProp GF)
    (hpend : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (Lk : TLink GF := TLink.triv)
    (R : IProp GF)
    (hL : R ∗ consLk γ Lk s ⊢ |==> (R ∗ consLk γ Lk { s with k := i, pending := true })) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThreadQ γ q s -∗ token γ.pend -∗ R -∗
      (applyThreadQ γ q { s with k := i, pending := true } -∗ R -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst Htok HR HΦ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hpend]
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves { s with k := i, pending := true } $$ Hst Hs with ⟨Hst, Hs⟩
  imod hL $$ [$HR $HL] with ⟨HR, HL⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Htok Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ s with k := i, pending := true }) mi w (ciEff_le_of_lt γ s.k i (by have := Hok.2; omega)) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe Hk Hs Hm Hw
    iunfold flightInv
    dsimp only
    iframe Htok
    unfold stOk ciEff at Hok
    ipureintro
    refine ⟨fun _ => ?_, fun h => ?_, Hw0, hi, ?_, hlt⟩
    · by_cases hk : s.k = W64 0
      · have := Hk0 hk; subst this; simp only [hk, ↓reduceIte] at Hok; omega
      · have := Hmk hk; simp only [hk, ↓reduceIte] at Hok; omega
    · exfalso; subst hi; rw [h] at hlt; simp at hlt
    · split at Hok <;> omega
  imodintro
  iapply HΦ $$ [Hcu Hst] HR
  iunfold applyThreadQ
  iframe Hcu
  iexact Hst

/-- `hook_set_auR` is `hook_set_auRQ` at `q = 1/2`. -/
theorem hook_set_auR_of_Q {Rw : TRow GF} (γ : ApplyNames) (s : ApplyState) (i : w64) (Φ : IProp GF)
    (hpend : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (Lk : TLink GF := TLink.triv)
    (R : IProp GF)
    (hL : R ∗ consLk γ Lk s ⊢ |==> (R ∗ consLk γ Lk { s with k := i, pending := true })) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThread γ s -∗ token γ.pend -∗ R -∗
      (applyThread γ { s with k := i, pending := true } -∗ R -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) :=
  hook_set_auRQ γ (1 : Qp).half s i Φ hpend hi hlt Lk R hL

/-- `writes_doneR` at any fraction `q` of `γ.cur` (agreement only, through `consInv_openQ`). -/
theorem writes_doneRQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (hp : s.pending = true)
    (Lk : TLink GF) (R R' : IProp GF)
    (hL : R ∗ consLk γ Lk s ⊢ |==> (R' ∗ consLk γ Lk { k := s.k, p := s.k, eff := s.k, pending := false })) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ □ Rw.IR s.k s.k -∗ R -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ R' := by
  iintro #Hinv #Hir' HR Hst
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with ⟨Htok, %Hkp, %Hep, %Hlt⟩
  imod ghostVar_update_halves { k := s.k, p := s.k, eff := s.k, pending := false } $$ Hst Hs
    with ⟨Hst, Hs⟩
  imod hL $$ [$HR $HL] with ⟨HR', HL⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ k := s.k, p := s.k, eff := s.k, pending := false }) mi w (Int.le_refl _) s.k s.k ⟨rfl, rfl⟩
    iframe Hci Hr Hir'
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    have hk0 : s.k ≠ W64 0 := by intro h; rw [h] at Hlt; simp at Hlt
    refine ⟨Hmk, Hk0, Hw0, ?_⟩
    unfold stOk ciEff
    simp only [hk0, ↓reduceIte]
    omega
  imodintro
  iframe Htok HR'
  iunfold applyThreadQ
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- `writes_doneR` is `writes_doneRQ` at `q = 1/2`. -/
theorem writes_doneR_of_Q {Rw : TRow GF} (γ : ApplyNames) (s : ApplyState) (hp : s.pending = true)
    (Lk : TLink GF) (R R' : IProp GF)
    (hL : R ∗ consLk γ Lk s ⊢ |==> (R' ∗ consLk γ Lk { k := s.k, p := s.k, eff := s.k, pending := false })) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ □ Rw.IR s.k s.k -∗ R -∗ applyThread γ s ={⊤}=∗
      applyThread γ { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ R' :=
  writes_doneRQ γ (1 : Qp).half s hp Lk R R' hL

/-- `ci_advance_au` at any fraction `q` of `γ.cur` (agreement only, through `consInv_openQ`). -/
theorem ci_advance_auQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (i : w64) (hp : s.pending = false)
    (hle : uint.Z i ≤ uint.Z s.p) (hlt : uint.Z (ciEff γ s.k) < uint.Z i) (Φ : IProp GF)
    (Lk : TLink GF := TLink.triv)
    (hL : lkStep γ Lk iprop(True) s { s with k := i } := by exact lkStep_triv _ _ _ _) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThreadQ γ q s -∗ (applyThreadQ γ q { s with k := i } -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  iintro #Hinv Hst HΦ
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with %Hok
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists s.k
  iframe Hk
  iintro Hk
  imod Hmask with -
  imod ghostVar_update_halves { s with k := i } $$ Hst Hs with ⟨Hst, Hs⟩
  have hmi : uint.Z mi ≤ uint.Z (ciEff γ s.k) := by
    unfold ciEff
    by_cases hk : s.k = W64 0
    · have := Hk0 hk; subst this; simp [hk]
    · have := Hmk hk; simp only [hk, ↓reduceIte]; exact this
  have hi0 : i ≠ W64 0 := by intro h; rw [h] at hlt; simp at hlt
  ihave Ht0 : (iprop(True) : IProp GF) $$ []
  · itrivial
  imod hL $$ [$Ht0 $HL] with HL
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s ({ s with k := i }) mi w (ciEff_le_of_lt γ s.k i hlt) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir
    isplitl [HL]
    · iexact HL
    ileft
    iunfold consInvAt
    iframe Hfzt
    iframe
    iunfold flightInv
    dsimp only
    (try rw [hp])
    ipureintro
    refine ⟨fun _ => by omega, fun h => absurd h hi0, Hw0, ?_⟩
    unfold stOk at Hok ⊢
    unfold ciEff
    simp only [hi0, ↓reduceIte]
    omega
  imodintro
  iapply HΦ
  iunfold applyThreadQ
  iframe Hcu
  (try rw [hp])
  iexact Hst

/-- `ci_advance_au` is `ci_advance_auQ` at `q = 1/2`. -/
theorem ci_advance_au_of_Q {Rw : TRow GF} (γ : ApplyNames) (s : ApplyState) (i : w64) (hp : s.pending = false)
    (hle : uint.Z i ≤ uint.Z s.p) (hlt : uint.Z (ciEff γ s.k) < uint.Z i) (Φ : IProp GF)
    (Lk : TLink GF := TLink.triv)
    (hL : lkStep γ Lk iprop(True) s { s with k := i } := by exact lkStep_triv _ _ _ _) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThread γ s -∗ (applyThread γ { s with k := i } -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) :=
  ci_advance_auQ γ (1 : Qp).half s i hp hle hlt Φ Lk hL

/-- `wp_ci_hookSet` at any fraction `q` of `γ.cur` (through `hook_set_auRQ`). -/
theorem wp_ci_hookSetQ {Rw : TRow GF} [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions] (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64)
    (hp : st.pending = false) (hi : i = st.p + 1) (hlt : uint.Z st.p < uint.Z i)
    (Lk : TLink GF) (R : IProp GF)
    (hL : R ∗ consLk γ Lk st ⊢ |==> (R ∗ consLk γ Lk { st with k := i, pending := true })) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ q st ∗ token γ.pend ∗
      ciRaftTerm γ.ci rt ∗ (⌜i = W64 0⌝ ∨ □ P i t rt) ∗ R) -∗
      (applyThreadQ γ q { st with k := i, pending := true } -∗ ciRaftTerm γ.ci rt -∗ R -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Htok, Hrt, #HP, HR⟩ HΦ
  iapply (hS ci γ.ci P i t rt) $$ [Hrt] [HΦ Hst Htok HR]
  · iframe Hpkg Hci Hrt HP
  iapply hook_set_auRQ γ q st i _ hp hi hlt Lk R hL $$ Hinv Hst Htok HR
  iintro Hst HR Hrt
  iapply HΦ $$ Hst Hrt HR

/-- `wp_ci_advance` at any fraction `q` of `γ.cur` (through `ci_advance_auQ`). -/
theorem wp_ci_advanceQ {Rw : TRow GF} [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions] (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64)
    (hp : st.pending = false) (hle : uint.Z i ≤ uint.Z st.p) (hlt : uint.Z (ciEff γ st.k) < uint.Z i)
    (Lk : TLink GF := TLink.triv)
    (hL : lkStep γ Lk iprop(True) st { st with k := i } := by exact lkStep_triv _ _ _ _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ q st ∗ ciRaftTerm γ.ci rt ∗
      (⌜i = W64 0⌝ ∨ □ P i t rt)) -∗
      (applyThreadQ γ q { st with k := i } -∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hrt, #HP⟩ HΦ
  iapply (hS ci γ.ci P i t rt) $$ [Hrt] [HΦ Hst]
  · iframe Hpkg Hci Hrt HP
  iapply ci_advance_auQ γ q st i hp hle hlt _ Lk hL $$ Hinv Hst
  iintro Hst
  iapply HΦ $$ Hst

/-- `skip_doneR` at `applyThreadOpt γ qo` (`skip_doneRQ` at `qo.getD (1/2)`). -/
theorem skip_doneROpt {Rw : TRow GF} (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) (i : w64)
    (hp : s.pending = false) (_hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (Lk : TLink GF)
    (R : IProp GF) (hL : lkStep γ Lk R s { s with p := i }) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ (□ Rw.IR s.eff s.p -∗ □ Rw.IR s.eff i) -∗ R -∗
      applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } := by
  simp only [applyThreadOpt_eq_Q]
  exact skip_doneRQ γ (qo.getD (1 : Qp).half) s i hp _hi hlt Lk R hL

/-- `writes_doneR` at `applyThreadOpt γ qo` (`writes_doneRQ` at `qo.getD (1/2)`). -/
theorem writes_doneROpt {Rw : TRow GF} (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) (hp : s.pending = true)
    (Lk : TLink GF) (R R' : IProp GF)
    (hL : R ∗ consLk γ Lk s ⊢ |==> (R' ∗ consLk γ Lk { k := s.k, p := s.k, eff := s.k, pending := false })) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ □ Rw.IR s.k s.k -∗ R -∗ applyThreadOpt γ qo s ={⊤}=∗
      applyThreadOpt γ qo { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ R' := by
  simp only [applyThreadOpt_eq_Q]
  exact writes_doneRQ γ (qo.getD (1 : Qp).half) s hp Lk R R' hL

/-- `hook_set_auR` at `applyThreadOpt γ qo` (`hook_set_auRQ` at `qo.getD (1/2)`). -/
theorem hook_set_auROpt {Rw : TRow GF} (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) (i : w64) (Φ : IProp GF)
    (hpend : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (Lk : TLink GF := TLink.triv)
    (R : IProp GF)
    (hL : R ∗ consLk γ Lk s ⊢ |==> (R ∗ consLk γ Lk { s with k := i, pending := true })) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThreadOpt γ qo s -∗ token γ.pend -∗ R -∗
      (applyThreadOpt γ qo { s with k := i, pending := true } -∗ R -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  simp only [applyThreadOpt_eq_Q]
  exact hook_set_auRQ γ (qo.getD (1 : Qp).half) s i Φ hpend hi hlt Lk R hL

/-- `ci_advance_au` at `applyThreadOpt γ qo` (`ci_advance_auQ` at `qo.getD (1/2)`). -/
theorem ci_advance_auOpt {Rw : TRow GF} (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) (i : w64) (hp : s.pending = false)
    (hle : uint.Z i ≤ uint.Z s.p) (hlt : uint.Z (ciEff γ s.k) < uint.Z i) (Φ : IProp GF)
    (Lk : TLink GF := TLink.triv)
    (hL : lkStep γ Lk iprop(True) s { s with k := i } := by exact lkStep_triv _ _ _ _) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ applyThreadOpt γ qo s -∗ (applyThreadOpt γ qo { s with k := i } -∗ Φ) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k0 : w64, ciIdx γ.ci k0 ∗ (ciIdx γ.ci i ={∅, ⊤ \ ↑ciN}=∗ Φ) := by
  simp only [applyThreadOpt_eq_Q]
  exact ci_advance_auQ γ (qo.getD (1 : Qp).half) s i hp hle hlt Φ Lk hL

/-- `wp_ci_get` at `applyThreadOpt γ qo` (`wp_ci_getQ` at `qo.getD (1/2)`). -/
theorem wp_ci_getOpt {Rw : TRow GF} (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (qo : Option Qp) (ci : Loc) (b : GoInterface) (rt : w64)
    (st : ApplyState) (hp : st.pending = false) (Lk : TLink GF := TLink.triv)
    (hM : lkMoveK γ Lk iprop(True) := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt)) -∗
      (applyThreadOpt γ qo (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  simp only [applyThreadOpt_eq_Q]
  exact wp_ci_getQ hC P γ (qo.getD (1 : Qp).half) ci b rt st hp Lk hM

/-- `wp_ci_hookSet` at `applyThreadOpt γ qo` (`wp_ci_hookSetQ` at `qo.getD (1/2)`). -/
theorem wp_ci_hookSetOpt {Rw : TRow GF} [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions] (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (qo : Option Qp) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64)
    (hp : st.pending = false) (hi : i = st.p + 1) (hlt : uint.Z st.p < uint.Z i)
    (Lk : TLink GF) (R : IProp GF)
    (hL : R ∗ consLk γ Lk st ⊢ |==> (R ∗ consLk γ Lk { st with k := i, pending := true })) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadOpt γ qo st ∗ token γ.pend ∗
      ciRaftTerm γ.ci rt ∗ (⌜i = W64 0⌝ ∨ □ P i t rt) ∗ R) -∗
      (applyThreadOpt γ qo { st with k := i, pending := true } -∗ ciRaftTerm γ.ci rt -∗ R -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  simp only [applyThreadOpt_eq_Q]
  exact wp_ci_hookSetQ hS P (qo.getD (1 : Qp).half) γ ci st i t rt hp hi hlt Lk R hL

/-- `wp_ci_advance` at `applyThreadOpt γ qo` (`wp_ci_advanceQ` at `qo.getD (1/2)`). -/
theorem wp_ci_advanceOpt {Rw : TRow GF} [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions] (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (qo : Option Qp) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64)
    (hp : st.pending = false) (hle : uint.Z i ≤ uint.Z st.p) (hlt : uint.Z (ciEff γ st.k) < uint.Z i)
    (Lk : TLink GF := TLink.triv)
    (hL : lkStep γ Lk iprop(True) st { st with k := i } := by exact lkStep_triv _ _ _ _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadOpt γ qo st ∗ ciRaftTerm γ.ci rt ∗
      (⌜i = W64 0⌝ ∨ □ P i t rt)) -∗
      (applyThreadOpt γ qo { st with k := i } -∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  simp only [applyThreadOpt_eq_Q]
  exact wp_ci_advanceQ hS P (qo.getD (1 : Qp).half) γ ci st i t rt hp hle hlt Lk hL

/-- `wp_ci_unsafeGet` at any fraction `q` of `γ.cur` (through `ci_get_auQ`). -/
theorem wp_ci_unsafeGetQ {Rw : TRow GF} [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions] (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (rt : w64)
    (st : ApplyState) (hp : st.pending = false)
    -- (D67 lead 8; the scratch's `wp_ci_unsafeGet3c`) the batch lock holder's lent read at the names' mode, of the
    -- backend `b` is at
    (blr rtx : Loc) (nm : backend.DBNames) (rv : backend.RView)
    (hb : γ.rd = true → b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #blr)
    (Lk : TLink GF := TLink.triv)
    (hM : lkMoveK γ Lk iprop(True) := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ q st ∗ applyBackend γ ci b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) ∗
      token γ.pend ∗ rdHeld γ γ.ph.bn γ.ph.bP blr rtx nm rv) -∗
      (applyThreadQ γ q (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗ token γ.pend ∗
        rdHeld γ γ.ph.bn γ.ph.bP blr rtx nm rv -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Hrt, #HP0, Htok, Hrd⟩ HΦ
  iunfold applyBackend at Hbe
  icases Hbe with ⟨Hown, Hmb⟩
  iunfold applyMeta at Hmb
  icases Hmb with ⟨%γB, %Pb, %bl, %Hn, Hat⟩
  iunfold applyMetaAt at Hat
  icases Hat with ⟨%Hb, Hslot, #Hmb⟩
  -- the same names (4a's pins) and, in the mode that reads, the same location (`b`'s)
  obtain ⟨hn1, hn2, hγB, hPb⟩ := Hn
  subst hγB hPb
  have hbl : γ.rd = true → blr = bl := fun hr =>
    go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 ((hb hr).symm.trans Hb)).2
  rw [rdHeld_congr γ γ.ph.bn γ.ph.bP blr bl rtx nm rv hbl] at *
  ihave #HmbR := Hmb $$ %rtx %nm %rv
  iapply (ci_unsafe_held hU ci γ.ci P b rt (⊤ \ ↑applyN) (bootView γ) (metaSlot γ.ph.bn γ.ph.bP bl)
      (metaBL γ γ.ph.bn γ.ph.bP bl rtx nm rv)) $$ [Hown Hrt Htok Hslot Hrd] [HΦ Hst]
  · iframe Hpkg Hci Hown HmbR Hrt
    iunfold metaBL
    iframe Htok Hslot Hrd
  ihave HM : (iprop(True) : IProp GF) $$ []
  · itrivial
  iapply ci_get_auQ P γ q ci b rt st hp
    (fun v => iprop(metaBL γ γ.ph.bn γ.ph.bP bl rtx nm rv -∗ Φ v)) Lk iprop(True) hM $$ Hinv HP0 Hst HM
  iintro Hst - Hown Hrt HBL
  iunfold metaBL at HBL
  icases HBL with ⟨Htok, Hslot, Hrd⟩
  iapply HΦ
  iframe Hst Hrt Htok Hrd
  iunfold applyBackend
  iframe Hown
  iunfold applyMeta
  iexists γ.ph.bn, γ.ph.bP, bl
  isplitr
  · ipureintro; exact ⟨hn1, hn2, rfl, rfl⟩
  iunfold applyMetaAt
  isplitr
  · ipureintro; exact Hb
  iframe Hslot Hmb

/-- `wp_ci_unsafeGetQ` with what the post-lock hook is lent (`hookRd`): the lent read, or nothing at a non-zero index
(the call then reads no backend). -/
theorem wp_ci_unsafeGetHook {Rw : TRow GF} [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions] (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (rt : w64)
    (st : ApplyState) (hp : st.pending = false)
    (blr rtx : Loc) (nm : backend.DBNames) (rv : backend.RView) (nz : Bool) (hb : hookRdOk γ st b blr nz)
    (Lk : TLink GF := TLink.triv)
    (hM : lkMoveK γ Lk iprop(True) := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ q st ∗ applyBackend γ ci b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) ∗
      token γ.pend ∗ hookRd γ nz blr rtx nm rv) -∗
      (applyThreadQ γ q (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗ token γ.pend ∗
        hookRd γ nz blr rtx nm rv -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeConsistentIndex"))
        (Val #())) {{ Φ }} := by
  cases nz
  · rw [hookRd_false]
    exact wp_ci_unsafeGetQ hU P q γ ci b rt st hp blr rtx nm rv (hb.2 rfl) Lk hM
  rw [hookRd_true]
  have hk : st.k ≠ W64 0 := hb.1 rfl
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Hrt, -, Htok, -⟩ HΦ
  iunfold applyBackend at Hbe
  icases Hbe with ⟨Hown, Hmb⟩
  iapply (hU ci γ.ci P b rt (⊤ \ ↑applyN) (bootView γ) iprop(True) iprop(True)) $$ [Hown Hrt] [HΦ Hst Htok Hmb]
  · iframe Hpkg Hci Hown Hrt
  iapply ci_read_auQ (Lk := Lk) γ q st _ $$ Hinv Hst
  iintro Hst
  simp only [stLoaded, ciEff, hk, ↓reduceIte]
  iintro Hown Hrt
  iapply HΦ
  iframe Hst Hrt Htok
  iunfold applyBackend
  iframe Hown Hmb

/-- `wp_ci_unsafeGet` at `applyThreadOpt γ qo` (`wp_ci_unsafeGetQ` at `qo.getD (1/2)`). -/
theorem wp_ci_unsafeGetOpt {Rw : TRow GF} [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions] (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (qo : Option Qp) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (rt : w64)
    (st : ApplyState) (hp : st.pending = false)
    -- (D67 lead 8; the scratch's `wp_ci_unsafeGet3c`) the batch lock holder's lent read at the names' mode, of the
    -- backend `b` is at
    (blr rtx : Loc) (nm : backend.DBNames) (rv : backend.RView)
    (hb : γ.rd = true → b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #blr)
    (Lk : TLink GF := TLink.triv)
    (hM : lkMoveK γ Lk iprop(True) := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) ∗
      token γ.pend ∗ rdHeld γ γ.ph.bn γ.ph.bP blr rtx nm rv) -∗
      (applyThreadOpt γ qo (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗ token γ.pend ∗
        rdHeld γ γ.ph.bn γ.ph.bP blr rtx nm rv -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeConsistentIndex"))
        (Val #())) {{ Φ }} := by
  simp only [applyThreadOpt_eq_Q]
  exact wp_ci_unsafeGetQ hU P (qo.getD (1 : Qp).half) γ ci b rt st hp blr rtx nm rv hb Lk hM

/-- **`bootBackendRows` at split `applyThreadQ γA q`** (selected first-start row; plain `bootBackendRows`
stays unchanged at `applyThread`, and `bootBackendRowsQ ... (1/2)` coincides with it). -/
def bootBackendRowsQ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Hp : IProp GF := backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (srvCIP cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA Rw Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ applyThreadQ γA q ⟨γA.m0.1, γA.m0.1, W64 0, false⟩ ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ Hp ∗
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir'))

end coreQ

end EtcdGrove
end Perennial
