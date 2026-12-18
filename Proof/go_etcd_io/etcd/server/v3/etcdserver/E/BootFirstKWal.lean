/- Lean-first (no Rocq counterpart).

# The crash-mode first start's WAL segments, steps 5-8 (hNS H7, R7; 2026-12-09)

(`notes/n3/h7-composition-plan.md` §2, rows 5-8; §2.1.) Helpers for `bootstrap.wp_proofFirstK` over the keep slot
before the backend's move (phase `.first false false false`):
* `srvKeepFirst_accF`: the slot opened at that phase (`notCrashed`), its WAL row and data row out at the row's WAL `h`
  (the key's `γw`, `γc`, `γo` being `kp`'s), and a closing wand taking both rows back at any `blank`;
* step 5 (`bootstrap.go:76`, `wal.Exist(cfg.WALDir())`): `bootFirstK_existAU`, `Exist`'s crash-aware update read off the
  row (code's half of `γw` at `(i, o)`; the update commits unchanged), and `bootFirstK_step5`, the call.

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepCreateEnd
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section accF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, steps 5-9) **The slot opened before the backend's move** (`.first false false false`, code's phase half
agreeing): the row's WAL `h` (over `kp`'s area, in the data directory's WAL directory), its WAL row and data row at the
key's names (`kp`'s, by `hkr`), later; the wand closes the slot with both rows at any `blank`. -/
theorem srvKeepFirst_accF (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (E : CoPset) (hE : ↑srvKeepN ⊆ E) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={E, E \ ↑srvKeepN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗
      ∃ (h : WalH GF) (blank : Bool), ⌜h.toWalA = kp.h.toWalA ∧ h.dir = srvWalDirOf dd⌝ ∗
        ▷ walNoSaveR h blank false kp.γw ∗ ▷ dataKeepF h dd blank false kp.γc kp.γo kp.γoq kp.γk kp.γdr ∗
        (∀ blank' : Bool, ▷ walNoSaveR h blank' false kp.γw -∗ ▷ dataKeepF h dd blank' false kp.γc kp.γo kp.γoq kp.γk kp.γdr -∗
          |={E \ ↑srvKeepN, E}=> True) := by
  iintro #Hinv Hph Hnc
  imod srvKeepInv_acc γ id dd γd RaftState.init Kb Kbc kr γph γt hG.goose_localGS E hE $$ Hinv Hnc
    with ⟨Hnc, Hb, Hcl⟩
  iunfold srvKeepBody at Hb
  icases Hb with ⟨Hlc, Hb⟩
  unfold srvKeepPh
  imod later_exists_except0 $$ Hb with ⟨%ph, >Hph', Hat⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hph Hph' with %Heq
  subst Heq
  simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  icases Hat with ⟨-, Hat⟩
  imod later_exists_except0 $$ Hat with ⟨%h, Hat⟩
  imod later_exists_except0 $$ Hat with ⟨%blank, >%Hp, Hwk, Hrow, >%Hties, Hdk, Hrs, Hrest⟩
  have hkp : ∀ ph, kr ph kp := hkr kp (srvKPayEq_refl kp)
  have hha : kp.h.toWalA = h.toWalA := Hp.2.2.2.2.2 kp _ (hkp (.first false false false))
  imod later_exists_except0 $$ Hrow with ⟨%γw', Hrow⟩
  icases Hrow with ⟨>%Hγw', Hrow⟩
  have hw' : kp.γw = γw' := Hγw' kp _ (hkp (.first false false false))
  imod later_exists_except0 $$ Hdk with ⟨%γc1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γo1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γoq1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γk1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γdr1, Hdk⟩
  icases Hdk with ⟨>%Hγc1, Hdk⟩
  have hc1 : kp.γc = γc1 := (Hγc1 kp _ (hkp (.first false false false))).1
  have ho1 : kp.γo = γo1 := (Hγc1 kp _ (hkp (.first false false false))).2.1
  have hk1 : kp.γk = γk1 := (Hγc1 kp _ (hkp (.first false false false))).2.2.2.1
  have hoq1 : kp.γoq = γoq1 := (Hγc1 kp _ (hkp (.first false false false))).2.2.1
  have hdr1 : kp.γdr = γdr1 := (Hγc1 kp _ (hkp (.first false false false))).2.2.2.2
  subst hw' hc1 ho1 hoq1 hk1 hdr1
  imodintro
  iframe Hnc Hph
  iexists h, blank
  isplitr
  · ipureintro; exact ⟨hha.symm, Hp.1⟩
  iframe Hrow Hdk
  iintro %blank' Hrow Hdk
  iapply Hcl
  inext
  iunfold srvKeepBody
  unfold srvKeepPh
  iframe Hlc
  iexists SrvKeepPh.first false false false
  iframe Hph'
  simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  isplitr
  · ipureintro; simp
  iexists h, blank'
  isplitr
  · ipureintro; exact Hp
  iframe Hwk
  isplitl [Hrow]
  · iexists kp.γw
    isplitr
    · ipureintro; exact Hγw'
    iexact Hrow
  isplitr
  · ipureintro; exact Hties
  isplitl [Hdk]
  · iexists kp.γc, kp.γo, kp.γoq, kp.γk, kp.γdr
    isplitr
    · ipureintro; exact Hγc1
    iexact Hdk
  iframe Hrs Hrest

end accF

section step5
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, step 5) **`Exist`'s crash-aware update from the slot**: the WAL directory's state read off the row's own
arm at code's `(i, o)` (code's half of `γw`), committed unchanged; the commit gives back code's halves and `o`. At the
row's WAL area `a` (`kp`'s). -/
theorem bootFirstK_existAU (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (a : WalA GF) (hka : kp.h.toWalA = a) (i : Nat) (o : Option WalDur) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o' : Option WalDur, WalFs.walDirIsI a.dir i o' }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDirIsI a.dir i o', COMM (notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
            (⌜o' = o⌝ ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗
              ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o))) }>)) := by
  iintro #Hinv Hph Hw Hnc
  iauintro
  unfold atomic_acc
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp hkr WalFs.walAuMask srvKeepN_sub_walAuMask
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  obtain ⟨hha, -⟩ := hh
  have hha' : h.toWalA = a := hha.trans hka
  obtain ⟨ah, injh, wh, γhh, mdh, γhhh⟩ := h
  simp only at hha'
  subst hha'
  iunfold walNoSaveR at Hrow
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  icases Hrow with ⟨Hdd, Hrow⟩
  icases Hrow with (Hown | Hlent)
  rotate_left
  · icases Hlent with ⟨-, Hlent⟩
    imod later_exists_except0 $$ Hlent with ⟨%γl, Hlent⟩
    imod later_exists_except0 $$ Hlent with ⟨%γs, Hlent⟩
    icases Hlent with ⟨-, >Hw1⟩
    iexfalso
    icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
    cases Heq
  imod later_exists_except0 $$ Hown with ⟨%i1, Hown⟩
  imod later_exists_except0 $$ Hown with ⟨%o1, Hown⟩
  icases Hown with ⟨Hf, >Hw1⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
  cases Heq
  iunfold walNoSaveF0I at Hf
  icases Hf with ⟨>Hd, Hfacts⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists o
  iframe Hd
  isplit
  · iintro Hd
    imod Hclose with -
    imod Hcl $$ %blank [Hdd Hfacts Hd Hw1] Hdk with -
    · inext
      iunfold walNoSaveR
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      iframe Hdd
      ileft
      iexists i, o
      iframe Hw1
      iunfold walNoSaveF0I
      iframe Hd Hfacts
    imodintro
    iframe Hph Hw Hnc
  · iintro Hd
    imod Hclose with -
    imod Hcl $$ %blank [Hdd Hfacts Hd Hw1] Hdk with -
    · inext
      iunfold walNoSaveR
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      iframe Hdd
      ileft
      iexists i, o
      iframe Hw1
      iunfold walNoSaveF0I
      iframe Hd Hfacts
    imodintro
    iframe Hph Hw Hnc
    ipureintro; rfl
instance walCleanI_timeless' (Wg : WalFs.WalGS GF) (dir : GoString) (i : Nat) :
    Timeless (WalFs.walCleanI (W := Wg) dir i) := by
  unfold WalFs.walCleanI; infer_instance

/-- (hNS H7, step 6, plan §2 row 6) **The WAL row's clean token, copied for `Unsaved`** (`cl := true`, N1): at code's
state `own i (some d)` (what step 5's `Exist` read, `b = true`: case (B)), the row's `walNoSaveF0I` holds the
incarnation's clean token `walCleanI a.dir i` (persistent; `o = some d` refutes its `o = none` arm) and `d`'s blank
shape (`walNoSaveD d`: empty history, nothing cut or purged), the slot closed unchanged. With them `wal.Unsaved.spec`'s
N1 post answers `(true, nil)` unless the file system failed on the WAL directory. -/
theorem bootFirstK_cleanCopy (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (a : WalA GF) (hka : kp.h.toWalA = a) (i : Nat) (d : WalDur) (E : CoPset) (hE : ↑srvKeepN ⊆ E) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.own i (some d)) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.own i (some d)) ∗ ⌜walNoSaveD d⌝ ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walCleanI a.dir i) := by
  iintro #Hinv Hph Hw Hnc
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp hkr E hE
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  obtain ⟨hha, -⟩ := hh
  have hha' : h.toWalA = a := hha.trans hka
  obtain ⟨ah, injh, wh, γhh, mdh, γhhh⟩ := h
  simp only at hha'
  subst hha'
  iunfold walNoSaveR at Hrow
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  icases Hrow with ⟨Hdd, Hrow⟩
  icases Hrow with (Hown | Hlent)
  rotate_left
  · icases Hlent with ⟨-, Hlent⟩
    imod later_exists_except0 $$ Hlent with ⟨%γl, Hlent⟩
    imod later_exists_except0 $$ Hlent with ⟨%γs, Hlent⟩
    icases Hlent with ⟨-, >Hw1⟩
    iexfalso
    icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
    cases Heq
  imod later_exists_except0 $$ Hown with ⟨%i1, Hown⟩
  imod later_exists_except0 $$ Hown with ⟨%o1, Hown⟩
  icases Hown with ⟨Hf, >Hw1⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
  cases Heq
  iunfold walNoSaveF0I at Hf
  icases Hf with ⟨Hd, >%hD, >Hcln, Hrest⟩
  icases Hcln with (%hn | #Hcln)
  · cases hn
  imod Hcl $$ %blank [Hdd Hd Hw1 Hrest] Hdk with -
  · inext
    iunfold walNoSaveR
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    iframe Hdd
    ileft
    iexists i, some d
    iframe Hw1
    iunfold walNoSaveF0I
    iframe Hd Hcln Hrest
    ipureintro; exact hD
  imodintro
  iframe Hnc Hph Hw Hcln
  ipureintro; exact hD d rfl

end step5

section step8
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hNS H7, step 8, plan §2.1 row 8 "Errors") **The lend cancelled at a slot open** (`Discard`'s error returns, before
`AU₁` or after it without `AU₂`): code's half of `γw` at the lend `γl`, its half of the token, its half of the lend's
state ghost `γs` at `(i, o)` and its copy of the lend's invariant (at any WAL handle `hL` of `kp`'s area); the row back
at its own arm at `(i, o)` (`blank = false`: the lent arm's), code's half of `γw` at `.own i o`. The data row is closed
unchanged. -/
theorem srvKeepFirst_unlend (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (hL : WalH GF) (hLa : hL.toWalA = kp.h.toWalA) (γl γs : GName) (i : Nat) (o : Option WalDur)
    (E : CoPset) (hE : ↑srvKeepN ⊆ E) (hE' : ↑walLentN ⊆ E \ ↑srvKeepN) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.lent γl) -∗ dghostVar γl (DFrac.own (1 : Qp).half) () -∗
      ghostVar γs (1 : Qp).half (i, o) -∗ inv walLentN (walLentI hL γl γs) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o) := by
  iintro #Hinv Hph Hw Ht Hs #Hlinv Hnc
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp hkr E hE
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  obtain ⟨hha, -⟩ := hh
  rw [walLentI_toWalA (hLa.trans hha.symm)]
  iunfold walNoSaveR at Hrow
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  icases Hrow with ⟨Hdd, Hrow⟩
  icases Hrow with (Hown | Hlent)
  · imod later_exists_except0 $$ Hown with ⟨%i1, Hown⟩
    imod later_exists_except0 $$ Hown with ⟨%o1, Hown⟩
    icases Hown with ⟨-, >Hw1⟩
    iexfalso
    icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
    cases Heq
  icases Hlent with ⟨>%hb, Hlent⟩
  subst hb
  imod later_exists_except0 $$ Hlent with ⟨%γl', Hlent⟩
  imod later_exists_except0 $$ Hlent with ⟨%γs', Hlent⟩
  icases Hlent with ⟨HF, >Hw1⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
  cases Heq
  iunfold walLentF at HF
  icases HF with ⟨>Ht1, -⟩
  imod walLent_cancel2 h γl γs (E \ ↑srvKeepN) hE' $$ Hlinv Ht1 Ht with Hc
  ihave ⟨Hci, -, -⟩ := walLentC_agree h γs i o $$ Hc Hs
  ihave Hf := walLentCI_F0I h i o $$ Hci
  imod ghostVar_update_halves (GF := GF) (WalRowSt.own i o) kp.γw _ _ $$ Hw1 Hw with ⟨Hw1, Hw2⟩
  imod Hcl $$ %false [Hdd Hf Hw1] Hdk with -
  · inext
    iunfold walNoSaveR
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    iframe Hdd
    ileft
    iexists i, o
    iframe Hf Hw1
  imodintro
  iframe Hnc Hph Hw2

end step8

end EtcdGrove
end Perennial
