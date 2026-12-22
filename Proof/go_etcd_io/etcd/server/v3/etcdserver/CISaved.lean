/- Lean-first (no Rocq counterpart).
I-L, I-B. **Boot cursor sealing, `ciSaved`, max-bound replay mirror `rnMirrorA0`, and real setter/load
proofs** (Slice B cut 1, #92 7693096177):
* `bootCursor`, `bootSeal`, `begin_cursor`, `boot_mark`, `freeze_cursor`, `finish_cursor`: boot-thread-owned
  monotone cursor sealing boot-time opened indices at `boot_end` with zero change to `bootRest` or `consInv`
  (both in the type reach of `bootstrap.wp_proof*`).
* `ciSaved g cl γ`: `srvCIP cl γ.reg γ.dn` paired with `((rt = 0 ∧ monoNatLbOwn g (uint.nat k)) ∨ srvRtCert cl k rt)`,
  leaving `srvCIP` untouched.
* `raise_saved`, `wp_boot_setRaftTerm`, `wp_ready_set`: real `consistentIndex.SetRaftTerm.spec` proofs for
  restart boot (`0 → σ.hs.Term'` from `walR.rows.law`'s `srvRtCert`) and apply-loop batches (normal, snapshot,
  mismatched-term, and unchanged-index replay batches).
* `rnMirrorA0`, `rnMirrorA0_seed`, `rnMirrorA0_next`, `rnMirrorA0_triple`: term mirror covering
  `max n γ.a0.length`, handling unloaded restart reads even inside the replay window (`A.length < γ.a0.length`).
* `ciLoadSup_get_saved`, `wp_ci_get_unloaded_saved`: real `wp_ci_get` for an unloaded restart backend at
  `ciSaved` without modifying `ciLoadSup`.
* `wp_ci_hookSet_saved`, `wp_ci_advance_saved`, `savedServer`, `savedHook`, `wp_postlock_saved`: real
  `SetConsistentIndex` and `getTxPostLockInsideApplyHook` proofs at `ciSaved` and `srvCITriple`.

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunResL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootOpenLaw
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getTxPostLockInsideApplyHook
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentApplyingIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__UnsafeConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetRaftTerm

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.raft.v3

section cursor
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Boot-thread-owned cursor tracking the last opened backend index during bootstrap.
Avoids modifying `bootRest` / `consInv` (in the type reach of `bootstrap.wp_proof*`). -/
def bootCursor (g : GName) (k : w64) : IProp GF :=
  monoNatAuthOwn g 1 (uint.nat k)

/-- I-L. Persistent seal obtained by freezing `bootCursor` at `boot_end`: every index marked
during boot is at most `opened`. -/
def bootSeal (g : GName) (opened : w64) : IProp GF :=
  iprop(□ (∀ k : w64, monoNatLbOwn g (uint.nat k) -∗ ⌜uint.Z k ≤ uint.Z opened⌝))

instance bootSeal_persistent (g : GName) (opened : w64) : Persistent (bootSeal (GF := GF) g opened) := by
  unfold bootSeal; infer_instance

theorem begin_cursor_lb : ⊢ |==> ∃ g : GName, bootCursor (GF := GF) g (W64 0) ∗ monoNatLbOwn g 0 := by
  imod mono_nat_own_alloc (GF := GF) (uint.nat (W64 0)) with ⟨%g, H, #Hlb⟩
  imodintro
  iexists g
  iunfold bootCursor
  iframe H
  iExactEq Hlb; rfl

theorem begin_cursor : ⊢ |==> ∃ g : GName, bootCursor (GF := GF) g (W64 0) := by
  imod begin_cursor_lb (GF := GF) with ⟨%g, H, -⟩
  imodintro
  iexists g
  iexact H

theorem boot_mark (g : GName) (old k : w64) (h : uint.Z old ≤ uint.Z k) :
    bootCursor (GF := GF) g old ⊢ |==>
      (bootCursor g k ∗ monoNatLbOwn g (uint.nat k)) := by
  iunfold bootCursor
  iintro H
  imod mono_nat_own_update (uint.nat k) (by word) $$ H with ⟨H, #Hlb⟩
  imodintro
  iframe H Hlb

open Iris.OFE Iris.ORA in
theorem freeze_cursor (g : GName) (opened : w64) :
    bootCursor (GF := GF) g opened ⊢ |==> bootSeal g opened := by
  iintro H
  iunfold bootCursor at H
  iunfold monoNatAuthOwn at H
  imod own_update g _ _ (MonoNat.auth_persist (MaxNat.ofNat (uint.nat opened)) (DFrac.own 1)) $$ H with #Hs
  imodintro
  iunfold bootSeal
  iintro !> %k Hlb
  iunfold monoNatLbOwn at Hlb
  icombine Hs Hlb gives %hv
  have h : uint.nat k ≤ uint.nat opened := (MonoNat.both_dfrac_valid _ _ _).mp hv |>.2
  ipureintro; word

theorem finish_cursor (γ : ApplyNames) (Lk : TLink GF) (g : GName) :
    inv applyN (consInv γ TRow.triv Lk) ⊢ bootTok γ -∗ bootCursor g γ.m0.1 ={⊤}=∗
      bootEnded γ ∗ bootSeal g γ.m0.1 := by
  iintro #Hinv Htok Hcur
  imod boot_end (Rw := TRow.triv) γ Lk $$ Hinv Htok with #Hend
  imod freeze_cursor g γ.m0.1 $$ Hcur with #Hseal
  imodintro
  iframe Hend Hseal

/-- I-L. Certified consistent-index predicate at boot cursor `g` and registry/done names `(greg, gdn)`:
`srvCIP` together with cursor lower bound at `rt = 0` or `srvRtCert` at nonzero `rt`. Leaves `srvCIP` untouched. -/
def ciSavedAt (g : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) : IProp GF :=
  iprop(srvCIP cl greg gdn k tm rt ∗
    ((⌜rt = W64 0⌝ ∗ monoNatLbOwn g (uint.nat k)) ∨ srvRtCert cl k rt))

instance ciSavedAt_persistent (g : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) :
    Persistent (ciSavedAt (GF := GF) g cl greg gdn k tm rt) := by
  unfold ciSavedAt; infer_instance

/-- I-L. Certified consistent-index predicate at boot cursor `g` and `ApplyNames` `γ`. -/
def ciSaved (g : GName) (cl : Cluster) (γ : ApplyNames) (k tm rt : w64) : IProp GF :=
  ciSavedAt g cl γ.reg γ.dn k tm rt

instance ciSaved_persistent (g : GName) (cl : Cluster) (γ : ApplyNames) (k tm rt : w64) :
    Persistent (ciSaved (GF := GF) g cl γ k tm rt) := by
  unfold ciSaved; infer_instance

theorem ciSaved_eq_at (g : GName) (cl : Cluster) (γ : ApplyNames) :
    ciSaved (GF := GF) g cl γ = ciSavedAt g cl γ.reg γ.dn := rfl

theorem ciSaved_withPh (g : GName) (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) :
    ciSaved (GF := GF) g cl (γ.withPh π) = ciSaved g cl γ := rfl

/-- First load or snapshot replacement during boot, using exactly the index of the opened backend. -/
theorem mark_opened (γ : ApplyNames) (Lk : TLink GF) (cl : Cluster) (g : GName)
    (old : w64) (hle : uint.Z old ≤ uint.Z γ.m0.1) :
    inv applyN (consInv γ TRow.triv Lk) ⊢ bootTok γ -∗ curOwn γ -∗ bootCursor g old -∗
    (⌜γ.m0.1 = W64 0⌝ ∨ srvCIPair cl γ.m0.1 γ.m0.2) ={⊤}=∗
      bootTok γ ∗ curOwn γ ∗ bootCursor g γ.m0.1 ∗
      (⌜γ.m0.1 = W64 0⌝ ∨ □ ciSaved g cl γ γ.m0.1 γ.m0.2 (W64 0)) := by
  iintro #Hinv Htok Hcu Hcur Hpr
  imod boot_mint (Rw := TRow.triv) γ Lk $$ Hinv Htok Hcu with ⟨Htok, Hcu, #Hbi⟩
  imod boot_mark g old γ.m0.1 hle $$ Hcur with ⟨Hcur, #Hlb⟩
  imodintro
  iframe Htok Hcu Hcur
  icases Hpr with (%h | #Hp)
  · ileft; ipureintro; exact h
  iright; imodintro
  iunfold ciSaved
  iunfold ciSavedAt
  isplitr
  · iunfold srvCIP; iframe Hp; iright; iexact Hbi
  ileft; iframe Hlb; ipureintro; rfl

/-- Quarter-share (`q`) twin of `mark_opened` using `boot_mintQ`. -/
theorem mark_openedQ (γ : ApplyNames) (q : Qp) (Lk : TLink GF) (cl : Cluster) (g : GName)
    (old : w64) (hle : uint.Z old ≤ uint.Z γ.m0.1) :
    inv applyN (consInv γ TRow.triv Lk) ⊢ bootTok γ -∗ ghostVar γ.cur q γ.ph -∗ bootCursor g old -∗
    (⌜γ.m0.1 = W64 0⌝ ∨ srvCIPair cl γ.m0.1 γ.m0.2) ={⊤}=∗
      bootTok γ ∗ ghostVar γ.cur q γ.ph ∗ bootCursor g γ.m0.1 ∗
      (⌜γ.m0.1 = W64 0⌝ ∨ □ ciSaved g cl γ γ.m0.1 γ.m0.2 (W64 0)) := by
  iintro #Hinv Htok Hcu Hcur Hpr
  imod boot_mintQ (Rw := TRow.triv) γ q Lk $$ Hinv Htok Hcu with ⟨Htok, Hcu, #Hbi⟩
  imod boot_mark g old γ.m0.1 hle $$ Hcur with ⟨Hcur, #Hlb⟩
  imodintro
  iframe Htok Hcu Hcur
  icases Hpr with (%h | #Hp)
  · ileft; ipureintro; exact h
  iright; imodintro
  iunfold ciSaved
  iunfold ciSavedAt
  isplitr
  · iunfold srvCIP; iframe Hp; iright; iexact Hbi
  ileft; iframe Hlb; ipureintro; rfl

theorem next_entry_saved (g : GName) (cl : Cluster) (γ : ApplyNames) (i t rt : w64) :
    srvCITriple (GF := GF) cl i t rt ⊢ ciSaved g cl γ i t rt := by
  unfold srvCITriple ciSaved ciSavedAt srvCIP
  iintro ⟨Hp, %hn, Hr⟩
  isplitl [Hp]
  · iframe Hp; ileft; ipureintro; exact hn
  iright; iexact Hr

/-- Monotonicity of `ciSaved` across `SetRaftTerm`: covers `r ≤ old`, `0 = old < r` (via the boot seal),
and `0 < old < r` (via `committedAtTerm_mono_term`). -/
theorem raise_saved (g : GName) (cl : Cluster) (γ : ApplyNames) (old r : w64) :
    (⌜uint.Z r ≤ uint.Z old⌝ ∨ ∃ c : w64, committedAtTerm cl srvClusterN r c ∗
        □ (⌜old = W64 0⌝ -∗ ∀ k : w64, monoNatLbOwn g (uint.nat k) -∗ ⌜uint.Z k ≤ uint.Z c⌝)) ⊢
      □ (∀ (k t : w64), ciSaved (GF := GF) g cl γ k t old -∗ ciSaved g cl γ k t (rtMax old r)) := by
  iintro #H !> %k %t Hsaved
  unfold rtMax; split
  · next hl =>
    icases H with (%hle | ⟨%c, #Hc, #Hcap⟩)
    · exfalso; omega
    have hr : r ≠ W64 0 := by word
    iunfold ciSaved at Hsaved
    iunfold ciSavedAt at Hsaved
    icases Hsaved with ⟨Hci, Hr⟩
    iunfold srvCIP at Hci
    icases Hci with ⟨Hpair, Hboot⟩
    iunfold ciSaved
    iunfold ciSavedAt
    isplitl [Hpair]
    · iunfold srvCIP; iframe Hpair; ileft; ipureintro; exact hr
    iright
    icases Hr with (⟨%hz, Hlb⟩ | Hr)
    · icases Hboot with (%hn | Hb)
      · exact False.elim (hn hz)
      ihave %hkc := Hcap $$ %hz %k Hlb
      iunfold srvRtCert; iexists c; iframe Hc; ipureintro; exact hkc
    iunfold srvRtCert at Hr
    icases Hr with ⟨%j, #Hj, %hle⟩
    ihave #Hnew := committedAtTerm_mono_term cl srvClusterN old r j c (by omega) $$ Hj Hc
    iunfold srvRtCert; iexists j; iframe Hnew; ipureintro; exact hle
  · iexact Hsaved

/-- I-L, I-W. Restart boot `be.ci.SetRaftTerm(σ.hs.Term')` at `0 → rt` using `walR.rows.law`'s
`srvRtCert cl opened rt` and the boot seal `bootSeal g opened`. -/
theorem wp_boot_setRaftTerm (g : GName) (hR : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γ : ApplyNames) (ci : Loc) (opened rt : w64) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSaved g cl γ) ∗ ciRaftTerm γ.ci (W64 0) ∗
      srvRtCert cl opened rt ∗ bootSeal g opened) -∗
      ▷ (ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetRaftTerm"))
        (Val #rt)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, Hrt, #Hcert, #Hseal⟩ HΦ
  iapply (hR ci γ.ci (ciSaved g cl γ) (W64 0) rt) $$ [Hrt] [HΦ]
  · iframe Hpkg Hci Hrt
    iapply raise_saved g cl γ (W64 0) rt
    iunfold srvRtCert at Hcert
    icases Hcert with ⟨%c, #Hc, %hle⟩
    iright; iexists c; iframe Hc
    iintro !> - %k Hlb
    iunfold bootSeal at Hseal
    ihave %hk := Hseal $$ %k Hlb
    ipureintro; omega
  inext
  iintro Hrt
  iapply HΦ
  iExactEq Hrt
  congr 1; unfold rtMax; split <;> word

/-- I-L. Apply-loop `s.consistIndex.SetRaftTerm(r)` for entry, replay (unchanged-index), and snapshot
batches: consumes `rnRtOk γn r n` and `bootSeal g opened` with `opened ≤ γn.a0.length`. -/
theorem wp_ready_set (g : GName) (hR : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (γn : RNNames GF) (γ : ApplyNames) (ci : Loc) (rt r : w64) (n : Nat)
    (opened : w64) (ha0 : uint.Z opened ≤ (γn.a0.length : Int)) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSaved g γn.node.cl γ) ∗ ciRaftTerm γ.ci rt ∗ rnRtOk γn r n ∗
      bootSeal g opened) -∗
      ▷ (ciRaftTerm γ.ci (rtMax rt r) -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetRaftTerm"))
        (Val #r)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, Hrt, #Hready, #Hseal⟩ HΦ
  iapply (hR ci γ.ci (ciSaved g γn.node.cl γ) rt r) $$ [Hrt] HΦ
  iframe Hpkg Hci Hrt
  iapply raise_saved g γn.node.cl γ rt r
  iunfold rnRtOk at Hready
  icases Hready with ⟨-, (⟨%hz, -⟩ | ⟨%c, #Hc, -, %ha, -⟩)⟩
  · ileft; ipureintro; word
  iright; iexists c; iframe Hc
  iintro !> - %k Hbi
  iunfold bootSeal at Hseal
  ihave %hk := Hseal $$ %k Hbi
  ipureintro; omega

/-! ### Max-bound mirror covering unloaded replay (`rnMirrorA0`) -/

/-- I-L. Strengthened term mirror covering `max n γ.a0.length` (not just `n`), with positivity
of `rt` whenever `0 < max n γ.a0.length`.
Ensures an unloaded restart backend (`st.k = 0`, `0 < γA.m0.1 ≤ γ.a0.length`) can supply
`srvRtCert` even inside the replay window (`n < γ.a0.length`), without modifying `ciLoadSup`. -/
def rnMirrorA0 (γ : RNNames GF) (rt : w64) (n : Nat) : IProp GF :=
  iprop(⌜uint.Z γ.t0 ≤ uint.Z rt⌝ ∗
    ⌜0 < max n γ.a0.length → rt ≠ W64 0⌝ ∗
    (⌜rt = W64 0 ∧ max n γ.a0.length = 0⌝ ∨
      ∃ c : w64, committedAtTerm γ.node.cl srvClusterN rt c ∗
        ⌜(max n γ.a0.length : Int) ≤ uint.Z c⌝))

instance rnMirrorA0_persistent (γ : RNNames GF) (rt : w64) (n : Nat) :
    Persistent (rnMirrorA0 (GF := GF) γ rt n) := by
  unfold rnMirrorA0; infer_instance

/-- Forget the `γ.a0.length` bound to recover `RunResL.rnMirror`. -/
theorem rnMirrorA0_to_rnMirror (γ : RNNames GF) (rt : w64) (n : Nat) :
    rnMirrorA0 (GF := GF) γ rt n ⊢ rnMirror γ rt n := by
  unfold rnMirrorA0 rnMirror
  iintro ⟨%ht, -, (%hz | ⟨%c, #Hc, %hle⟩)⟩
  · isplitr; · ipureintro; exact ht
    ileft; ipureintro; exact ⟨hz.1, by omega⟩
  · isplitr; · ipureintro; exact ht
    iright; iexists c; iframe Hc; ipureintro; omega

/-- Seed `rnMirrorA0` before the Ready loop from `rnLoopTok`, positivity of `γ.t0` when
`0 < max A.length γ.a0.length` (vacuous on fresh start `A = [] ∧ γ.a0 = []`; from `walR.rows.law`
on restart), and the boot receipt covering `γ.a0.length` (`walR.rows.law`'s `srvRtCert` on restart). -/
theorem rnMirrorA0_seed (γ : RNNames GF) (A : List EntryModel)
    (hpos : 0 < max A.length γ.a0.length → γ.t0 ≠ W64 0) :
    rnLoopTok γ A ∗
      (⌜γ.a0.length = 0⌝ ∨ ∃ c : w64, committedAtTerm γ.node.cl srvClusterN γ.t0 c ∗
        ⌜(γ.a0.length : Int) ≤ uint.Z c⌝) ⊢
      rnLoopTok γ A ∗ rnMirrorA0 γ γ.t0 A.length := by
  iintro ⟨Hloop, #Hboot⟩
  icases rnMirror_seed γ A $$ Hloop with ⟨Hloop, #Hmir⟩
  iframe Hloop
  iunfold rnMirror at Hmir
  icases Hmir with ⟨%ht0, (%hz | ⟨%c1, #Hc1, %h1⟩)⟩
  · icases Hboot with (%ha0 | ⟨%c2, #Hc2, %h2⟩)
    · iunfold rnMirrorA0
      isplitr; · ipureintro; exact ht0
      isplitr; · ipureintro; exact hpos
      ileft; ipureintro; exact ⟨hz.1, by omega⟩
    · iunfold rnMirrorA0
      isplitr; · ipureintro; exact ht0
      isplitr; · ipureintro; exact hpos
      iright; iexists c2; iframe Hc2
      ipureintro; rw [hz.2]; omega
  · icases Hboot with (%ha0 | ⟨%c2, #Hc2, %h2⟩)
    · iunfold rnMirrorA0
      isplitr; · ipureintro; exact ht0
      isplitr; · ipureintro; exact hpos
      iright; iexists c1; iframe Hc1
      ipureintro; rw [ha0]; omega
    · iunfold rnMirrorA0
      isplitr; · ipureintro; exact ht0
      isplitr; · ipureintro; exact hpos
      iright
      rcases Int.le_total (uint.Z c1) (uint.Z c2) with hle | hle
      · iexists c2; iframe Hc2; ipureintro; omega
      · iexists c1; iframe Hc1; ipureintro; omega

/-- Step `rnMirrorA0` across any Ready batch (normal, snapshot, replay, or mismatched-term).
Preserves coverage of both `n` and `γ.a0.length` via `rnRtOk_cover` and `rnRtOk`'s `a0` receipt. -/
theorem rnMirrorA0_next (γ : RNNames GF) (old rt : w64) (m n : Nat) :
    rnMirrorA0 γ old m ∗ rnRtOk γ rt n ⊢
      rnMirrorA0 γ (rtMax old rt) n ∗ ⌜0 < max n γ.a0.length → rtMax old rt ≠ W64 0⌝ := by
  iintro ⟨#Hprev, #Hjob⟩
  iunfold rnMirrorA0 at Hprev
  icases Hprev with ⟨%ho, %hprevNz, #Hprev⟩
  ihave #Hnow := Hjob
  iunfold rnRtOk at Hnow
  icases Hnow with ⟨%hz, #Hnow⟩
  have hf : uint.Z γ.t0 ≤ uint.Z (rtMax old rt) := by unfold rtMax; split <;> omega
  have hr : uint.Z rt ≤ uint.Z (rtMax old rt) := by unfold rtMax; split <;> omega
  have hnz : 0 < max n γ.a0.length → rtMax old rt ≠ W64 0 := by
    intro hpos hzero
    have hold0 : old = W64 0 := by
      unfold rtMax at hzero; split at hzero
      · exfalso; word
      · exact hzero
    have hrt0 : rt = W64 0 := by
      unfold rtMax at hzero; split at hzero
      · exact hzero
      · next h => rw [hold0] at h; word
    have ht0z : γ.t0 = W64 0 := by rw [hold0] at ho; word
    have hn0 : n = 0 := (hz hrt0).resolve_right (fun h => h ht0z)
    have ha0pos : 0 < γ.a0.length := by omega
    exact hprevNz (by omega) hold0
  isplitr
  · iunfold rnMirrorA0
    isplitr; · ipureintro; exact hf
    isplitr; · ipureintro; exact hnz
    by_cases hzero : rtMax old rt = W64 0
    · ileft; ipureintro
      exact ⟨hzero, Nat.eq_zero_of_not_pos (fun h => hnz h hzero)⟩
    ihave #Hterm : iprop(∃ d : w64, committedAtTerm γ.node.cl srvClusterN (rtMax old rt) d) $$ []
    · unfold rtMax
      split
      · icases Hnow with (⟨%he, -⟩ | ⟨%c, #Hc, -⟩)
        · exfalso; word
        iexists c; iexact Hc
      · icases Hprev with (%he | ⟨%c, #Hc, -⟩)
        · exfalso; apply hzero; unfold rtMax; split <;> first | contradiction | exact he.1
        iexists c; iexact Hc
    icases Hterm with ⟨%d, #Hd⟩
    ihave #Hc1 : iprop(∃ c1 : w64, committedAtTerm γ.node.cl srvClusterN (rtMax old rt) c1 ∗
        ⌜(n : Int) ≤ uint.Z c1⌝) $$ []
    · by_cases hn : 0 < n
      · iapply rnRtOk_cover γ rt (rtMax old rt) d n hn hf hr $$ [$Hjob $Hd]
      iexists d; iframe Hd; ipureintro
      have : n = 0 := by omega
      rw [this]; word
    ihave #Hc2 : iprop(∃ c2 : w64, committedAtTerm γ.node.cl srvClusterN (rtMax old rt) c2 ∗
        ⌜(γ.a0.length : Int) ≤ uint.Z c2⌝) $$ []
    · unfold rtMax
      split
      · icases Hnow with (⟨%he, -⟩ | ⟨%c, #Hc, -, %ha, -⟩)
        · exfalso; word
        iexists c; iframe Hc; ipureintro; exact ha
      · icases Hprev with (%he | ⟨%c, #Hc, %hca⟩)
        · exfalso; apply hzero; unfold rtMax; split <;> first | contradiction | exact he.1
        iexists c; iframe Hc; ipureintro; omega
    icases Hc1 with ⟨%c1, #H1, %h1⟩
    icases Hc2 with ⟨%c2, #H2, %h2⟩
    iright
    rcases Int.le_total (uint.Z c1) (uint.Z c2) with hle | hle
    · iexists c2; iframe H2; ipureintro; omega
    · iexists c1; iframe H1; ipureintro; omega
  · ipureintro; exact hnz

/-- Derive `srvCITriple` for any committed pair within `max n γ.a0.length` from `rnMirrorA0`. -/
theorem rnMirrorA0_triple (γ : RNNames GF) (rt : w64) (n : Nat) (k tm : w64)
    (hk : uint.Z k ≤ (max n γ.a0.length : Int)) :
    rnMirrorA0 γ rt n ∗ srvCIPair γ.node.cl k tm ⊢ srvCITriple γ.node.cl k tm rt := by
  iintro ⟨#Hmir, #Hp⟩
  ihave #Hp0 := Hp
  iunfold srvCIPair at Hp0
  icases Hp0 with ⟨%l, %e, -, %hi⟩
  have hpos : 0 < max n γ.a0.length := by have := hi.1; word
  iunfold rnMirrorA0 at Hmir
  icases Hmir with ⟨-, %hnz, (%hz | ⟨%c, #Hc, %hca⟩)⟩
  · exfalso; omega
  iunfold srvCITriple
  iframe Hp
  isplitr; · ipureintro; exact hnz hpos
  iunfold srvRtCert
  iexists c; iframe Hc; ipureintro; omega

/-! ### Unloaded restart load (`ciLoadSup` untouched) and real setters at `ciSaved` -/

/-- I-L. Unloaded restart load supply at `ciSaved` without modifying `ciLoadSup`:
covers the replay window (`A.length < γ.a0.length`) because `rnMirrorA0` bounds `max n γ.a0.length`. -/
theorem ciLoadSup_get_saved (g : GName) (γn : RNNames GF) (γ : ApplyNames) (st : ApplyState)
    (rt : w64) (n : Nat) (hle : st.k = W64 0 → γ.m0.1 ≠ W64 0 → uint.Z γ.m0.1 ≤ (γn.a0.length : Int)) :
    ciLoadSup γn.node.cl γ st ∗ rnMirrorA0 γn rt n ⊢
      ⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ ciSaved g γn.node.cl γ γ.m0.1 γ.m0.2 rt := by
  iintro ⟨#Hsup, #Hmir⟩
  iunfold ciLoadSup at Hsup
  icases Hsup with (%hl | ⟨#Hp, #Hb⟩)
  · ileft; ipureintro; exact stLoaded_self_k0 γ st hl
  by_cases h0 : st.k = W64 0 → γ.m0.1 = W64 0
  · ileft; ipureintro; exact h0
  have hst0 : st.k = W64 0 ∧ γ.m0.1 ≠ W64 0 := by
    by_cases hk : st.k = W64 0
    · exact ⟨hk, fun hz => h0 (fun _ => hz)⟩
    · exact False.elim (h0 (fun h => absurd h hk))
  have hmle := hle hst0.1 hst0.2
  have hpos : 0 < max n γn.a0.length := by have := hst0.2; word
  ihave #Htrip := rnMirrorA0_triple γn rt n γ.m0.1 γ.m0.2 (by omega) $$ [$Hmir $Hp]
  iright; imodintro
  iapply next_entry_saved g γn.node.cl γ γ.m0.1 γ.m0.2 rt
  iexact Htrip

/-- I-L. Real `wp_ci_get` for an unloaded restart backend inside or outside the replay window,
at `isCI ci γ.ci (ciSaved g γn.node.cl γ)`, using untouched `ciLoadSup` and `rnMirrorA0`. -/
theorem wp_ci_get_unloaded_saved (g : GName)
    (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (γn : RNNames GF) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (rt : w64) (st : ApplyState)
    (n : Nat) (hp : st.pending = false)
    (hle : st.k = W64 0 → γ.m0.1 ≠ W64 0 → uint.Z γ.m0.1 ≤ (γn.a0.length : Int))
    (Lk : TLink GF) (hM : lkMoveK γ Lk iprop(True)) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSaved g γn.node.cl γ) ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      applyThread γ st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗
      ciLoadSup γn.node.cl γ st ∗ rnMirrorA0 γn rt n) -∗
      (applyThread γ (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Hrt, #Hsup, #Hmir⟩ HΦ
  iapply (wp_ci_get (Rw := TRow.triv) hC (ciSaved g γn.node.cl γ) γ ci b rt st hp Lk hM)
    $$ [Hst Hbe Hrt] HΦ
  iframe Hpkg Hci Hinv Hst Hbe Hrt
  iapply (ciLoadSup_get_saved g γn γ st rt n hle)
  iframe Hsup Hmir

/-- I-L. Real `wp_ci_hookSet` at `ciSaved`, fed by `rnMirrorA0`. -/
theorem wp_ci_hookSet_saved (g : GName)
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (γn : RNNames GF) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64) (n : Nat)
    (hp : st.pending = false) (hi : i = st.p + 1) (hlt : uint.Z st.p < uint.Z i)
    (hk : uint.Z i ≤ (max n γn.a0.length : Int))
    (Lk : TLink GF) (R : IProp GF)
    (hstep : R ∗ consLk γ Lk st ⊢ |==> (R ∗ consLk γ Lk { st with k := i, pending := true })) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSaved g γn.node.cl γ) ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      applyThread γ st ∗ token γ.pend ∗ ciRaftTerm γ.ci rt ∗
      rnMirrorA0 γn rt n ∗ srvCIPair γn.node.cl i t ∗ R) -∗
      (applyThread γ { st with k := i, pending := true } -∗ ciRaftTerm γ.ci rt -∗ R -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Htok, Hrt, #Hmir, #Hp, HR⟩ HΦ
  ihave #Htrip := rnMirrorA0_triple γn rt n i t hk $$ [$Hmir $Hp]
  iapply (wp_ci_hookSet (Rw := TRow.triv) hS (ciSaved g γn.node.cl γ) γ ci st i t rt hp hi hlt Lk R hstep)
    $$ [Hst Htok Hrt HR] HΦ
  iframe Hpkg Hci Hinv Hst Htok Hrt HR
  iright; imodintro
  iapply next_entry_saved g γn.node.cl γ i t rt
  iexact Htrip

/-- I-L. Real `wp_ci_advance` at `ciSaved`, fed by `rnMirrorA0`. -/
theorem wp_ci_advance_saved (g : GName)
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (γn : RNNames GF) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64) (n : Nat)
    (hp : st.pending = false) (hle : uint.Z i ≤ uint.Z st.p) (hlt : uint.Z (ciEff γ st.k) < uint.Z i)
    (hk : uint.Z i ≤ (max n γn.a0.length : Int))
    (Lk : TLink GF)
    (hL : lkStep γ Lk iprop(True) st { st with k := i }) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSaved g γn.node.cl γ) ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      applyThread γ st ∗ ciRaftTerm γ.ci rt ∗
      rnMirrorA0 γn rt n ∗ srvCIPair γn.node.cl i t) -∗
      (applyThread γ { st with k := i } -∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hrt, #Hmir, #Hp⟩ HΦ
  ihave #Htrip := rnMirrorA0_triple γn rt n i t hk $$ [$Hmir $Hp]
  iapply (wp_ci_advance (Rw := TRow.triv) hS (ciSaved g γn.node.cl γ) γ ci st i t rt hp hle hlt Lk hL)
    $$ [Hst Hrt] HΦ
  iframe Hpkg Hci Hinv Hst Hrt
  iright; imodintro
  iapply next_entry_saved g γn.node.cl γ i t rt
  iexact Htrip

/-- I-L. `isServerCI` at `ciSaved g` (additive, leaving `isServerCI` untouched). -/
def savedServer (g : GName) (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv) : IProp GF :=
  iprop(srvCIAddr s ↦□ ciIface ci ∗ isCI ci γ.ci (ciSaved g cl γ) ∗ inv applyN (consInv γ Rw Lk) ∗
    bootEnded γ)

instance savedServer_persistent (g : GName) (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (Rw : TRow GF) (Lk : TLink GF) :
    Persistent (savedServer (GF := GF) g s γ ci cl Rw Lk) := by
  unfold savedServer; infer_instance

/-- I-L. `hookSpec` at `srvCITriple` (additive, leaving `hookSpec` untouched). -/
def savedHook (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (γw : GName) (f : val) :
    IProp GF :=
  iprop(∀ (st : ApplyState) (i t rt : w64) (b : GoInterface) (bl rtx : Loc) (nm : backend.DBNames) (rv : backend.RView),
    {{ batchLockInv γ TM ∗ applyThread γ st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗
        lendRead γw false ∗
        ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
          uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗
        □ srvCITriple cl i t rt ∗
        ⌜γ.rd = true → b = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗ rdHeld γ γ.ph.bn γ.ph.bP bl rtx nm rv }}
      (App (Val f) (Val #()))
    {{ RET #(); hookDone γ TM ∗ applyThread γ { st with k := i, pending := true } ∗
        ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        rdHeld γ γ.ph.bn γ.ph.bP bl rtx nm rv }})

/-- I-L. Real `EtcdServer.getTxPostLockInsideApplyHook` proof at `ciSaved` and `srvCITriple`. -/
theorem wp_postlock_saved (g : GName)
    (hA : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (Lk : TLink GF) (γw : GName)
    (hMove : lkMoveK γ Lk iprop(True))
    (hHook : ∀ (st : ApplyState) (i : w64), st.pending = false →
      lendRead γw false ∗ consLk γ Lk st ⊢ |==> (lendRead γw false ∗ consLk γ Lk { st with k := i, pending := true })) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        savedServer g s γ ci cl TRow.triv Lk }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (fn : GoFunc), RET #fn; ⌜fn ≠ func.nil⌝ ∗ savedHook γ ci cl TM γw #fn }} := by
  wp_start as #Hsrv
  wp_alloc_auto
  wp_pures
  wp_alloc sp as Hsp
  ipersist Hsp
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; simp [func.nil]
  iunfold savedHook
  iintro %st %i %t %rt %b %bl %rtx %nm %rv
  wp_start as ⟨HL, Hst, Happ, Hrt, Hbe, Hlh, %Hpre, #HP, %Hb, Hrd⟩
  obtain ⟨hp, hi, hlt, hce, hld⟩ := Hpre
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  iunfold savedServer at Hsrv
  icases Hsrv with ⟨#Hfld, #Hci, #Hinv, -⟩
  wp_auto
  wp_apply hA ci i t $$ [$Happ] as Happ
  (try wp_auto)
  iunfold batchLockInv at HL
  icases HL with ⟨%mm, Hmt, HTM, Htok, #Hreg⟩
  wp_apply_core (wp_ci_unsafeGet (Rw := TRow.triv) hU (ciSaved g cl γ) γ ci b rt st hp bl rtx nm rv Hb Lk hMove)
      $$ [Hst Hbe Hrt Htok Hrd] [HΦ Hmt HTM Happ Hlh applyingIdx applyingTerm]
  · iframe Hcipkg Hci Hinv Hst Hbe Hrt Htok Hrd
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrt, Htok, Hrd⟩
  (try wp_auto)
  wp_if_destruct
  · have hlst : (stLoaded γ st).pending = false ∧ i = (stLoaded γ st).p + 1 := by
      unfold stLoaded; split <;> exact ⟨hp, hi⟩
    wp_apply_core (wp_ci_hookSet (Rw := TRow.triv) hS (ciSaved g cl γ) γ ci (stLoaded γ st) i t rt hlst.1
        hlst.2 (by unfold stLoaded; split <;> exact hlt) Lk (lendRead γw false)
        (hHook (stLoaded γ st) i hlst.1)) $$ [Hst Htok Hrt Hlh] [HΦ Hmt HTM Happ Hbe Hrd]
    · iframe Hcipkg Hci Hinv Hst Htok Hrt Hlh
      iright; imodintro; iapply (next_entry_saved g cl γ i t rt); iexact HP
    iintro Hst Hrt Hlh
    (try wp_auto)
    iapply HΦ
    iframe Happ Hbe Hrt Hlh Hrd
    isplitl [Hmt HTM]
    · iunfold hookDone; iexists mm; iframe; iexact Hreg
    have hw : { stLoaded γ st with k := i, pending := true } = { st with k := i, pending := true } := by
      unfold stLoaded; split <;> rfl
    rw [hw] at *
    iexact Hst
  · exfalso; exact Hif hce

/-- I-L. `wp_ci_get_unloaded_saved` at `applyThreadOpt γ qo` (covering both `qo = none` and quarter-share
selected-owner `qo = some (1/4)`). -/
theorem wp_ci_get_unloaded_savedOpt (g : GName)
    (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (γn : RNNames GF) (γ : ApplyNames) (qo : Option Qp) (ci : Loc) (b : GoInterface) (rt : w64)
    (st : ApplyState) (n : Nat) (hp : st.pending = false)
    (hle : st.k = W64 0 → γ.m0.1 ≠ W64 0 → uint.Z γ.m0.1 ≤ (γn.a0.length : Int))
    (Lk : TLink GF) (hM : lkMoveK γ Lk iprop(True)) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSaved g γn.node.cl γ) ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗
      ciLoadSup γn.node.cl γ st ∗ rnMirrorA0 γn rt n) -∗
      (applyThreadOpt γ qo (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Hrt, #Hsup, #Hmir⟩ HΦ
  iapply (wp_ci_getOpt (Rw := TRow.triv) hC (ciSaved g γn.node.cl γ) γ qo ci b rt st hp Lk hM)
    $$ [Hst Hbe Hrt] HΦ
  iframe Hpkg Hci Hinv Hst Hbe Hrt
  iapply (ciLoadSup_get_saved g γn γ st rt n hle)
  iframe Hsup Hmir

/-- I-L. `wp_ci_hookSet_saved` at `applyThreadOpt γ qo`. -/
theorem wp_ci_hookSet_savedOpt (g : GName) [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (γn : RNNames GF) (qo : Option Qp) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64) (n : Nat)
    (hp : st.pending = false) (hi : i = st.p + 1) (hlt : uint.Z st.p < uint.Z i)
    (hk : uint.Z i ≤ (max n γn.a0.length : Int))
    (Lk : TLink GF) (R : IProp GF)
    (hstep : R ∗ consLk γ Lk st ⊢ |==> (R ∗ consLk γ Lk { st with k := i, pending := true })) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSaved g γn.node.cl γ) ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      applyThreadOpt γ qo st ∗ token γ.pend ∗ ciRaftTerm γ.ci rt ∗
      rnMirrorA0 γn rt n ∗ srvCIPair γn.node.cl i t ∗ R) -∗
      (applyThreadOpt γ qo { st with k := i, pending := true } -∗ ciRaftTerm γ.ci rt -∗ R -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Htok, Hrt, #Hmir, #Hp, HR⟩ HΦ
  ihave #Htrip := rnMirrorA0_triple γn rt n i t hk $$ [$Hmir $Hp]
  iapply (wp_ci_hookSetOpt (Rw := TRow.triv) hS (ciSaved g γn.node.cl γ) qo γ ci st i t rt hp hi hlt Lk R hstep)
    $$ [Hst Htok Hrt HR] HΦ
  iframe Hpkg Hci Hinv Hst Htok Hrt HR
  iright; imodintro
  iapply next_entry_saved g γn.node.cl γ i t rt
  iexact Htrip

/-- I-L. `wp_ci_advance_saved` at `applyThreadOpt γ qo`. -/
theorem wp_ci_advance_savedOpt (g : GName) [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (γn : RNNames GF) (qo : Option Qp) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64) (n : Nat)
    (hp : st.pending = false) (hle : uint.Z i ≤ uint.Z st.p) (hlt : uint.Z (ciEff γ st.k) < uint.Z i)
    (hk : uint.Z i ≤ (max n γn.a0.length : Int))
    (Lk : TLink GF)
    (hL : lkStep γ Lk iprop(True) st { st with k := i }) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (ciSaved g γn.node.cl γ) ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      applyThreadOpt γ qo st ∗ ciRaftTerm γ.ci rt ∗
      rnMirrorA0 γn rt n ∗ srvCIPair γn.node.cl i t) -∗
      (applyThreadOpt γ qo { st with k := i } -∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hrt, #Hmir, #Hp⟩ HΦ
  ihave #Htrip := rnMirrorA0_triple γn rt n i t hk $$ [$Hmir $Hp]
  iapply (wp_ci_advanceOpt (Rw := TRow.triv) hS (ciSaved g γn.node.cl γ) qo γ ci st i t rt hp hle hlt Lk hL)
    $$ [Hst Hrt] HΦ
  iframe Hpkg Hci Hinv Hst Hrt
  iright; imodintro
  iapply next_entry_saved g γn.node.cl γ i t rt
  iexact Htrip

/-- I-L. Quarter-share (`q`) twin of `savedHook` at `applyThreadQ γ q` and `srvCITriple`. -/
def savedHookQ (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (γw : GName) (f : val) :
    IProp GF :=
  iprop(∀ (st : ApplyState) (i t rt : w64) (b : GoInterface) (bl rtx : Loc) (nm : backend.DBNames) (rv : backend.RView),
    {{ batchLockInv γ TM ∗ applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗
        lendRead γw false ∗
        ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
          uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗
        □ srvCITriple cl i t rt ∗
        ⌜γ.rd = true → b = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗ rdHeld γ γ.ph.bn γ.ph.bP bl rtx nm rv }}
      (App (Val f) (Val #()))
    {{ RET #(); hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
        ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        rdHeld γ γ.ph.bn γ.ph.bP bl rtx nm rv }})

/-- I-L. Real `EtcdServer.getTxPostLockInsideApplyHook` proof at `ciSaved`, `applyThreadQ γ q`, and `srvCITriple`. -/
theorem EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQ (g : GName) (q : Qp)
    [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hA : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (Lk : TLink GF) (γw : GName)
    (hMove : lkMoveK γ Lk iprop(True))
    (hHook : ∀ (st : ApplyState) (i : w64), st.pending = false →
      lendRead γw false ∗ consLk γ Lk st ⊢ |==> (lendRead γw false ∗ consLk γ Lk { st with k := i, pending := true })) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        savedServer g s γ ci cl TRow.triv Lk }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (fn : GoFunc), RET #fn; ⌜fn ≠ func.nil⌝ ∗ savedHookQ q γ ci cl TM γw #fn }} := by
  wp_start as #Hsrv
  wp_alloc_auto
  wp_pures
  wp_alloc sp as Hsp
  ipersist Hsp
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; simp [func.nil]
  iunfold savedHookQ
  iintro %st %i %t %rt %b %bl %rtx %nm %rv
  wp_start as ⟨HL, Hst, Happ, Hrt, Hbe, Hlh, %Hpre, #HP, %Hb, Hrd⟩
  obtain ⟨hp, hi, hlt, hce, hld⟩ := Hpre
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  iunfold savedServer at Hsrv
  icases Hsrv with ⟨#Hfld, #Hci, #Hinv, -⟩
  wp_auto
  wp_apply hA ci i t $$ [$Happ] as Happ
  (try wp_auto)
  iunfold batchLockInv at HL
  icases HL with ⟨%mm, Hmt, HTM, Htok, #Hreg⟩
  wp_apply_core (wp_ci_unsafeGetQ (Rw := TRow.triv) hU (ciSaved g cl γ) q γ ci b rt st hp bl rtx nm rv Hb Lk hMove)
      $$ [Hst Hbe Hrt Htok Hrd] [HΦ Hmt HTM Happ Hlh applyingIdx applyingTerm]
  · iframe Hcipkg Hci Hinv Hst Hbe Hrt Htok Hrd
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrt, Htok, Hrd⟩
  (try wp_auto)
  wp_if_destruct
  · have hlst : (stLoaded γ st).pending = false ∧ i = (stLoaded γ st).p + 1 := by
      unfold stLoaded; split <;> exact ⟨hp, hi⟩
    wp_apply_core (wp_ci_hookSetQ (Rw := TRow.triv) hS (ciSaved g cl γ) q γ ci (stLoaded γ st) i t rt hlst.1
        hlst.2 (by unfold stLoaded; split <;> exact hlt) Lk (lendRead γw false)
        (hHook (stLoaded γ st) i hlst.1)) $$ [Hst Htok Hrt Hlh] [HΦ Hmt HTM Happ Hbe Hrd]
    · iframe Hcipkg Hci Hinv Hst Htok Hrt Hlh
      iright; imodintro; iapply (next_entry_saved g cl γ i t rt); iexact HP
    iintro Hst Hrt Hlh
    (try wp_auto)
    iapply HΦ
    iframe Happ Hbe Hrt Hlh Hrd
    isplitl [Hmt HTM]
    · iunfold hookDone; iexists mm; iframe; iexact Hreg
    have hw : { stLoaded γ st with k := i, pending := true } = { st with k := i, pending := true } := by
      unfold stLoaded; split <;> rfl
    rw [hw] at *
    iexact Hst
  · exfalso; exact Hif hce

/-- I-L. `isServerCI` is persistent for any CI pair predicate `CIP`. -/
instance isServerCI_persistent_cip (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (Rw : TRow GF)
    (Lk : TLink GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF) :
    Persistent (isServerCI (GF := GF) s γ ci cl Rw Lk CIP) := by
  unfold isServerCI; infer_instance

/-- I-L. `isServerCI` parameterized at `fun _ _ => ciSaved g cl γ` coincides with `savedServer g`. -/
theorem savedServer_of_isServerCI (g : GName) (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv) :
    isServerCI s γ ci cl Rw Lk (fun _ _ => ciSaved g cl γ) ⊢ savedServer g s γ ci cl Rw Lk := by
  iintro H
  iunfold isServerCI at H
  iunfold savedServer
  iexact H

/-- I-L. `EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQ` stated directly against `isServerCI ... (fun _ _ => ciSaved g cl γ)`. -/
theorem wp_postlock_savedQ_ci (g : GName) (q : Qp)
    [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
    (hA : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (Lk : TLink GF) (γw : GName)
    (hMove : lkMoveK γ Lk iprop(True))
    (hHook : ∀ (st : ApplyState) (i : w64), st.pending = false →
      lendRead γw false ∗ consLk γ Lk st ⊢ |==> (lendRead γw false ∗ consLk γ Lk { st with k := i, pending := true })) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerCI s γ ci cl TRow.triv Lk (fun _ _ => ciSaved g cl γ) }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (fn : GoFunc), RET #fn; ⌜fn ≠ func.nil⌝ ∗ savedHookQ q γ ci cl TM γw #fn }} := by
  iintro %Φ ⟨#Hpkg, #Hci⟩ HΦ
  ihave #Hsrv : savedServer g s γ ci cl TRow.triv Lk $$ []
  · iapply (savedServer_of_isServerCI g s γ ci cl TRow.triv Lk); iexact Hci
  iapply (EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQ g q hA hU hS s γ ci cl TM Lk γw hMove hHook) $$ [] HΦ
  iframe Hpkg Hsrv

instance savedHookQ_persistent (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (γw : GName) (f : val) : Persistent (savedHookQ (GF := GF) q γ ci cl TM γw f) := by
  unfold savedHookQ; infer_instance

/-! ### Parameterized selected restart backend rows (`ciSaved gBoot`, `bootSeal gBoot`, generic lock predicate `TM`) -/

/-- I-L, I-B. Pre-`SetRaftTerm` selected restart backend rows carrying `bootCursor` seal `bootSeal gBoot γA.m0.1`,
`isCI cil γA.ci (ciSaved gBoot cl γA)`, and parameterized batch-lock metadata `TM` (avoiding any reverse import
of `m1`'s `rtMeta` into `etcdserver/`). -/
def bootBackendRowsRXQS (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Hp : IProp GF)
    (Lk : TLink GF := TLink.triv) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (ciSaved gBoot cl γA) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hseal" ∷ bootSeal gBoot γA.m0.1 ∗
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
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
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

/-- I-L, I-B. Post-`SetRaftTerm` selected restart backend rows at `ciRaftTerm γA.ci t`, keeping the same
`gBoot`, `bootSeal gBoot γA.m0.1`, `isCI cil γA.ci (ciSaved gBoot cl γA)`, and `TM`. -/
def bootBackendRowsRAtXQS (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF)
    (Lk : TLink GF := TLink.triv) (rd : Bool := false) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (ciSaved gBoot cl γA) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hseal" ∷ bootSeal gBoot γA.m0.1 ∗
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
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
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

/-- Pure backend-parameter facts from `bootBackendRowsRAtXQS`. -/
theorem bootBackendRowsRAtXQS_pure (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (bk : bootstrappedBackend) (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF)
    (Lk : TLink GF) {rd : Bool} :
    bootBackendRowsRAtXQS (GF := GF) cfg bk gBoot TM γA q cil d cl t Hp Lk rd ⊢
      bootBackendRowsRAtXQS cfg bk gBoot TM γA q cil d cl t Hp Lk rd ∗
        ⌜bk.be' = interface.mkOk
            (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
          d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ := by
  iintro H
  iunfold bootBackendRowsRAtXQS at H
  iNamed H
  isplitl
  · iunfold bootBackendRowsRAtXQS
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hseal Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  · ipureintro; exact ⟨Hbe.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Generic `bootBackendNewIn` parameterized over lock-data predicate `TM` (with `metaTMR cl` as default). -/
def bootBackendNewInTM [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (t : Option Fs.Ino := none)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(bootNewPoolM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D t Pr Hk ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- Generic `bootBackendNewInMSel` parameterized over lock-data predicate `TM`. -/
def bootBackendNewInMSelTM [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (t : Option Fs.Ino := none)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(backend.newPostKMIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D t (fun _ => Pr) (fun _ => Hk) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- I-L, I-B. Generic `snapOpenKR` parameterized by lock-data predicate `TM`
(coinciding definitionally with `snapOpenKR cl` at `TM := metaTMR cl`). -/
def snapOpenKR_TM
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams) (D : backend.Data)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (γB : backend.BNames) : IProp GF :=
  iprop(ghostVar γB.cls 1 () ∗
    dghostVar π0.ck (DFrac.own (1 : Qp).half) (claimOfP P D) ∗
    (∀ (W : IProp GF) (b : Loc),
      backend.isBackend γB P W
        (batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB))) b (Pr γB) -∗
      metaSlot γB P b -∗
      applyMetaAt (γA.withPh (futPhys π0 γB)) γB P b (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    ∃ (j : Nat) (γc : GName), token γc ∗ monoListIdxOwn γA.fut j (futPhys π0 γB, γc))

theorem snapOpenKR_TM_metaTMR (cl : Cluster) :
    snapOpenKR_TM (GF := GF) (fun π γ P Ir Q => metaTMR cl π γ P Ir Q) = snapOpenKR cl := rfl

/-- I-L, I-B. Agreement between `metaTMR` and `hkOwn` giving `metaIs D0 mm` (used by `BootstrapBackendVseSel`'s `Tie`). -/
theorem metaTMR_hkData_metaIs (cl : Cluster) (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (mm : MetaCI) (D0 : backend.Data) (hP : ciKeys P) :
    metaTMR (GF := GF) cl π γB P Ir Q mm ∗ backend.hkOwn γB (backend.hkData P D0) ⊢
      metaTMR cl π γB P Ir Q mm ∗ backend.hkOwn γB (backend.hkData P D0) ∗ ⌜metaIs D0 mm⌝ := by
  iintro ⟨HTM, Hhk⟩
  iunfold metaTMR at HTM
  icases HTM with ⟨⟨%S, Hhk', %hmS, Hrk⟩, HIrQ⟩
  iunfold backend.hkOwn at Hhk Hhk'
  icombine Hhk Hhk' gives %hhk
  have hmD0 : metaIs D0 mm := metaIs_of_hkData hP hhk.2.symm hmS
  isplitl [HIrQ Hhk' Hrk]
  · iunfold metaTMR
    iframe HIrQ
    iexists S
    iunfold backend.hkOwn
    iframe Hhk' Hrk
    ipureintro; exact hmS
  isplitl [Hhk]
  · iunfold backend.hkOwn; iexact Hhk
  · ipureintro; exact hmD0

/-- I-R, I-L. `bootstrapBackend.metaSnap.lawAt` parameterized over any lock-data predicate `TM`
(generic in `Pk`, avoiding any reverse import of `m1`). -/
abbrev bootstrapBackend.metaSnap.lawAt_TM (rd : Bool) : Prop :=
  ∀ (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (Rw : TRow GF) (Lk : TLink GF), γA.rd = rd →
    inv applyN (consInv (GF := GF) γA Rw Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc)
          (Pr : GMap GoString backend.BktData → IProp GF),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b Pr -∗
          bootMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

theorem bootstrapBackend.metaSnap.rowsAt_TM {rd : Bool}
    (hMS : bootstrapBackend.metaSnap.lawAt_TM (GF := GF) rd)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (hrd : γA.rd = rd) (Lk : TLink GF := TLink.triv)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧
          π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b Pr -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) := by
  iintro ⟨#Hinv, #Hpkg⟩
  ihave #H := hMS TM γA TRow.triv Lk hrd $$ [$Hinv $Hpkg]
  iintro !> %π %γB %P %D %Hp Hk Hf
  icases H $$ %π %γB %P %D %Hp Hk Hf with ⟨Hk, Hf, HW⟩
  iframe Hk Hf
  iintro %Ir' %Q' %W %b Hb Hsl
  iapply applyMetaAt_of_boot
  iframe Hsl
  iapply HW $$ %Ir' %Q' %W %b %Pr Hb

/-- I-R, I-L. Real `metaSnap_rdTrue` for any lock-data predicate `TM` (same proof as `MetaSnapLaw.metaSnap_rdTrue`,
since read-tx meta views are parametric in `Pk`). -/
theorem bootstrapBackend.metaSnap_rdTrue_TM
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hURB : backend.readTx.UnsafeRange.specBL (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.metaSnap.lawAt_TM (GF := GF) true := by
  intro TM γA Rw Lk hrd
  iintro ⟨#Hinv, #Hepkg⟩
  iintro !> %π %γB %P %D %Hp Hk Hf
  have hci := Hp.1
  have hhkc : (γA.withPh π).ph.hkc = γB.hkc := Hp.2.2.2.2.2
  have hrdπ : (γA.withPh π).rd = true := hrd
  iframe Hk Hf
  iintro %Ir' %Q' %W %b %Pr #Hb
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootMetaAt
  isplitr
  · ipureintro; rfl
  iintro !> %rtxL %nmL %rvL
  iunfold isMetaBackend
  iexists #b
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT γB P W _ Pr b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  isplitr
  · iunfold metaReadTx
    iintro !> %Φ' !> HRT HΦ'
    iunfold metaSlot at HRT
    icases HRT with ⟨Hrd, Ho⟩
    wp_apply (hRL γB P W _ Pr b rt backend.rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
    iunfold backend.rtHeld at Hh
    icases Hh with ⟨%nm, Hh⟩
    iapply HΦ'
    iexists iprop(mvcc.rtTok γB P b rtx nm rv backend.rdOpen ∗ True)
    isplitl [Hh Ho]
    · iunfold mvcc.rtTok; iframe
    isplitr
    · iunfold metaReader
      isplitr
      · iintro !>
        iapply rt_metaView hUR hID hName hSafe (γA.withPh π) γB P hci hhkc W _ Pr b rt rtx rv backend.rdOpen _ Prod.fst
          (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(True) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
      · iintro !>
        iapply rt_metaView hUR hID hName hSafe (γA.withPh π) γB P hci hhkc W _ Pr b rt rtx rv backend.rdOpen _ Prod.snd
          (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) iprop(True) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    isplitr
    · iintro !>
      iapply svRangeSpec_frame
      iapply rt_svRangeP hUR hID hName hSafe γB P hci W _ b rt rtx rv backend.rdOpen Pr $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · iintro !> %Φ'' !> ⟨Ht, -⟩ HΦ''
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      ihave Hh := backend.rtHeld_intro γB P b rtx rv $$ Hh
      wp_apply (hRU γB P W _ Pr b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
      iapply HΦ''
      iunfold metaSlot
      iframe Hrd Ho
  isplitr
  · iapply metaReader_rdTrue hURB hID hName hSafe (γA.withPh π) hrdπ γB P hci hhkc W _ Pr b rt rtxL nmL rvL
      $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · ipureintro; rfl

/-- I-B, I-L. `bootOpenLawRP` parameterized over CI predicate `CP` (taking `gBoot` and `γA`)
and lock-data predicate `TM` (generic in `TM`, avoiding any reverse import of `m1`). -/
def bootOpenLawRPTM
    (cl : Cluster)
    (CP : GName → ApplyNames → w64 → w64 → w64 → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (P : backend.BParams) (md : ApplyNames → ApplyPhys → backend.BModeF HasLC.hasLC GF) (D : backend.Data)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (gBoot : GName) (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (CP gBoot γA) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) ={⊤}=∗
    ∃ Hk : backend.BNames → backend.Data → IProp GF, ⌜HkOk Hk⌝ ∗
      backend.hooksOk P (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (i0 : Fs.Ino) (γB : backend.BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        backend.kbIcMR P (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          ((md γA π0).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : backend.BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (backend.rbData P D)))

instance bootOpenLawRPTM_persistent
    (cl : Cluster)
    (CP : GName → ApplyNames → w64 → w64 → w64 → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (P : backend.BParams) (md : ApplyNames → ApplyPhys → backend.BModeF HasLC.hasLC GF) (D : backend.Data)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop) :
    Persistent (bootOpenLawRPTM (GF := GF) cl CP TM P md D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLawRPTM; infer_instance

/-- I-B, I-L. `bootOpenLawRFP` parameterized over CI predicate `CP` and lock-data predicate `TM`. -/
def bootOpenLawRFPTM
    (cl : Cluster)
    (CP : GName → ApplyNames → w64 → w64 → w64 → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (P : backend.BParams) (bm : ApplyNames → ApplyPhys → Fs.Ino → backend.BModeF HasLC.hasLC GF)
    (D : backend.Data) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop) : IProp GF :=
  iprop(□ ∀ (gBoot : GName) (γA : ApplyNames) (π0 : ApplyPhys) (gx : GName) (bh ci lgh : Loc),
    ⌜metaIs D π0.m0⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (CP gBoot γA) -∗ srvTermPos cl -∗
    inv applyN (consInv γA TRow.triv Lk) ={⊤}=∗
    ∃ Hk : backend.BNames → backend.Data → IProp GF, ⌜HkOk Hk⌝ ∗
      backend.hooksOk P (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (storage.hooksIface bh)
        (fun γB => Pr (γA.withPh (futPhys π0 γB))) Hk ∗
      □ (∀ (is i0 : Fs.Ino) (γB : backend.BNames), srvLockQ π0.q π0.m0.1 ={⊤}=∗ srvLockQ π0.q π0.m0.1 ∗
        backend.kbIcMR P (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)))
          ((bm γA π0 is).at i0) γB D
          (Pr (γA.withPh (futPhys π0 γB))) (Hk γB)) ∗
      □ (∀ γB : backend.BNames, monoNatAuthOwn π0.ls (1 : Qp).half (uint.nat π0.m0.1) -∗
        Pr (γA.withPh (futPhys π0 γB)) (backend.rbData P D)))

instance bootOpenLawRFPTM_persistent
    (cl : Cluster)
    (CP : GName → ApplyNames → w64 → w64 → w64 → IProp GF)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (P : backend.BParams) (bm : ApplyNames → ApplyPhys → Fs.Ino → backend.BModeF HasLC.hasLC GF)
    (D : backend.Data) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop) :
    Persistent (bootOpenLawRFPTM (GF := GF) cl CP TM P bm D Lk Ir Q Pr HkOk) := by
  unfold bootOpenLawRFPTM; infer_instance

/-- I-L, I-B. Generic backend creation contract for lock-data predicate `TM` (instantiated by `snap_createR`
for `metaTMR cl`, and by `snap_createR_rt` in `m1/SaveRtCert.lean` for `rtMeta cl r`). -/
abbrev snapCreateLawTM
    (cl : Cluster)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams) (D : backend.Data) (W : IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF) : IProp GF :=
  iprop(□ (∀ (π : ApplyPhys) (γB : backend.BNames) (P' : backend.BParams) (D' : backend.Data),
      ⌜ciKeys P' ∧ metaIs D' π.m0 ∧ metaRaftTermOf D' = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
      backend.hkOwn γB (backend.hkData P' D') -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P' D') ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W' : IProp GF) (b : Loc),
        backend.isBackend γB P' W' (batchLockInv (γA.withPh π) (TM π γB P' Ir' Q')) b (Pr γB) -∗ metaSlot γB P' b -∗
        applyMetaAt (γA.withPh π) γB P' b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) -∗
    (⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
    inv applyN (consInv (GF := GF) γA TRow.triv Lk) -∗ token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
      dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗
      W -∗
      (∀ γB : backend.BNames, Ir γB) -∗
      (∀ γB : backend.BNames, Q γB π0.m0.1) -∗
      srvLockQ π0.q π0.m0.1 -∗
      ∀ γB : backend.BNames, backend.hkOwn γB (backend.hkData P D) ∗ backend.hkcOwn γB (backend.hkData P D) ∗
          backend.bFresh γB ={⊤}=∗
        W ∗ batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB)) ∗
        snapOpenKR_TM TM γA π0 P D Ir Q Pr γB ∗
        backend.hkcLaw γB P W (batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB P (Ir γB) (Q γB))))

theorem snapCreateLawTM_metaTMR (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams)
    (D : backend.Data) (W : IProp GF) (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF) :
    ⊢ snapCreateLawTM (GF := GF) cl (fun π γ P Ir Q => metaTMR cl π γ P Ir Q) γA π0 P D W Lk Ir Q Pr := by
  iintro #HmS #Hpr #Hinv Hpend Hmt Hck HW HIr HQ HL %γB Hrest
  ihave H := (snap_createR (Rw := TRow.triv) cl γA π0 P D W hm hr hP hrs Lk Ir Q Pr)
    $$ HmS Hpr Hinv Hpend Hmt Hck HW HIr HQ HL %γB Hrest
  iExactEq H
  rfl

end cursor

end EtcdGrove
end Perennial
