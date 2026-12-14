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

theorem begin_cursor : ⊢ |==> ∃ g : GName, bootCursor (GF := GF) g (W64 0) := by
  imod mono_nat_own_alloc (GF := GF) (uint.nat (W64 0)) with ⟨%g, H, -⟩
  imodintro
  iexists g
  iunfold bootCursor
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

/-- I-L. Certified consistent-index predicate at boot cursor `g`: `srvCIP` together with
cursor lower bound at `rt = 0` or `srvRtCert` at nonzero `rt`. Leaves `srvCIP` untouched. -/
def ciSaved (g : GName) (cl : Cluster) (γ : ApplyNames) (k tm rt : w64) : IProp GF :=
  iprop(srvCIP cl γ.reg γ.dn k tm rt ∗
    ((⌜rt = W64 0⌝ ∗ monoNatLbOwn g (uint.nat k)) ∨ srvRtCert cl k rt))

instance ciSaved_persistent (g : GName) (cl : Cluster) (γ : ApplyNames) (k tm rt : w64) :
    Persistent (ciSaved (GF := GF) g cl γ k tm rt) := by
  unfold ciSaved; infer_instance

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
  isplitr
  · iunfold srvCIP; iframe Hp; iright; iexact Hbi
  ileft; iframe Hlb; ipureintro; rfl

theorem next_entry_saved (g : GName) (cl : Cluster) (γ : ApplyNames) (i t rt : w64) :
    srvCITriple (GF := GF) cl i t rt ⊢ ciSaved g cl γ i t rt := by
  unfold srvCITriple ciSaved srvCIP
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
    icases Hsaved with ⟨Hci, Hr⟩
    iunfold srvCIP at Hci
    icases Hci with ⟨Hpair, Hboot⟩
    iunfold ciSaved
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
  iprop(∀ (st : ApplyState) (i t rt : w64) (b : GoInterface) (bl rtx : Loc) (rv : backend.RView),
    {{ batchLockInv γ TM ∗ applyThread γ st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗
        lendHalf γw false ∗
        ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
          uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗
        □ srvCITriple cl i t rt ∗
        ⌜γ.rd = true → b = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗ rdHeld γ γ.ph.bn γ.ph.bP bl rtx rv }}
      (App (Val f) (Val #()))
    {{ RET #(); hookDone γ TM ∗ applyThread γ { st with k := i, pending := true } ∗
        ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗
        rdHeld γ γ.ph.bn γ.ph.bP bl rtx rv }})

/-- I-L. Real `EtcdServer.getTxPostLockInsideApplyHook` proof at `ciSaved` and `srvCITriple`. -/
theorem wp_postlock_saved (g : GName)
    (hA : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (Lk : TLink GF) (γw : GName)
    (hMove : lkMoveK γ Lk iprop(True))
    (hHook : ∀ (st : ApplyState) (i : w64), st.pending = false →
      lendHalf γw false ∗ consLk γ Lk st ⊢ |==> (lendHalf γw false ∗ consLk γ Lk { st with k := i, pending := true })) :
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
  iintro %st %i %t %rt %b %bl %rtx %rv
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
  wp_apply_core (wp_ci_unsafeGet (Rw := TRow.triv) hU (ciSaved g cl γ) γ ci b rt st hp bl rtx rv Hb Lk hMove)
      $$ [Hst Hbe Hrt Htok Hrd] [HΦ Hmt HTM Happ Hlh applyingIdx applyingTerm]
  · iframe Hcipkg Hci Hinv Hst Hbe Hrt Htok Hrd
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrt, Htok, Hrd⟩
  (try wp_auto)
  wp_if_destruct
  · have hlst : (stLoaded γ st).pending = false ∧ i = (stLoaded γ st).p + 1 := by
      unfold stLoaded; split <;> exact ⟨hp, hi⟩
    wp_apply_core (wp_ci_hookSet (Rw := TRow.triv) hS (ciSaved g cl γ) γ ci (stLoaded γ st) i t rt hlst.1
        hlst.2 (by unfold stLoaded; split <;> exact hlt) Lk (lendHalf γw false)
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

end cursor

end EtcdGrove
end Perennial
