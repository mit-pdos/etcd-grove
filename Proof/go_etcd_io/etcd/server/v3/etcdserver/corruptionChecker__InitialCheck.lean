/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/corruptionChecker__InitialCheck.lean` (#99,
2026-12-19). Lean-first (no Rocq counterpart).

The local `HashByRev(0)` does not fail (`hasherHashOk`), and a peer answering at the local revision with the
local compaction revision has the local hash (`hashAgree`): `mismatch` stays `0` and `InitialCheck` returns
`nil`. A failed peer's error is compared with `rpctypes`' errors (`errors.Is`, over `hkvErrOk`), for logging.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__InitialCheck
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Uint32
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Error
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Perennial.Spec.errors.Is
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
  CorruptionCheck

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A read-only range loop whose body may `continue` (a copy of `getRemotePeerURLs.lean`'s). -/
private theorem wp_slice_for_range_roc {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    rcases hbv with hbv | hbv <;> subst hbv
    · iapply wp_for_post_do
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
    · iapply wp_for_post_continue
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [errors_sem : _root_.Perennial.errors.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem corruptionChecker.InitialCheck.wp_proof
    (hIs : _root_.Perennial.errors.Is.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hZStrings : zap.Strings.spec (GF := GF) (hG := hG))
    (hZInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hZUint32 : zap.Uint32.spec (GF := GF) (hG := hG))
    (hZDur : zap.Duration.spec (GF := GF) (hG := hG))
    (hZError : zap.Error.spec (GF := GF) (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hIDStringP : types.ID.String_ptr.spec (GF := GF) (hG := hG)) :
    corruptionChecker.InitialCheck.spec (GF := GF) (hG := hG) := by
  intro V cm hz
  wp_start
  icases Hpre with ⟨#Hck, #Hhash, #Hpeer, #HPErr, Htok⟩
  ihave #Hck' := Hck
  iunfold CorruptionCheck.checkerOk at Hck'
  icases Hck' with ⟨%lg, #Hlg, #Hlgok, #Hhz, #Hguard⟩
  ihave #Hhash' := Hhash
  iunfold CorruptionCheck.hasherHashOk at Hhash'
  icases Hhash' with ⟨#Hagree, %ty, %v, %Hhzeq, #HMid, #HRT, #HHBR, #HHs⟩
  ihave #Hpeer' := Hpeer
  iunfold CorruptionCheck.hasherPeerOk at Hpeer'
  icases Hpeer' with ⟨%ty', %v', %Hhzeq', #HPH⟩
  subst Hhzeq
  obtain ⟨rfl, rfl⟩ := (interface_mkOk_inj _ _ _ _).1 Hhzeq'
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  iunfold CorruptionCheck.hashAgree at Hagree
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Prpc
  icases Hri with ⟨⟨%e1, #He1, -, -, %hx1⟩, ⟨%e2, #He2, -, -, -, %hx2⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%x3, #He3⟩, -⟩
  obtain ⟨x1, hx1⟩ := hx1
  obtain ⟨x2, hx2⟩ := hx2
  (try wp_auto)
  wp_apply HMid as %mid
  wp_apply hIDString mid as %s0 -
  wp_apply hZString as %f1 -
  wp_apply HRT as %d
  wp_apply hZDur as %f2 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo lg _ _ $$ []
  · iframe #
  (try wp_auto)
  -- `h, _, err := cm.hasher.HashByRev(0)`: no error
  ihave #HB0 := HHBR $$ %([] : List (w64 × w64))
  wp_apply HB0 $$ [Htok] as %h %cur %err ⟨Htok, %herr, %hcur, #Hh, -⟩
  · iframe Htok; iapply BigSepL.bigSepL_nil.2; iempintro
  subst herr
  (try wp_auto)
  have hpos : 0 < sint.Z h.Revision' := by rw [hcur.1]; omega
  ihave #HPH0 := HPH $$ %h.Revision' %hpos
  wp_apply HPH0 $$ Htok as %psl ⟨Htok, %ps, Hps, #HpsA⟩
  (try wp_auto)
  wp_apply (wp_slice_for_range_roc _ psl ps (DFrac.own 1) _ (fun _ => iprop(
      ∃ (pp : Loc), p_ptr ↦ pp ∗ cm_ptr ↦ cm ∗ h_ptr ↦ h ∗ err_ptr ↦ GoInterface.nil ∗
        mismatch_ptr ↦ W64 0)))
    $$ Hps [p cm h err mismatch]
  · iexists _; iframe
  · imodintro
    iintro %j %x %hx ⟨%pp, p, cm, h, err, mismatch⟩ Hps
    ihave #Hx := BigSepL.bigSepL_lookup (Φ := fun _ q => peerAnsOk V h.Revision' q) hx $$ HpsA
    iunfold peerAnsOk at Hx
    icases Hx with ⟨%pr, #Hpr, (⟨%hnil, #Herr⟩ | ⟨%rv, %hd, %hnn, #Hrv, %hhnn, #Hhd, #HH, -⟩)⟩
    · iStructNamed Hpr
      iStructNamed peerInfo
      ihave #HE := HPErr $$ Herr
      iunfold hkvErrOk at HE
      icases HE with ⟨-, #HIs⟩
      iunfold hkvEtcdIsOk at HIs
      (try wp_auto)
      wp_if_destruct
      rotate_left
      · exact absurd hnil ‹_›
      (try wp_auto)
      rcases hge : pr.err' with ei | _
      · -- `errors.Is(p.err, ErrFutureRev)`
        (try wp_auto)
        ihave ⟨%S1, %I1, %U1, %hS1, #HW1⟩ := HIs $$ %x1
        rw [hx1]
        (try wp_auto)
        wp_apply hIs S1 I1 U1 _ _ hS1.2 $$ [] as %b1 -
        · iframe #; ipureintro; exact hS1.1
        (try wp_auto)
        wp_if_destruct
        · -- `ErrFutureRev`: logged
          (try wp_auto)
          wp_apply HMid as %mid3
          wp_apply hIDString mid3 as %s4 -
          wp_apply hZString as %k1 -
          wp_apply hZInt64 as %k2 -
          wp_apply hZInt64 as %k3 -
          wp_apply hZUint32 as %k4 -
          wp_apply hIDStringP $$ [] as %s5 -
          · iframe #
          wp_apply hZString as %k5 -
          wp_apply hZStrings as %k6 -
          wp_apply hZError as %k7 -
          wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [k1, k2, k3, k4, k5, k6, k7]
          isplitr
          · ipureintro; rfl
          iintro %fsl3 ⟨-, -⟩
          (try wp_auto)
          wp_apply hWarn lg _ _ $$ []
          · iframe #
          (try wp_auto)
          iframe Hps
          isplitr
          · ipureintro; simp
          iexists _; iframe
        · ihave ⟨%S2, %I2, %U2, %hS2, #HW2⟩ := HIs $$ %x2
          rw [hx2]
          (try wp_auto)
          wp_apply hIs S2 I2 U2 _ _ hS2.2 $$ [] as %b2 -
          · iframe #; ipureintro; exact hS2.1
          (try wp_auto)
          wp_if_destruct
          · -- `ErrCompacted`: logged
            (try wp_auto)
            wp_apply HMid as %mid3
            wp_apply hIDString mid3 as %s4 -
            wp_apply hZString as %k1 -
            wp_apply hZInt64 as %k2 -
            wp_apply hZInt64 as %k3 -
            wp_apply hZUint32 as %k4 -
            wp_apply hIDStringP $$ [] as %s5 -
            · iframe #
            wp_apply hZString as %k5 -
            wp_apply hZStrings as %k6 -
            wp_apply hZError as %k7 -
            wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [k1, k2, k3, k4, k5, k6, k7]
            isplitr
            · ipureintro; rfl
            iintro %fsl3 ⟨-, -⟩
            (try wp_auto)
            wp_apply hWarn lg _ _ $$ []
            · iframe #
            (try wp_auto)
            iframe Hps
            isplitr
            · ipureintro; simp
            iexists _; iframe
          · ihave ⟨%S3, %I3, %U3, %hS3, #HW3⟩ := HIs $$ %x3
            (try wp_auto)
            wp_apply hIs S3 I3 U3 _ _ hS3.2 $$ [] as %b3 -
            · iframe #; ipureintro; exact hS3.1
            (try wp_auto)
            wp_if_destruct
            · -- `ErrClusterIDMismatch`: logged
              (try wp_auto)
              wp_apply HMid as %mid3
              wp_apply hIDString mid3 as %s4 -
              wp_apply hZString as %k1 -
              wp_apply hZInt64 as %k2 -
              wp_apply hZInt64 as %k3 -
              wp_apply hZUint32 as %k4 -
              wp_apply hIDStringP $$ [] as %s5 -
              · iframe #
              wp_apply hZString as %k5 -
              wp_apply hZStrings as %k6 -
              wp_apply hZError as %k7 -
              wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [k1, k2, k3, k4, k5, k6, k7]
              isplitr
              · ipureintro; rfl
              iintro %fsl3 ⟨-, -⟩
              (try wp_auto)
              wp_apply hWarn lg _ _ $$ []
              · iframe #
              (try wp_auto)
              iframe Hps
              isplitr
              · ipureintro; simp
              iexists _; iframe
            · (try wp_auto)
              iframe Hps
              isplitr
              · ipureintro; simp
              iexists _; iframe
      · -- `p.err == nil`: nothing logged
        (try wp_auto)
        iframe Hps
        isplitr
        · ipureintro; simp
        iexists _; iframe
    · iStructNamed Hpr
      iStructNamed Hrv
      iStructNamed Hhd
      (try wp_auto)
      wp_if_destruct
      · exact absurd ‹_› hnn
      iStructNamed peerInfo
      (try wp_auto)
      wp_apply HMid as %mid2
      wp_apply hIDString mid2 as %s2 -
      wp_apply hZString as %g1 -
      wp_apply hZInt64 as %g2 -
      wp_apply hZInt64 as %g3 -
      wp_apply hZUint32 as %g4 -
      wp_apply hIDStringP $$ [peerID] as %s3 ⟨peerID, -⟩
      · iframe #; iframe peerID
      wp_apply hZString as %g5 -
      wp_apply hZStrings as %g6 -
      wp_apply hZInt64 as %g7 -
      wp_apply hZInt64 as %g8 -
      wp_apply hZUint32 as %g9 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g1, g2, g3, g4, g5, g6, g7, g8, g9]
      isplitr
      · ipureintro; rfl
      iintro %fsl2 ⟨Hfsl2, -⟩
      (try wp_auto)
      wp_if_destruct
      · -- the same hash
        (try wp_auto)
        iframe Hps
        isplitr
        · ipureintro; simp
        iexists _; iframe
      · wp_if_destruct
        · -- the same compaction revision: the same hash (agreement)
          have hne : ¬h.Hash' = rv.Hash' := ‹_›
          have hce : h.CompactRevision' = rv.CompactRevision' := ‹_›
          ihave HH' : V.H h.Revision' h.CompactRevision' rv.Hash' $$ []
          · rw [hce]; iexact HH
          ihave %heq := Hagree $$ %h.Revision' %h.CompactRevision' %h.Hash' %rv.Hash' Hh HH'
          exact absurd heq hne
        · (try wp_auto)
          wp_apply hWarn lg _ _ $$ []
          · iframe #
          (try wp_auto)
          iframe Hps
          isplitr
          · ipureintro; simp
          iexists _; iframe
  iintro ⟨%pp, p, cm, h, err, mismatch⟩ Hps
  (try wp_auto)
  wp_apply HMid as %mid4
  wp_apply hIDString mid4 as %s6 -
  wp_apply hZString as %f3 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f3]
  isplitr
  · ipureintro; rfl
  iintro %fsl4 ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo lg _ _ $$ []
  · iframe #
  (try wp_auto)
  iapply HΦ
  iframe Htok
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
