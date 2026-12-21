/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/corruptionChecker__checkPeerHashes.lean` (#99,
2026-12-19). Lean-first (no Rocq counterpart).

By the agreement law of `H` (`hasherHashOk`), every peer the loop groups (same compaction revision,
answer at the leader hash's revision) has the leader's hash, so `hash2members` keeps one key, the
leader's: the loop invariant is `hash2members ↦$ {[lh.Hash := v]}`, the consistent branch is taken,
and the mismatch branches (`TriggerCorruptAlarm`) are not reached.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__checkPeerHashes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__handleConsistentHash
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.String
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
  CorruptionCheck

section loop2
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

end loop2

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem corruptionChecker.checkPeerHashes.wp_proof
    (hHCH : corruptionChecker.handleConsistentHash.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hIDStringP : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    corruptionChecker.checkPeerHashes.spec (GF := GF) (hG := hG) := by
  intro V cm hz lh sl ps
  wp_start
  icases Hpre with ⟨#Hck, #Hhash, #HlH, Hsl, #Hps⟩
  ihave #Hck' := Hck
  iunfold CorruptionCheck.checkerOk at Hck'
  icases Hck' with ⟨%lg, #Hlg, #Hlgok, #Hhz, #Hguard⟩
  iunfold CorruptionCheck.hasherHashOk at Hhash
  icases Hhash with ⟨#Hagree, %ty, %v, %Hhzeq, #HMid, #HRT, #HHBR, #HHs⟩
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  subst Hhzeq
  wp_auto
  wp_apply HMid as %lid
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w32) (V := GoSlice) go.uint32
    go_etcd_io.etcd.client.pkg.v3.types.IDSlice.ty) as %m Hm
  (try wp_auto)
  wp_apply (wp_slice_literal (V := w64) [lid])
  isplitr
  · ipureintro; rfl
  iintro %ids0 ⟨Hids, Hcap⟩
  (try wp_auto)
  wp_apply (wp_mapInsert go.uint32) $$ Hm as Hm
  (try wp_auto)
  wp_apply (wp_slice_for_range_roc _ sl ps (DFrac.own 1) _ (fun _ => iprop(
      ∃ (ids : GoSlice) (xs : List w64) (n : w64) (pp : Loc), hash2members_ptr ↦ m ∗
        m ↦$ (<[lh.Hash' := ids]> (∅ : GMap w32 GoSlice)) ∗ ids ↦* xs ∗
        ownSliceCap w64 ids (DFrac.own 1) ∗ peersChecked_ptr ↦ n ∗ peer_ptr ↦ pp ∗ cm_ptr ↦ cm ∗
        peers_ptr ↦ sl ∗ leaderHash_ptr ↦ lh ∗ leaderID_ptr ↦ lid)))
    $$ Hsl [hash2members Hm Hids Hcap peersChecked peer cm peers leaderHash leaderID]
  · iexists _, _, _, _; iframe
  · imodintro
    iintro %j %x %hx ⟨%ids, %xs, %n, %pp, hash2members, Hm, Hids, Hcap, peersChecked, peer, cm, peers,
      leaderHash, leaderID⟩ Hsl
    ihave #Hp := BigSepL.bigSepL_lookup (Φ := fun _ p => peerAnsOk V lh.Revision' p) hx $$ Hps
    iunfold CorruptionCheck.peerAnsOk at Hp
    icases Hp with ⟨%pr, #Hpr, Hcase⟩
    iStructNamed Hpr
    icases Hcase with (⟨%Hnil, #Herr⟩ | ⟨%rv, %hd, %Hnn, #Hrv, %Hhnn, #Hhd, #HH, #HS⟩)
    · (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        wp_apply hZInt as %f1 -
        wp_apply hIDStringP $$ [leaderID] as %s1 ⟨leaderID, -⟩
        · iframe #; iframe leaderID
        wp_apply hZString as %f2 -
        iStructNamed peerInfo
        wp_apply hIDStringP $$ [] as %s2 -
        · iframe #
        wp_apply hZString as %f3 -
        wp_apply hZString as %f4 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4]
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hWarn lg _ _ $$ []
        · iframe #
        (try wp_auto)
        iframe Hsl
        isplitr
        · ipureintro; right; rfl
        iexists ids, xs, n, x
        iframe
      · exact absurd Hnil ‹_›
    · (try wp_auto)
      wp_if_destruct
      · exact absurd ‹_› Hnn
      iStructNamed Hrv
      (try wp_auto)
      wp_if_destruct
      · -- the leader's compaction revision: grouped, with the leader's hash
        rw [Hif]
        ihave #Hag := Hagree
        iunfold CorruptionCheck.hashAgree at Hag
        ihave %Heq := Hag $$ %lh.Revision' %lh.CompactRevision' %lh.Hash' %rv.Hash' HlH HH
        (try wp_auto)
        rw [← Heq]
        wp_apply (wp_map_lookup2 (K := w32) (V := GoSlice) go.uint32
          go_etcd_io.etcd.client.pkg.v3.types.IDSlice.ty m _ lh.Hash' (DFrac.own 1)) $$ Hm as Hm
        simp only [Option.isSome_some, decide_true]
        (try wp_auto)
        iStructNamed peerInfo
        (try wp_auto)
        wp_apply (wp_slice_literal (V := w64) [pr.peerInfo'.id'])
        isplitr
        · ipureintro; rfl
        iintro %one ⟨Hone, -⟩
        (try wp_auto)
        wp_apply (wp_slice_append (V := w64) ids xs _ _ (DFrac.own 1)) $$ [$Hids $Hcap $Hone] as %ids'
          ⟨Hids', Hcap', -⟩
        (try wp_auto)
        wp_apply (wp_mapInsert go.uint32) $$ Hm as Hm
        rw [GMap.insert_insert]
        (try wp_auto)
        iframe Hsl
        isplitr
        · ipureintro; left; rfl
        iexists ids', _, _, x
        iframe
      · -- another compaction revision: skipped
        wp_apply (wp_slice_literal (V := GoInterface) (l := [_, _]))
        isplitr
        · ipureintro; rfl
        iintro %asl ⟨Hasl, -⟩
        (try wp_auto)
        wp_apply (EtcdGrove.fmt.wp_Sprintf_pure wp_Sprintf
          go!"the peer's CompactRevision %d doesn't match leader's CompactRevision %d"
          [.lit go!"the peer's CompactRevision ", .dir none _root_.Perennial.fmt.verb_d,
            .lit go!" doesn't match leader's CompactRevision ", .dir none _root_.Perennial.fmt.verb_d]
          _ _ _ _ (by fmt_encode) (by fmt_fits) (.int _ _ _ _ (.int64 _) (.int _ _ _ _ (.int64 _) .nil)))
          $$ [$Hasl] as %rs -
        (try wp_auto)
        wp_apply hZInt as %f1 -
        wp_apply hIDStringP $$ [leaderID] as %s1 ⟨leaderID, -⟩
        · iframe #; iframe leaderID
        wp_apply hZString as %f2 -
        iStructNamed peerInfo
        wp_apply hIDStringP $$ [] as %s2 -
        · iframe #
        wp_apply hZString as %f3 -
        wp_apply hZString as %f4 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4]
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hWarn lg _ _ $$ []
        · iframe #
        (try wp_auto)
        iframe Hsl
        isplitr
        · ipureintro; right; rfl
        iexists ids, xs, n, x
        iframe
  iintro ⟨%ids, %xs, %n, %pp, hash2members, Hm, Hids, Hcap, peersChecked, peer, cm, peers,
      leaderHash, leaderID⟩ Hsl
  (try wp_auto)
  -- one key: the consistent branch
  wp_apply (wp_map_len (K := w32) (V := GoSlice) m _ (DFrac.own 1)) $$ Hm as Hm
  rw [GMap.insert_empty, GMap.map_size_singleton]
  (try wp_auto)
  wp_apply hHCH cm _ lh n _ $$ [] as %b -
  · iframe #
  (try wp_auto)
  iapply HΦ $$ Hsl

end proof

end EtcdGrove
end Perennial
