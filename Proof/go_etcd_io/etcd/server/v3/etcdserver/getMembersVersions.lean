/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/getMembersVersions.lean` (#102 item 11, 2026-12-22). The local member's
entry is this build's version; `cl.Version()`, read twice, is not nil the second time if it was not the first
(`membership.verKept`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getMembersVersions
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersU
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Version
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads, whose body may `continue` or `break`**
(`getRemotePeerURLs.lean`'s `wp_slice_for_range_roc`, with a body that may also break, ending the loop in `Q`). -/
private theorem wp_slice_for_range_brk {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Q : IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, (⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1)) ∨ (⌜bv = breakVal⌝ ∗ Q) }}) -∗
    ((P vs.length ∨ Q) -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ ((P vs.length ∨ Q) -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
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
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP)
    iintro %bv Hbv
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    icases Hbv with (⟨%hbv, HP⟩ | ⟨%hbv, HQ⟩)
    · rcases hbv with hbv | hbv <;> subst hbv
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
    · subst hbv
      iapply wp_for_post_break
      iapply HΦ
      iright; iexact HQ
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ
    ileft; iexact HP

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- An entry of the members' versions, added. -/
private theorem verMembers_insert (m : Loc) (M : GMap GoString Loc) (k : GoString) (p : Loc) :
    m ↦$ (GMap.insert k p M) ∗
      (□ [∗map] _k ↦ p ∈ M, ⌜p = null⌝ ∨
        ∃ ver : go_etcd_io.etcd.api.v3.version.Versions, p ↦□ ver ∗ ⌜version.serverStrOk ver.Server'⌝) ∗
      (⌜p = null⌝ ∨ ∃ ver : go_etcd_io.etcd.api.v3.version.Versions, p ↦□ ver ∗ ⌜version.serverStrOk ver.Server'⌝) ⊢
      verMembers (GF := GF) m := by
  iintro ⟨Hm, #HM, #Hp⟩
  iunfold verMembers
  iexists GMap.insert k p M
  iframe Hm
  iapply BigSepM.bigSepM_insert_elim (Φ := fun (_ : GoString) (p : Loc) =>
    iprop(⌜p = null⌝ ∨ ∃ ver : go_etcd_io.etcd.api.v3.version.Versions, p ↦□ ver ∗
      ⌜version.serverStrOk ver.Server'⌝)) $$ Hp HM

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
attribute [-instance] pure_wp_slice_for_range in
theorem getMembersVersions.wp_proof
    (hMembers : membership.RaftCluster.Members.specU (GF := GF) (hG := hG))
    (hVer : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (hVStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hID : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hGV : getVersion.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG)) :
    getMembersVersions.spec (GF := GF) (hG := hG) := by
  intro lg cl U lid rt tmo
  wp_start as ⟨#Hlg, #Hrc, #Hpeers, #Hrt⟩
  ihave #Pmem : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨#HVer, -⟩
  ihave #Hrcg := (membership.isRaftClusterU_static cl U).1 $$ Hrc
  ihave #Hisc : membership.isRaftCluster cl $$ []
  · iunfold membership.isRaftCluster; iexists U; iexact Hrc
  wp_auto
  wp_apply (hMembers cl _ U) $$ [] as %msl ⟨%l, Hmsl, Hms, %Hvals⟩
  · iframe #
  wp_apply (wp_map_make1 (K := GoString) (V := Loc)) as %vm Hvm
  ipersist lg
  ipersist cl
  ipersist «local»
  ipersist rt
  ipersist timeout
  wp_apply (wp_slice_for_range_brk _ msl (l.map Prod.fst) (DFrac.own 1) _
    (fun j => iprop((∃ x : Loc, m_ptr ↦ x) ∗ vers_ptr ↦ vm ∗ ([∗list] p ∈ l.drop j, membership.memberOwnV p.1 p.2) ∗
      verMembers vm))
    iprop(⌜False⌝)) $$ Hmsl [m vers Hms Hvm]
  · rw [List.drop_zero]
    iframe
    iunfold verMembers
    iexists ∅
    iframe Hvm
    iapply BigSepM.bigSepM_empty.2
    itrivial
  · imodintro
    iintro %j %x %hx ⟨⟨%x0, m⟩, vers, Hms, Hvm⟩
    iunfold verMembers at Hvm
    icases Hvm with ⟨%M, Hvm, #HM⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hp).1,
      (List.getElem?_eq_some_iff.mp hp).2]
    icases Hms with ⟨Hp, Hms⟩
    iunfold membership.memberOwnV at Hp
    icases Hp with ⟨%Hpnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
    wp_auto
    by_cases hid : p.2.id = lid
    · rw [decide_eq_true hid]
      wp_auto
      wp_apply (hVer cl none) $$ [] as %v1 ⟨Hv1, -, -, #Hk⟩
      · iframe #; iunfold membership.rcVerTok; itrivial
      by_cases hv : v1 = null
      · rw [decide_eq_true hv]
        wp_auto
        ipersist «$r0»
        wp_apply hID _ _ _ $$ [Hid] as %ids ⟨Hid, -⟩
        · iframe #; iframe Hid
        wp_apply wp_mapInsert $$ Hvm with Hvm
        ileft
        isplitr
        · ipureintro; right; rfl
        iframe
        iapply verMembers_insert $$ [Hvm]
        iframe Hvm HM
        iright
        iexists _
        iframe #
        ipureintro
        exact version.serverStrOk_of_decoded (Or.inl rfl)
      · rw [decide_eq_false hv]
        wp_auto
        iunfold membership.verKept at Hk
        icases Hk with (%hk | ⟨%γcv, #Hkt⟩)
        · exact absurd hk hv
        wp_apply (hVer cl (some (γcv, true))) $$ [] as %v2 ⟨Hv2, -, %Hr2, -⟩
        · iframe #
        have hv2 : v2 ≠ null := fun h => by have := (Hr2 γcv true rfl).1 h; cases this
        icases Hv2 with (%h2 | ⟨-, %x2, #Hx2, -⟩)
        · exact absurd h2 hv2
        wp_apply hVStr v2 _ x2 $$ [] as -
        · iframe #
        ipersist «$r0»
        wp_apply hID _ _ _ $$ [Hid] as %ids ⟨Hid, -⟩
        · iframe #; iframe Hid
        wp_apply wp_mapInsert $$ Hvm with Hvm
        ileft
        isplitr
        · ipureintro; right; rfl
        iframe
        iapply verMembers_insert $$ [Hvm]
        iframe Hvm HM
        iright
        iexists _
        iframe #
        ipureintro
        exact version.serverStrOk_of_decoded (Or.inl rfl)
    · rw [decide_eq_false hid]
      wp_auto
      obtain ⟨k, hk⟩ := Hvals p (List.mem_of_getElem? hp)
      wp_apply hGV lg p.1 p.2 rt tmo $$ [Hid Hpu Hil Hnm Hcu Hpus Hcus] as %vp %err ⟨Hans, #Hid⟩
      · iframe #
        isplitl
        · iunfold membership.memberOwnV; iframe; ipureintro; exact Hpnn
        · imodintro
          iintro %u %hu
          iunfold verPeersOk at Hpeers
          iapply Hpeers $$ %k %_ %u []
          ipureintro
          exact ⟨hk, hu⟩
      iunfold verAnswer at Hans
      cases err with
      | nil =>
        wp_auto
        icases Hans with (%hvp | ⟨%ver', Hver, %hver⟩)
        · wp_apply hID _ _ _ $$ [] as %ids -
          · iframe #
          wp_apply wp_mapInsert $$ Hvm with Hvm
          ileft
          isplitr
          · ipureintro; left; rfl
          iframe
          iapply verMembers_insert $$ [Hvm]
          iframe Hvm HM
          ileft
          ipureintro; exact hvp
        · ipersist Hver
          wp_apply hID _ _ _ $$ [] as %ids -
          · iframe #
          wp_apply wp_mapInsert $$ Hvm with Hvm
          ileft
          isplitr
          · ipureintro; left; rfl
          iframe
          iapply verMembers_insert $$ [Hvm]
          iframe Hvm HM
          iright
          iexists _
          iframe #
          ipureintro; exact hver
      | ok ei =>
        wp_auto
        wp_apply hID _ _ _ $$ [] as %ids -
        · iframe #
        wp_apply hZS as %f0 -
        wp_apply hZE as %f1 -
        wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1])
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        wp_auto
        wp_apply (hWarn lg _ _) $$ []
        · iframe #
        wp_apply hID _ _ _ $$ [] as %ids -
        · iframe #
        wp_apply wp_mapInsert $$ Hvm with Hvm
        ileft
        isplitr
        · ipureintro; left; rfl
        iframe
        iapply verMembers_insert $$ [Hvm]
        iframe Hvm HM
        ileft
        ipureintro; rfl
  iintro (⟨⟨%x, m⟩, vers, -, Hvm⟩ | %Hf)
  rotate_left
  · exact Hf.elim
  wp_auto
  iapply HΦ
  iexact Hvm

end proof

end EtcdGrove
end Perennial
