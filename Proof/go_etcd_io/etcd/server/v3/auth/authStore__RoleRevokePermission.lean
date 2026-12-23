/-
Proof of the spec of the same name (the auth plan's S4b, 2026-10-24). Lean-first (no Rocq
counterpart). The loop over the role's permission messages keeps those not on `[key, rangeEnd)`
(both `bytes.Equal`), in order; the model's permissions are the record's (`RoleRec.toRole`, every
type: nomode X-a4), so the kept ones are the model's without those on the range, and nothing is
removed exactly when no stored permission is on it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.RecSize
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__RoleRevokePermission
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Proof.go_etcd_io.etcd.server.v3.auth.VerdictLemmas
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Perennial.Proof.bytes
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

namespace auth

/-- Whether a wire permission is kept by the revocation of `[key, rangeEnd)`. -/
def keepW (key rangeEnd : GoString) (w : PermW) : Bool :=
  !(decide (w.key = key) && decide (w.rangeEnd = rangeEnd))

/-- A prefix one longer, filtered. -/
theorem filter_take_succ' {α : Type} (l : List α) (p : α → Bool) (x : α) (n : Nat)
    (h : l[n]? = some x) :
    (l.take (n + 1)).filter p = (l.take n).filter p ++ (if p x then [x] else []) := by
  rw [List.take_add_one, h, Option.toList_some, List.filter_append]
  cases hp : p x <;> simp [hp]

/-- The kept pairs' wire permissions are the kept wire permissions. -/
theorem map_snd_filter_zip {α β : Type} (xs : List α) (bs : List β) (p : β → Bool)
    (h : xs.length = bs.length) :
    ((xs.zip bs).filter (fun x => p x.2)).map Prod.snd = bs.filter p := by
  induction xs generalizing bs with
  | nil => cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a xs ih => cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.filter_cons]
      cases hp : p b <;> simp [ih bs h, hp]

/-- The model's permissions of the kept wire permissions: the model's without those on the
range. -/
theorem map_filter_keepW (ws : List PermW) (key rangeEnd : GoString) :
    (ws.filter (keepW key rangeEnd)).map permOfWire =
      (ws.map permOfWire).filter (fun p => decide ¬ permAt key rangeEnd p) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.filter_cons, List.map_cons]
    have hb : keepW key rangeEnd w = !decide (permAt key rangeEnd (permOfWire w)) := by
      unfold keepW
      by_cases h1 : w.key = key <;> by_cases h2 : w.rangeEnd = rangeEnd <;>
        simp [permAt, permOfWire, h1, h2]
    cases hk' : keepW key rangeEnd w <;> rw [hk'] at hb <;>
      simp [ih, List.filter_cons, ← hb]

/-- No wire permission dropped: none of the model's is on the range. -/
theorem none_on_of_all_kept (ws : List PermW) (key rangeEnd : GoString)
    (h : ∀ w ∈ ws, keepW key rangeEnd w = true) :
    ∀ p ∈ ws.map permOfWire, ¬ permAt key rangeEnd p := by
  intro p hp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
  have := h w hw
  unfold keepW at this
  show ¬ (w.key = key ∧ w.rangeEnd = rangeEnd)
  intro ⟨h1, h2⟩
  simp [h1, h2] at this

/-- A wire permission dropped: the model's on the range. -/
theorem on_of_dropped (w : PermW) (key rangeEnd : GoString) (h : keepW key rangeEnd w = false) :
    permAt key rangeEnd (permOfWire w) := by
  unfold keepW at h
  show w.key = key ∧ w.rangeEnd = rangeEnd
  simpa using h

/-- Every second component of a zip of equal lengths is in it. -/
theorem exists_mem_zip_of_mem_snd {α β : Type} (xs : List α) (bs : List β) (b : β)
    (h : xs.length = bs.length) (hb : b ∈ bs) : ∃ a, (a, b) ∈ xs.zip bs := by
  obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hb
  refine ⟨xs[i]'(by omega), ?_⟩
  rw [← hib]
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simp [List.length_zip]; omega, ?_⟩
  simp

end auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- RoleRevokePermission uses the same locked operations with either kind of close. -/
theorem auth.authStore.RoleRevokePermission.wp_proofBatch
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (r : Loc) (role key rangeEnd : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      roleRevokePermissionReqIs r role key rangeEnd ∗ ⌜roleKeysOk M hs⌝ ∗
      authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (roleRevokePermissionR role key rangeEnd) Close ∗
      ⌜stepOk M hs (roleRevokePermissionR role key rangeEnd)⌝ ∗ capNextM M hs (roleRevokePermissionR role key rangeEnd) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"RoleRevokePermission")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st M T b sc be ∗
      respOk etcdserverpb.AuthRoleRevokePermissionResponse resp err ∗
      adminOutP M hs (roleRevokePermissionR role key rangeEnd) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post r role key rangeEnd b0 sc0 be
  wp_start as ⟨#Hinv, #Hr, %Hrolelen, Hown, HWR, Hw1, Hw2, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .roleNotFound $$ Hpkg with ⟨%eRNF, #HeRNF⟩
  icases authErrVar_of_init .permissionNotGranted $$ Hpkg with ⟨%ePNG, #HePNG⟩
  simp only [AuthErr.var]
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, -, -, -⟩
  iunfold roleRevokePermissionReqIs at Hr
  icases Hr with ⟨%Hrnn, #HRole, ⟨%ks, #HKey, #Hks⟩, ⟨%res, #HRE, #Hres⟩⟩
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hfl, #Hev, Hca, #Hcsn⟩
  iunfold adminBatchAt at Hbatch
  icases Hbatch with ⟨%bi, %Hbi, #HBatch⟩
  iunfold finishStep at Hfinish
  subst Hbi
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply HBatch as %tx Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, Hcommit, #HUnlock⟩
  subst Hti
  iunfold adminCommit at Hcommit
  iunfold authReal.batchOps at Hops
  icases Hops with ⟨#HRd, -, -, #HPutR, -, -, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave #HRd' := HRd $$ %X
  iunfold authReaderOk at HRd'
  icases HRd' with ⟨-, #HGR, -, -, -⟩
  wp_take_receipt as Hrc
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetRole" ti.v)) (Val #role))
  iapply HGR $$ %st0 %role HL
  inext
  iintro %rp ⟨HL, Hrole⟩
  (try wp_auto)
  wp_if_destruct
  · -- no such role
    ihave %Hnone := roleOut_null st0 role $$ Hrole
    have hout : (roleRevokePermissionR role key rangeEnd) st0 (.err .roleNotFound) := by
      simp [roleRevokePermissionR, Hnone]
    ihave Hclose := Hfinish $$ %st0 %(.err .roleNotFound) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iunfold adminOutP
    iright
    iexists st0, (.err .roleNotFound)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      exact ⟨Hl0, hout⟩
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists eRNF; iframe HeRNF; ipureintro; rfl
  ihave Hrole' := roleOut_some _ st0 role Hif $$ Hrole
  icases Hrole' with ⟨%ps, %rr, %Hrr, Hrole⟩
  obtain ⟨Hlook, Hrrn, Hrrps, Hsrt0, Hrle⟩ := Hrr
  iunfold ownRole at Hrole
  icases Hrole with ⟨%rms, %rnm, %rkp, %pps, %rsc, Hrp, #Hrnm, #Hrkp, %Hplen, #Hperms⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hrp
  icases typedPointsto_split _ _ _ $$ Hrp with Hrp
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hrp
  (try wp_auto)
  obtain ⟨uu, huu⟩ : ∃ uu, uu = «$r0_ptr» := ⟨_, rfl⟩
  subst huu
  irename «$r0» => Huu
  irename «as» => Has
  (try (irename : (iprop("_" ∷ True) : IProp GF) => Hjunk; iclear Hjunk))
  ihave %Hkl := ownSlice_len _ _ _ $$ Hrkp
  let rrec : GoSlice → authpb.Role := fun sl =>
    { state' := zeroValDef, Name' := rnm, KeyPermission' := sl, unknownFields' := slice.nil,
      sizeCache' := 0 }
  let keepP : Loc × PermW → Bool := fun x => auth.keepW key rangeEnd x.2
  -- the permissions loop: the updated role holds the pairs kept so far
  ihave IH : iprop(∃ (n : w64) (pv : Loc) (sl : GoSlice),
      "i" ∷ i_ptr ↦ n ∗
      "perm" ∷ perm_ptr ↦ pv ∗
      "Huu" ∷ uu ↦ rrec sl ∗
      "Hsl" ∷ sl ↦* ((((pps.zip rr.perms).take (sint.nat n)).filter keepP).map Prod.fst) ∗
      "Hslc" ∷ ownSliceCap Loc sl (DFrac.own 1) ∗
      "#Hkept" ∷ ([∗list] x ∈ ((pps.zip rr.perms).take (sint.nat n)).filter keepP,
        ownPermS x.1 x.2) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ pps.length⌝)
    $$ [i perm Huu]
  · iexists W64 0, _, slice.nil
    iframe
    rw [show List.take (sint.nat (W64 0)) (pps.zip rr.perms) = [] from rfl, List.filter_nil,
      List.map_nil]
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro; word
  wp_for IH
  wp_if_destruct
  · -- another permission
    have hlt : sint.Z n < sint.Z rkp.len := by
      first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
    have hn : sint.nat n < pps.length := by rw [Hkl.1]; word
    obtain ⟨pp, hpp⟩ : ∃ x, pps[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨w, hw⟩ : ∃ x, rr.perms[sint.nat n]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hplen]; exact hn)⟩
    have hz : (pps.zip rr.perms)[sint.nat n]? = some (pp, w) := by
      rw [List.getElem?_zip_eq_some]; exact ⟨hpp, hw⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z rkp.len := ⟨Hn.1, hlt⟩
    (try wp_auto)
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index rkp (sint.Z n) pps .discard pp Hn.1 $$ [$Hrkp] as -
    · iframe; ipureintro; exact hpp
    ihave #Hpw := BigSepL.bigSepL_lookup (Φ := fun (_ : Nat) (x : Loc × PermW) =>
      ownPermS (GF := GF) x.1 x.2) (l := pps.zip rr.perms) (i := sint.nat n) (x := (pp, w)) hz
      $$ Hperms
    ihave #Hpw2 := Hpw
    iunfold ownPermS at Hpw2
    icases Hpw2 with ⟨%Hppnn, %kk, %kre, #PermType, #Key, #RangeEnd, -, -, #Hkk, #Hkre⟩
    have Hrespnn : pp ≠ null := Hppnn.1
    (try wp_auto)
    have hsucc : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    wp_apply (_root_.Perennial.bytes.wp_Equal kk ks DFrac.discard DFrac.discard w.key key)
      $$ [$Hkk $Hks] as ⟨-, -⟩
    (try wp_auto)
    -- the step's three cases: kept unless both the key and the range end match
    have hkeep_iff : keepP (pp, w) = true ↔ ¬ (w.key = key ∧ w.rangeEnd = rangeEnd) := by
      show (!(decide (w.key = key) && decide (w.rangeEnd = rangeEnd))) = true ↔ _
      by_cases h1 : w.key = key <;> by_cases h2 : w.rangeEnd = rangeEnd <;> simp [h1, h2]
    wp_if_destruct
    · -- the key matches: the range end decides
      wp_apply (_root_.Perennial.bytes.wp_Equal kre res DFrac.discard DFrac.discard w.rangeEnd rangeEnd)
        $$ [$Hkre $Hres] as ⟨-, -⟩
      (try wp_auto)
      wp_if_destruct
      · -- both match: dropped
        (try wp_auto)
        have hk : keepP (pp, w) = false := by
          cases h : keepP (pp, w)
          · rfl
          · exact absurd (hkeep_iff.mp h) (by simp)
        have hstep' : ((pps.zip rr.perms).take (sint.nat n + 1)).filter keepP =
            ((pps.zip rr.perms).take (sint.nat n)).filter keepP := by
          rw [auth.filter_take_succ' _ _ _ _ hz]; simp [hk]
        wp_for_post
        iframe
        iexists n + W64 1, pp, sl
        iframe
        isplitl [Hsl]
        · rw [hsucc, hstep']; iexact Hsl
        isplitl []
        · rw [hsucc, hstep']; iexact Hkept
        ipureintro; constructor <;> word
      · -- the range end differs: kept
        (try wp_auto)
        wp_apply wp_slice_literal (V := Loc) [pp]
        isplitr
        · ipureintro; rfl
        iintro %xs ⟨Hxs, -⟩
        (try wp_auto)
        wp_apply wp_slice_append sl _ _ [pp] (DFrac.own 1) $$ [$Hsl $Hslc $Hxs] as %sl' ⟨Hsl, Hslc, -⟩
        (try wp_auto)
        have hk : keepP (pp, w) = true := hkeep_iff.mpr (by intro h; exact Hif h.2)
        have hstep' : ((pps.zip rr.perms).take (sint.nat n + 1)).filter keepP =
            ((pps.zip rr.perms).take (sint.nat n)).filter keepP ++ [(pp, w)] := by
          rw [auth.filter_take_succ' _ _ _ _ hz, if_pos hk]
        wp_for_post
        iframe
        iexists n + W64 1, pp, sl'
        iframe
        isplitl [Hsl]
        · iExactEq Hsl
          all_goals (rw [hsucc, hstep', List.map_append]; rfl)
        isplitl []
        · rw [hsucc, hstep']; iapply BigSepL.bigSepL_snoc.2; iframe Hkept Hpw
        ipureintro; constructor <;> word
    · -- the key differs: kept
      (try wp_auto)
      wp_apply wp_slice_literal (V := Loc) [pp]
      isplitr
      · ipureintro; rfl
      iintro %xs ⟨Hxs, -⟩
      (try wp_auto)
      wp_apply wp_slice_append sl _ _ [pp] (DFrac.own 1) $$ [$Hsl $Hslc $Hxs] as %sl' ⟨Hsl, Hslc, -⟩
      (try wp_auto)
      have hk : keepP (pp, w) = true := hkeep_iff.mpr (by intro h; exact Hif h.1)
      have hstep' : ((pps.zip rr.perms).take (sint.nat n + 1)).filter keepP =
          ((pps.zip rr.perms).take (sint.nat n)).filter keepP ++ [(pp, w)] := by
        rw [auth.filter_take_succ' _ _ _ _ hz, if_pos hk]
      wp_for_post
      iframe
      iexists n + W64 1, pp, sl'
      iframe
      isplitl [Hsl]
      · iExactEq Hsl
        all_goals (rw [hsucc, hstep', List.map_append]; rfl)
      isplitl []
      · rw [hsucc, hstep']; iapply BigSepL.bigSepL_snoc.2; iframe Hkept Hpw
      ipureintro; constructor <;> word
  -- the loop is over: every permission seen
  have hzl : (pps.zip rr.perms).length = pps.length := by
    rw [List.length_zip, ← Hplen, Nat.min_self]
  have hall : sint.nat n = pps.length := by
    have := Hkl.1; word
  rw [hall, ← hzl, List.take_length] at *
  obtain ⟨kept, hkept⟩ : ∃ l, l = (pps.zip rr.perms).filter keepP := ⟨_, rfl⟩
  ihave Hsl : sl ↦* kept.map Prod.fst $$ [Hsl]
  · rw [hkept]; iexact Hsl
  ihave #Hkept : [∗list] x ∈ kept, ownPermS x.1 x.2 $$ []
  · rw [hkept]; iexact Hkept
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  have hsnd : kept.map Prod.snd = rr.perms.filter (auth.keepW key rangeEnd) := by
    rw [hkept]; exact auth.map_snd_filter_zip pps rr.perms (auth.keepW key rangeEnd) Hplen
  (try wp_auto)
  wp_if_destruct
  · -- nothing revoked: `ErrPermissionNotGranted`
    have hlen : kept.length = pps.length := by
      have h1 := Hsll.1; have h2 := Hkl.1
      first | (rw [List.length_map] at h1; word) | omega
    have hallk : ∀ w ∈ rr.perms, auth.keepW key rangeEnd w = true := by
      have hl2 : (rr.perms.filter (auth.keepW key rangeEnd)).length = rr.perms.length := by
        rw [← hsnd, List.length_map, hlen, Hplen]
      exact List.length_filter_eq_length_iff.mp hl2
    have hnone : ∀ p ∈ ps, ¬ permAt key rangeEnd p := by
      intro p hp
      exact auth.none_on_of_all_kept rr.perms key rangeEnd hallk p (by show p ∈ rr.toRole; rw [Hrrps]; exact hp)
    have hout : (roleRevokePermissionR role key rangeEnd) st0 (.err .permissionNotGranted) := by
      have hnc : ¬ ∃ p ∈ ps, permAt key rangeEnd p := fun ⟨p, hp, hpa⟩ => hnone p hp hpa
      simp only [roleRevokePermissionR, Hlook, hnc, ↓reduceIte]
    ihave Hclose := Hfinish $$ %st0 %(.err .permissionNotGranted) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iunfold adminOutP
    iright
    iexists st0, (.err .permissionNotGranted)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro
      exact ⟨Hl0, hout⟩
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists ePNG; iframe HePNG; ipureintro; rfl
  -- some permission revoked: the role put
  let rr' : RoleRec := { name := rr.name, perms := kept.map Prod.snd }
  have hps' : rr'.toRole = ps.filter (fun p => ¬ permAt key rangeEnd p) := by
    show (kept.map Prod.snd).map permOfWire = _
    rw [hsnd, auth.map_filter_keepW]; unfold RoleRec.toRole at Hrrps; rw [Hrrps]
  -- something was revoked: a stored permission is on the range
  have hsome : ∃ p ∈ ps, permAt key rangeEnd p := by
    apply Classical.byContradiction
    intro hno
    have hallk : ∀ w ∈ rr.perms, auth.keepW key rangeEnd w = true := by
      intro w hw
      cases hk : auth.keepW key rangeEnd w
      · exact absurd ⟨permOfWire w, by rw [← Hrrps]; exact List.mem_map_of_mem hw,
          auth.on_of_dropped w key rangeEnd hk⟩ hno
      · rfl
    have hl2 : kept.length = pps.length := by
      have h0 : (kept.map Prod.snd).length = rr.perms.length := by
        rw [hsnd, List.filter_eq_self.2 hallk]
      rw [List.length_map] at h0; rw [h0, Hplen]
    have h1 := Hsll.1; have h2 := Hkl.1; have h3 := Hsll.2; have h4 := Hkl.2
    rw [List.length_map] at h1
    have heq : rkp.len = sl.len := by word
    first | exact Hif heq | exact Hif heq.symm | exact Hif (by rw [heq]) | (simp [heq] at Hif)
  imod (ownSlice_persist _ _ _) $$ Hsl with #Hsl'
  wp_bind (App (Val #(methods ti.ty go!"UnsafePutRole" ti.v)) (Val #uu))
  iapply HPutR $$ %st0 %X %uu %rr' %(ps.filter (fun p => ¬ permAt key rangeEnd p)) %AuthSess.init [HL Hrc Hsw Huu]
  · iframe HL Hrc Hsw
    isplitl [Huu]
    · iunfold ownRole
      iexists zeroValDef, rnm, sl, kept.map Prod.fst, (0 : w32)
      iframe Huu Hrnm Hsl'
      isplitr
      · ipureintro; simp [rr']
      have hz : (kept.map Prod.fst).zip rr'.perms = kept := by
        show (kept.map Prod.fst).zip (kept.map Prod.snd) = kept
        rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
      rw [hz]; iexact Hkept
    ipureintro
    exact ⟨trivial, by decide, show 0 < rr.name.length by
        rw [Hrrn]; exact List.length_pos_iff.2 ((stepOk_at Hok st0 Hl0).2.2.2.2 role (by rw [Hlook]; rfl)),
      show rr.name.length ≤ _ by rw [Hrrn]; exact Hrolelen st0 Hl0 role (by rw [Hlook]; rfl), hps', Hsrt0.filter _,
      by show (roleEncode { rr with perms := kept.map Prod.snd }).length < _
         rw [hsnd]; exact roleEncode_lt_filter rr _ Hrle⟩
  inext
  iintro ⟨HL, Hsw, Huu⟩
  (try wp_auto)
  obtain ⟨ps', hps'eq⟩ : ∃ l, l = ps.filter (fun p => ¬ permAt key rangeEnd p) := ⟨_, rfl⟩
  ihave HL : Lk (putRole st0 role ps') X $$ [HL]
  · iExactEq HL; show Lk (putRole st0 rr.name _) X = _; rw [Hrrn, hps'eq]
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have hstep : roleRevokePermissionR role key rangeEnd st0 (.next (bump (putRole st0 role ps'))) := by
    simp only [roleRevokePermissionR, Hlook, hsome, ↓reduceIte, hps'eq]
  obtain ⟨Hrevfit, Hfit, -⟩ := stepOk_at Hok st0 Hl0
  have Hfit' := (Hfit _ _ hstep rfl).1
  ihave #Hcn := capNextM_use M hs _ st0 (bump (putRole st0 role ps')) Hl0 hstep $$ Hcap
  wp_apply Hcommit $$ %st %R %(putRole st0 role ps') %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
    as ⟨%rev, %Hrev, HL, Hown⟩
  · ipureintro
    refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_putRole _ _ _ (Hpk st0 Hl0 h1 h2)
      (fun p hp => Hpk st0 Hl0 h1 h2 role ps Hlook p (by rw [hps'eq] at hp; exact (List.mem_filter.mp hp).1)), ?_⟩
    intro hM; exact absurd hM (by simp [HMon])
  have Hl1 := histLast_after M hs (putRole st0 role ps') rev (fun h => absurd h (by simp [HMon])) Hrev
  imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
  (try wp_auto)
  wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
    (Val #(GoInterface.ok ti)))
  icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
  iapply (h_refresh st R M ti (fun x => Lk x X)
      ({ putRole st0 role ps' with revision := rev } : AuthState) (hs ++ [bump (putRole st0 role ps')]))
    $$ [HL Hca Hown]
  · iframe Hpkg Hinv
    isplitl [Hca]
    · iapply (cacheHalf_of_at _ _ _) $$ Hca Hcsn
    isplitr
    · iapply HRd
    isplitl [HL]
    · iExactEq HL
      all_goals rfl
    iframe Hsnap
    iframe Hown; ipureintro; exact ⟨permsFit_rev _ rev Hfit', fun _ h => by subst h; exact Hl1⟩
  inext
  iintro ⟨HL, Hca, Hown⟩
  icombine Hown HshR as Hown
  ihave Hown := (authOwnF_split _ _).2 $$ Hown
  (try wp_auto)
  wp_apply h_String _ _ as %f1 -
  (try wp_auto)
  wp_apply (wp_bytes_to_string ks key DFrac.discard) $$ [$Hks] as -
  (try wp_auto)
  wp_apply h_String _ _ as %f2 -
  (try wp_auto)
  wp_apply (wp_bytes_to_string res rangeEnd DFrac.discard) $$ [$Hres] as -
  (try wp_auto)
  wp_apply h_String _ _ as %f3 -
  (try wp_auto)
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3]
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply h_Info
  · iexact Hlgnn
  (try wp_auto)
  irename «$r0» => Hresp
  generalize «$r0_ptr» = resp at *
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hresp
  icases typedPointsto_split _ _ _ $$ Hresp with Hresp
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hresp
  (try wp_auto)
  ihave Hclose := Hfinish $$ %st0 %(.next (bump (putRole st0 role ps')))
    %({ (putRole st0 role ps') with revision := rev } : AuthState) %(⟨Hl0, hstep, Hl1⟩)
  wp_apply HUnlock $$ %_ %(hs ++ [bump (putRole st0 role ps')]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
    as ⟨HPost, HT, Hown⟩
  · isplitl [HL]
    · iExactEq HL
      all_goals rfl
    ipureintro; exact Hl1
  (try wp_auto)
  iapply HΦ
  iexists b0, ({ putRole st0 role ps' with revision := rev } : AuthState)
  isplitl [HPost]
  · ileft; iexact HPost
  isplitl [Hbe HT Hfl Hca]
  · iunfold authWRxU; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
  isplitl [Header state sizeCache unknownFields]
  · iunfold respOk; isplitr
    · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
    · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
  iunfold adminOutP
  iright
  iexists st0, (.next (bump (putRole st0 role ps')))
  isplitr
  · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
  isplitr
  · ipureintro; exact ⟨Hl0, hstep⟩
  simp only [outRes]
  isplitl [Hown]
  · iExactEq Hown
    all_goals rfl
  · ipureintro; trivial

theorem auth.authStore.RoleRevokePermission.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleRevokePermission.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r role key rangeEnd b0 sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, %Hrolelen, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (roleRevokePermissionR role key rangeEnd) b0 sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, -, Hback⟩
  iapply (auth.authStore.RoleRevokePermission.wp_proofBatch h_refresh h_String h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post r role key rangeEnd b0 sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact ⟨Hrolelen, Hok⟩
  iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe HPP Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.RoleRevokePermission.wp_tie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleRevokePermission.specT (GF := GF) (hG := hG) :=
  auth.authStore.RoleRevokePermission.specT_of_TB (auth.authStore.RoleRevokePermission.wp_tieB h_commitRevision h_refresh h_String h_Info)

theorem auth.authStore.RoleRevokePermission.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleRevokePermission.spec (GF := GF) (hG := hG) :=
  auth.authStore.RoleRevokePermission.spec_of_T (auth.authStore.RoleRevokePermission.wp_tie h_commitRevision h_refresh h_String h_Info)

end proof

end EtcdGrove
end Perennial
