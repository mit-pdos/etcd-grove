/-
Proof of the spec of the same name (the auth plan's S4d, 2026-10-24; over etcd-io/etcd#21845's code,
`notes/pr-nocrash/etcd-21845.md`). Lean-first (no Rocq counterpart). The role's message is the caller's
(`roleOutX`, the write side's read), its record as etcd keeps it (`RoleRec.wf`: sorted by key, one
permission per range). `sort.Search` finds the first permission whose key is not below the new one's
(`keyNotBelow`, monotone on the sorted record); the loop scans that key's run for the new one's range
(`scan_none` when it finds none); then either that permission's type is set in place
(`grant_set_perm`) or the new permission is appended and the permissions sorted by key
(`sort.Sort(permSlice(...))`, `auth.permSlice_isSorter`; `grant_append_perm`): either way the model's
step (`roleGrantPermissionR`) up to order, and a record as etcd keeps it (`GrantPermLemmas.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__RoleGrantPermission
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestTie
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Spec.go_etcd_io.etcd.server.v3.auth.isValidPermissionRange
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.ByteString
public import Spec.go_uber_org.zap.Logger__Info
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminLemmas
public import Proof.go_etcd_io.etcd.server.v3.auth.PermSorter
public import Perennial.Proof.sort.Link
public import Perennial.Proof.bytes.Link
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.roleOutX_null (st : AuthState) (name : GoString) :
    roleOutX (GF := GF) null st name ⊢ ⌜st.roles !! name = none⌝ := by
  unfold roleOutX
  cases h : st.roles !! name with
  | none => iintro -; ipureintro; rfl
  | some ps =>
    iintro ⟨%rr, -, Hr⟩
    iunfold ownRoleX at Hr
    icases Hr with ⟨%s1, %n, %kp, %pl, %sc, Hp, -⟩
    ihave %Hnn := typedPointsto_not_null $$ Hp
    exact absurd rfl Hnn

theorem auth.roleOutX_some (r : Loc) (st : AuthState) (name : GoString) (hnn : r ≠ null) :
    roleOutX (GF := GF) r st name ⊢ ∃ (ps : Role) (rr : RoleRec),
      ⌜st.roles !! name = some ps ∧ rr.name = name ∧ rr.toRole.Perm ps ∧ rr.wf⌝ ∗ ownRoleX r rr := by
  unfold roleOutX
  cases h : st.roles !! name with
  | none => iintro %Hn; exact absurd Hn hnn
  | some ps =>
    iintro ⟨%rr, %Hrr, Hr⟩
    iexists ps, rr
    iframe Hr
    ipureintro; exact ⟨rfl, Hrr⟩

/-- The `Key` of an owned permission message. -/
theorem auth.wp_permX_key (p : Loc) (w : PermW) :
    {{ ownPermX (GF := GF) p w }}
      (App (Val (GoInstruction (GoLoad (go.GoType.SliceType go.byte))))
        (Val #(structFieldRef authpb.Permission go!"Key" p)))
    {{ (k : GoSlice), RET #k; ownPermX p w ∗ k ↦*□ w.key }} := by
  wp_start as Hp
  iunfold ownPermX at Hp
  icases Hp with ⟨%Hpn, %st, %k, %re, %sc, Hm, #Hk, #Hre⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hm
  icases typedPointsto_split _ _ _ $$ Hm with Hm
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hm
  wp_apply (IntoValTyped.wp_load (t := go.GoType.SliceType go.byte) _ _ _) $$ Key as Key
  iapply HΦ
  iframe Hk
  iunfold ownPermX
  isplitr
  · ipureintro; exact Hpn
  iexists st, k, re, sc
  iframe Hk Hre
  iapply typedPointsto_combine p _ _ Hpn.1
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- The `RangeEnd` of an owned permission message. -/
theorem auth.wp_permX_rangeEnd (p : Loc) (w : PermW) :
    {{ ownPermX (GF := GF) p w }}
      (App (Val (GoInstruction (GoLoad (go.GoType.SliceType go.byte))))
        (Val #(structFieldRef authpb.Permission go!"RangeEnd" p)))
    {{ (k : GoSlice), RET #k; ownPermX p w ∗ k ↦*□ w.rangeEnd }} := by
  wp_start as Hp
  iunfold ownPermX at Hp
  icases Hp with ⟨%Hpn, %st, %k, %re, %sc, Hm, #Hk, #Hre⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hm
  icases typedPointsto_split _ _ _ $$ Hm with Hm
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hm
  wp_apply (IntoValTyped.wp_load (t := go.GoType.SliceType go.byte) _ _ _) $$ RangeEnd as RangeEnd
  iapply HΦ
  iframe Hre
  iunfold ownPermX
  isplitr
  · ipureintro; exact Hpn
  iexists st, k, re, sc
  iframe Hk Hre
  iapply typedPointsto_combine p _ _ Hpn.1
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- The `Key` of a read-only permission message. -/
theorem auth.wp_permW_key (p : Loc) (w : PermW) :
    {{ ownPermW (GF := GF) p w }}
      (App (Val (GoInstruction (GoLoad (go.GoType.SliceType go.byte))))
        (Val #(structFieldRef authpb.Permission go!"Key" p)))
    {{ (k : GoSlice), RET #k; k ↦*□ w.key }} := by
  wp_start as #Hp
  iunfold ownPermW at Hp
  icases Hp with ⟨%Hpn, %k, %re, %uf, %ub, -, #Key, -, -, -, -, #Hk, -⟩
  wp_apply (IntoValTyped.wp_load (t := go.GoType.SliceType go.byte) _ _ _) $$ Key as -
  iapply HΦ
  iexact Hk

/-- The `RangeEnd` of a read-only permission message. -/
theorem auth.wp_permW_rangeEnd (p : Loc) (w : PermW) :
    {{ ownPermW (GF := GF) p w }}
      (App (Val (GoInstruction (GoLoad (go.GoType.SliceType go.byte))))
        (Val #(structFieldRef authpb.Permission go!"RangeEnd" p)))
    {{ (k : GoSlice), RET #k; k ↦*□ w.rangeEnd }} := by
  wp_start as #Hp
  iunfold ownPermW at Hp
  icases Hp with ⟨%Hpn, %k, %re, %uf, %ub, -, -, #RangeEnd, -, -, -, -, #Hre⟩
  wp_apply (IntoValTyped.wp_load (t := go.GoType.SliceType go.byte) _ _ _) $$ RangeEnd as -
  iapply HΦ
  iexact Hre

/-- The `PermType` of an owned permission message set. -/
theorem auth.wp_permX_setTy (p : Loc) (w : PermW) (ty : w32) :
    {{ ownPermX (GF := GF) p w }}
      (App (Val (GoInstruction (GoStore go_etcd_io.etcd.api.v3.authpb.Permission_Type.ty)))
        (Val (PairV #(structFieldRef authpb.Permission go!"PermType" p) #ty)))
    {{ RET #(); ownPermX p { w with ty := ty } }} := by
  wp_start as Hp
  iunfold ownPermX at Hp
  icases Hp with ⟨%Hpn, %st, %k, %re, %sc, Hm, #Hk, #Hre⟩
  ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hm
  icases typedPointsto_split _ _ _ $$ Hm with Hm
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hm
  wp_apply (IntoValTyped.wp_store (t := go_etcd_io.etcd.api.v3.authpb.Permission_Type.ty) _ _ _)
    $$ PermType as PermType
  iapply HΦ
  iunfold ownPermX
  isplitr
  · ipureintro; exact Hpn
  iexists st, k, re, sc
  iframe Hk Hre
  iapply typedPointsto_combine p _ _ Hpn.1
  simp only [TypedPointsto.typedPointstoDef]
  iframe

theorem auth.authStore.RoleGrantPermission.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_valid : auth.isValidPermissionRange.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_ByteString : zap.ByteString.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleGrantPermission.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name w b0 sc0 be
  wp_start as ⟨#Hinv, #Hr, %Hnamelen, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap⟩
  ihave #Htn : auth.typeNamesOk (GF := GF) $$ []
  · iapply auth.typeNamesOk_of_init
    iPkgInit
  icases authErrVar_of_init .permissionNotGiven $$ Hpkg with ⟨%ePNG, #HePNG⟩
  icases authErrVar_of_init .invalidAuthMgmt $$ Hpkg with ⟨%eIAM, #HeIAM⟩
  icases authErrVar_of_init .roleNotFound $$ Hpkg with ⟨%eRNF, #HeRNF⟩
  simp only [AuthErr.var]
  ihave #Hsortpkg : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, -, -, -⟩
  iunfold roleGrantPermissionReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN, %pp, #HP, Hw⟩
  (try wp_auto)
  iunfold authWRxB at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hfl, #Hev, Hca, #Hcsn⟩
  ihave #Hbeok' := Hbeok
  iunfold authWBackendOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HBatch, #HFC, -⟩
  subst Hbi
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  cases w with
  | none =>
    ihave %Hpn : ⌜pp = null⌝ $$ [Hw]
    · iexact Hw
    subst Hpn
    (try wp_auto)
    iapply HΦ
    iexists b0, sc0
    isplitl [Hcs]
    · iapply csContract_noWrite $$ Hcs
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxB; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iunfold adminOutP
    iright
    ihave %Hl := authOwn_exists_last M hs $$ Hown
    obtain ⟨st0, Hl⟩ := Hl
    iexists st0, (.err .permissionNotGiven)
    isplitr
    · ipureintro; exact tieStep_same _ _ _ _
    isplitr
    · ipureintro; exact ⟨Hl, rfl⟩
    simp only [outRes, authErrOf, AuthErr.var]
    iframe Hown
    iexists ePNG; iframe HePNG; ipureintro; rfl
  | some w =>
    ihave #Hw' := Hw
    iunfold ownPermW at Hw'
    icases Hw' with ⟨%Hwp, %wk, %wre, %wuf, %wub, #PermType, #Key, #RangeEnd, -, -, -, #Hwk, #Hwre⟩
    have hpp : pp ≠ null := Hwp.1
    simp only [hpp, decide_false]
    (try wp_auto)
    (try wp_auto)
    wp_apply (h_valid wk wre w.key w.rangeEnd DFrac.discard DFrac.discard) $$ [$Hwk $Hwre]
      as %bv ⟨-, -, %Hbv⟩
    (try wp_auto)
    cases bv
    · -- an invalid range
      simp only [Bool.not_false]
      (try wp_auto)
      iapply HΦ
      iexists b0, sc0
      isplitl [Hcs]
      · iapply csContract_noWrite $$ Hcs
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRxB; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
      isplitr
      · iunfold respOk; isplitr
        · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
        · ileft; ipureintro; rfl
      iunfold adminOutP
      iright
      ihave %Hl := authOwn_exists_last M hs $$ Hown
      obtain ⟨st0, Hl⟩ := Hl
      iexists st0, (.err .invalidAuthMgmt)
      isplitr
      · ipureintro; exact tieStep_same _ _ _ _
      isplitr
      · ipureintro
        refine ⟨Hl, ?_⟩
        have hnv : ¬ rangeValid w.key w.rangeEnd := fun h => by
          have := Hbv.mpr h; cases this
        simp [roleGrantPermissionR, hnv]
      simp only [outRes, authErrOf, AuthErr.var]
      iframe Hown
      iexists eIAM; iframe HeIAM; ipureintro; rfl
    have hvalid : rangeValid w.key w.rangeEnd := Hbv.mp rfl
    simp only [Bool.not_true]
    (try wp_auto)
    wp_apply HBatch as %tx Htx
    iunfold authBatchTxOk at Htx
    icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLk⟩
    subst Hti
    ihave #HLk' := HLk
    iunfold authBatchTxLk at HLk'
    icases HLk' with ⟨#HLock, #HRd, -, -, #HPutR, -, -, -, #HUnlock, -, #HRGX⟩
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
    iapply HLock $$ %hs %Pre %Q %Post [$Hcs $HT $Hown]
    inext
    iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"UnsafeGetRole" ti.v)) (Val #name))
    iapply HRGX $$ %st0 %Post %name HL
    inext
    iintro %rl ⟨HL, Hrl⟩
    (try wp_auto)
    wp_if_destruct
    · ihave %Hrnone := auth.roleOutX_null st0 name $$ Hrl
      (try wp_auto)
      wp_apply HUnlock $$ %st0 %Post %hs [$HL $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
      · ipureintro; exact Hl0
      (try wp_auto)
      iapply HΦ
      iexists b0, sc0
      isplitl [HPost]
      · ileft; iexact HPost
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRxB; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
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
        refine ⟨Hl0, ?_⟩
        simp [roleGrantPermissionR, hvalid, Hrnone]
      simp only [outRes, authErrOf, AuthErr.var]
      iframe Hown
      iexists eRNF; iframe HeRNF; ipureintro; rfl
    ihave Hrl' := auth.roleOutX_some rl st0 name Hif $$ Hrl
    icases Hrl' with ⟨%ps, %rr, %Hrr, Hrm⟩
    obtain ⟨Hlook, Hrrn, Hrrp, Hrrwf⟩ := Hrr
    have Hrl : rl ≠ null := by assumption
    iunfold ownRoleX at Hrm
    icases Hrm with ⟨%rst, %rnm, %kp, %locs, %rsc, Hrp, #Hrnm, Hkp, Hkpc, %Hlocs, Hperms⟩
    ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hrp
    icases typedPointsto_split _ _ _ $$ Hrp with Hrp
    simp only [TypedPointsto.typedPointstoDef]
    iNamed Hrp
    ihave %Hkpl := ownSlice_len _ _ _ $$ Hkp
    have hzl' : locs.length = rr.perms.length := Hlocs.1
    (try wp_auto)
    -- `sort.Search`: the first permission whose key is not below `w`'s (the record is sorted by key)
    let fs : Int → Bool := auth.keyNotBelow rr.perms w.key
    have Hmono : _root_.Perennial.sort.IsMonoPred fs (sint.Z kp.len) :=
      auth.keyNotBelow_mono rr.perms w.key _ (by have := Hkpl.1; rw [← hzl']; word) Hrrwf.1
    wp_apply (_root_.Perennial.sort.wp_Search kp.len _ fs
        iprop(role_ptr ↦ rl ∗ structFieldRef authpb.Role go!"KeyPermission" rl ↦ kp ∗ kp ↦* locs ∗
          r_ptr ↦ r ∗ [∗list] x ∈ locs.zip rr.perms, ownPermX x.1 x.2))
      $$ [role KeyPermission Hkp r Hperms]
      as %idx ⟨⟨role, KeyPermission, Hkp, r, Hperms⟩, %Hidx0, %Hidxt, %Hidxn, %Hidxb⟩
    · iframe role KeyPermission Hkp r Hperms
      isplitr
      · ipureintro; exact Hkpl.2
      isplitl
      · iunfold _root_.Perennial.sort.predImplements
        iintro %i %Φc !> ⟨⟨role, KeyPermission, Hkp, r, Hperms⟩, %Hi⟩ HΦc
        wp_auto
        have hlt : (sint.Z i).toNat < locs.length := by
          have := Hkpl.1; word
        obtain ⟨lc, hlc⟩ : ∃ x, locs[(sint.Z i).toNat]? = some x :=
          ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨q, hq⟩ : ∃ x, rr.perms[(sint.Z i).toNat]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by rw [← hzl']; exact hlt)⟩
        have hz : (locs.zip rr.perms)[(sint.Z i).toNat]? = some (lc, q) := by
          simp [List.getElem?_zip_eq_some, hlc, hq]
        simp only [Hi, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index kp (sint.Z i) locs (DFrac.own 1) lc Hi.1 $$ [$Hkp] as Hkp
        · ipureintro; exact hlc
        ihave ⟨Hx, Hc⟩ := (BigSepL.bigSepL_lookup_acc
          (Φ := fun _ x => iprop(ownPermX (GF := GF) x.1 x.2)) hz).1 $$ Hperms
        wp_apply auth.wp_permX_key lc q $$ [$Hx] as %k ⟨Hx, #Hk⟩
        have hset : (locs.zip rr.perms).set (sint.Z i).toNat (lc, q) = locs.zip rr.perms := by
          obtain ⟨hlt', hget⟩ := List.getElem?_eq_some_iff.mp hz
          rw [← hget]; exact List.set_getElem_self hlt'
        ihave Hperms := Hc $$ %(lc, q) Hx
        rw [hset]
        (try wp_auto)
        wp_apply (_root_.Perennial.bytes.wp_Compare k wk DFrac.discard DFrac.discard q.key w.key)
          $$ [$Hk $Hwk] as ⟨-, -⟩
        (try wp_auto)
        iapply HΦc
        iframe role KeyPermission Hkp r Hperms
        ipureintro
        simp only [fs, auth.keyNotBelow, hq]
        unfold bytes.compareResult
        by_cases h1 : go.GoStringLt q.key w.key
        · rw [if_pos h1]; simp only [h1, not_true_eq_false, decide_false]; decide
        · rw [if_neg h1]; simp only [h1, not_false_eq_true, decide_true]
          by_cases h2 : q.key = w.key
          · rw [if_pos h2]; decide
          · rw [if_neg h2]; decide
      · ipureintro; exact Hmono
    have hidxle : sint.Z idx ≤ sint.Z kp.len := by
      refine Classical.byContradiction fun hc => ?_
      have := Hidxn (fun k hk => Hidxb k ⟨hk.1, by omega⟩)
      omega
    have hbelow : ∀ k q, k < sint.nat idx → rr.perms[k]? = some q → go.GoStringLt q.key w.key :=
      fun k q hk hq => auth.keyNotBelow_false rr.perms w.key k q (Hidxb k ⟨by omega, by word⟩) hq
    have habove : ∀ k q, sint.nat idx ≤ k → rr.perms[k]? = some q → ¬ go.GoStringLt q.key w.key :=
      fun k q hk hq => auth.keyNotBelow_from rr.perms w.key Hrrwf.1 (sint.Z idx) Hidx0
        (fun h => Hidxt (by have := Hkpl.1; rw [hzl'] at this; word)) k (by word) q hq
    (try wp_auto)
    -- the scan of `w`'s key's run for `w`'s range
    wp_join (Q := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (ex : w64), existing_ptr ↦ ex ∗ role_ptr ↦ rl ∗
        structFieldRef authpb.Role go!"KeyPermission" rl ↦ kp ∗ kp ↦* locs ∗ r_ptr ↦ r ∗
        ([∗list] x ∈ locs.zip rr.perms, ownPermX x.1 x.2) ∗
        ⌜(0 ≤ sint.Z ex ∧ ∃ q, rr.perms[sint.nat ex]? = some q ∧ q.key = w.key ∧ q.rangeEnd = w.rangeEnd) ∨
          (sint.Z ex < 0 ∧ ∀ q ∈ rr.perms, ¬ (q.key = w.key ∧ q.rangeEnd = w.rangeEnd))⌝))
      at next with [existing i role KeyPermission Hkp r Hperms]
      as ⟨%Hv, %ex, existing, role, KeyPermission, Hkp, r, Hperms, %Hex⟩
    · ihave IH : iprop(∃ (n e : w64), "i" ∷ i_ptr ↦ n ∗ "existing" ∷ existing_ptr ↦ e ∗
          "role" ∷ role_ptr ↦ rl ∗
          "KeyPermission" ∷ structFieldRef authpb.Role go!"KeyPermission" rl ↦ kp ∗
          "Hkp" ∷ kp ↦* locs ∗ "r" ∷ r_ptr ↦ r ∗
          "Hperms" ∷ ([∗list] x ∈ locs.zip rr.perms, ownPermX x.1 x.2) ∗
          "%Hn" ∷ ⌜sint.Z e < 0 ∧ sint.Z idx ≤ sint.Z n ∧ sint.Z n ≤ sint.Z kp.len ∧
            ∀ k q, sint.nat idx ≤ k → k < sint.nat n → rr.perms[k]? = some q →
              ¬ (q.key = w.key ∧ q.rangeEnd = w.rangeEnd)⌝) $$ [i existing role KeyPermission Hkp r Hperms]
      · iexists idx, _
        iframe
        ipureintro
        refine ⟨by word, Int.le_refl _, hidxle, fun k q h1 h2 _ => absurd h2 (by omega)⟩
      wp_for IH
      wp_if_destruct
      · -- `i` in range: the key at `i`
        have Hlt : sint.nat n < locs.length := by have := Hkpl.1; word
        have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z kp.len := ⟨by word, Hif⟩
        obtain ⟨lc, hlc⟩ : ∃ x, locs[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem Hlt⟩
        obtain ⟨q, hq⟩ : ∃ x, rr.perms[sint.nat n]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by rw [← hzl']; exact Hlt)⟩
        have hz : (locs.zip rr.perms)[sint.nat n]? = some (lc, q) := by
          simp [List.getElem?_zip_eq_some, hlc, hq]
        have hset : (locs.zip rr.perms).set (sint.nat n) (lc, q) = locs.zip rr.perms := by
          obtain ⟨hlt', hget⟩ := List.getElem?_eq_some_iff.mp hz
          rw [← hget]; exact List.set_getElem_self hlt'
        simp only [Hbnd, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index kp (sint.Z n) locs (DFrac.own 1) lc Hbnd.1 $$ [$Hkp] as Hkp
        · ipureintro; exact hlc
        ihave ⟨Hx, Hc⟩ := (BigSepL.bigSepL_lookup_acc
          (Φ := fun _ x => iprop(ownPermX (GF := GF) x.1 x.2)) hz).1 $$ Hperms
        wp_apply auth.wp_permX_key lc q $$ [$Hx] as %qk ⟨Hx, #Hqk⟩
        ihave Hperms := Hc $$ %(lc, q) Hx
        rw [hset]
        (try wp_auto)
        wp_apply (_root_.Perennial.bytes.wp_Equal qk wk DFrac.discard DFrac.discard q.key w.key)
          $$ [$Hqk $Hwk] as ⟨-, -⟩
        by_cases hk : q.key = w.key
        · rw [decide_eq_true hk]
          cleanup_bool_decide
          (try wp_auto)
          (try simp only [Hbnd, _root_.and_self, ↓reduceIte])
          wp_apply wp_load_slice_index kp (sint.Z n) locs (DFrac.own 1) lc Hbnd.1 $$ [$Hkp] as Hkp
          · ipureintro; exact hlc
          ihave ⟨Hx, Hc⟩ := (BigSepL.bigSepL_lookup_acc
            (Φ := fun _ x => iprop(ownPermX (GF := GF) x.1 x.2)) hz).1 $$ Hperms
          wp_apply auth.wp_permX_rangeEnd lc q $$ [$Hx] as %qre ⟨Hx, #Hqre⟩
          ihave Hperms := Hc $$ %(lc, q) Hx
          rw [hset]
          (try wp_auto)
          wp_apply (_root_.Perennial.bytes.wp_Equal qre wre DFrac.discard DFrac.discard q.rangeEnd
            w.rangeEnd) $$ [$Hqre $Hwre] as ⟨-, -⟩
          by_cases hre : q.rangeEnd = w.rangeEnd
          · -- `w`'s range: found, `break`
            rw [decide_eq_true hre]
            (try wp_auto)
            wp_for_post
            isplitr; · ipureintro; first | rfl | trivial
            iexists n
            iframe
            ipureintro
            left
            exact ⟨by have := Hn.2.1; word, q, hq, hk, hre⟩
          · -- another range end of `w`'s key: on
            rw [decide_eq_false hre]
            (try wp_auto)
            wp_for_post
            iframe
            iexists n + W64 1, e
            iframe
            ipureintro
            refine ⟨Hn.1, by word, by word, fun k q' h1 h2 h3 => ?_⟩
            by_cases hkn : k = sint.nat n
            · subst hkn; rw [hq] at h3; cases h3; exact fun h => hre h.2
            · exact Hn.2.2.2 k q' h1 (by word) h3
        · -- the run of `w`'s key ended: no permission on `w`'s range
          rw [decide_eq_false hk]
          cleanup_bool_decide
          (try wp_auto)
          isplitr; · ipureintro; first | rfl | trivial
          iexists e
          iframe
          ipureintro
          right
          exact ⟨Hn.1, auth.scan_none rr.perms w.key w.rangeEnd Hrrwf.1 (sint.nat idx) (sint.nat n)
            hbelow habove Hn.2.2.2 (by word) (Or.inr ⟨q, hq, hk⟩)⟩
      · -- the record's end: no permission on `w`'s range
        (try wp_auto)
        isplitr; · ipureintro; first | rfl | trivial
        iexists e
        iframe
        ipureintro
        right
        exact ⟨Hn.1, auth.scan_none rr.perms w.key w.rangeEnd Hrrwf.1 (sint.nat idx) (sint.nat n)
          hbelow habove Hn.2.2.2 (by word) (Or.inl (by have := Hkpl.1; rw [← hzl']; word))⟩
    subst Hv
    (try wp_auto)
    -- the permission on `w`'s range updated in place, or `w` appended and the record sorted
    wp_join (Q := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (kp' : GoSlice) (ls : List Loc) (ws : List PermW),
        role_ptr ↦ rl ∗ r_ptr ↦ r ∗ structFieldRef authpb.Role go!"KeyPermission" rl ↦ kp' ∗ kp' ↦*□ ls ∗
        ⌜ls.length = ws.length⌝ ∗ ([∗list] x ∈ ls.zip ws, ownPermS x.1 x.2) ∗
        ⌜({ rr with perms := ws } : RoleRec).toRole.Perm (grantPerms ps w) ∧
          ({ rr with perms := ws } : RoleRec).wf⌝))
      at next with [existing role KeyPermission Hkp Hkpc r Hperms]
      as ⟨%Hv, %kp', %ls, %ws, role, r, KeyPermission, #Hls, %Hlsl, #Hws, %Hgw⟩
    · wp_if_destruct
      · -- found: its type set in place
        obtain ⟨h0, q, hq, hqk, hqre⟩ : 0 ≤ sint.Z ex ∧ ∃ q, rr.perms[sint.nat ex]? = some q ∧
            q.key = w.key ∧ q.rangeEnd = w.rangeEnd := by
          rcases Hex with h | ⟨hneg, -⟩
          · exact h
          · exfalso; word
        have hlt : sint.nat ex < locs.length := by
          rw [hzl']; exact (List.getElem?_eq_some_iff.mp hq).1
        obtain ⟨lc, hlc⟩ : ∃ x, locs[sint.nat ex]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
        have hz : (locs.zip rr.perms)[sint.nat ex]? = some (lc, q) := by
          simp [List.getElem?_zip_eq_some, hlc, hq]
        have hb : 0 ≤ sint.Z ex ∧ sint.Z ex < sint.Z kp.len := ⟨h0, by have := Hkpl.1; word⟩
        (try wp_auto)
        (try simp only [hb, _root_.and_self, ↓reduceIte])
        (try wp_auto)
        (try simp only [hb, _root_.and_self, ↓reduceIte])
        wp_apply wp_load_slice_index kp (sint.Z ex) locs (DFrac.own 1) lc h0 $$ [$Hkp] as Hkp
        · ipureintro; exact hlc
        ihave ⟨Hx, Hc⟩ := (BigSepL.bigSepL_lookup_acc
          (Φ := fun _ x => iprop(ownPermX (GF := GF) x.1 x.2)) hz).1 $$ Hperms
        (try wp_auto)
        wp_apply +noauto auth.wp_permX_setTy lc q w.ty $$ [$Hx] as Hx
        have hqw : ({ q with ty := w.ty } : PermW) = w := by
          cases q; cases w; simp_all
        rw [hqw]
        ihave Hperms := Hc $$ %(lc, w) Hx
        rw [auth.zip_set_left locs rr.perms _ lc w hlc]
        ihave Hperms' : |={⊤}=> [∗list] x ∈ locs.zip (rr.perms.set (sint.nat ex) w), ownPermS x.1 x.2
          $$ [Hperms]
        · iapply BigSepL2.bigSepL_fupd ⊤
          iapply (BigSepL.bigSepL_mono (fun {_ x} _ => ownPermX_persist ⊤ x.1 x.2)) $$ Hperms
        imod Hperms' with #Hperms'
        imod (ownSlice_persist _ _ _) $$ Hkp with #Hkp
        (try wp_auto)
        have hgw := auth.grant_set_perm rr ps w q (sint.nat ex) Hrrp Hrrwf hq hqk hqre
        isplitr; · ipureintro; first | rfl | trivial
        iexists kp, locs, rr.perms.set (sint.nat ex) w
        iframe role r KeyPermission Hkp Hperms'
        ipureintro
        exact ⟨by rw [List.length_set]; exact hzl', hgw⟩
      · -- not found: `w` appended, the record sorted
        rcases Hex with ⟨h0, -⟩ | ⟨hneg, hnone⟩
        · exfalso; word
        (try wp_auto)
        ihave %Hnpn := typedPointsto_not_null $$ «$r0»
        imod ownPermS_freeze ⊤ «$r0_ptr» w _ wk wre _ $$ [«$r0»] with #Hnpw
        · iframe Hwk Hwre
          isplitr
          · ipureintro; exact ⟨Hnpn, Hwp.2⟩
          iexact «$r0»
        ihave Hperms' : |={⊤}=> [∗list] x ∈ locs.zip rr.perms, ownPermS x.1 x.2 $$ [Hperms]
        · iapply BigSepL2.bigSepL_fupd ⊤
          iapply (BigSepL.bigSepL_mono (fun {_ x} _ => ownPermX_persist ⊤ x.1 x.2)) $$ Hperms
        imod Hperms' with #Hperms'
        ihave #Hpw : □ (∀ x : Loc × PermW, ⌜x ∈ locs.zip rr.perms⌝ → ownPermS x.1 x.2) $$ []
        · iintro !> %x %Hx
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp Hx
          iapply (BigSepL.bigSepL_lookup (Φ := fun _ x => iprop(ownPermS (GF := GF) x.1 x.2)) hi)
          iexact Hperms'
        wp_apply wp_slice_literal (V := Loc) [«$r0_ptr»]
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        (try wp_auto)
        wp_apply (wp_slice_append kp locs _ [«$r0_ptr»] (DFrac.own 1)) $$ [$Hkp $Hkpc $Hsl1]
          as %s2 ⟨Hs2, Hs2c, -⟩
        (try wp_auto)
        ihave #Hsrt := auth.permSlice_isSorter s2 $$ Hpkg
        have hfst : (locs.zip rr.perms ++ [(«$r0_ptr», w)]).map Prod.fst = locs ++ [«$r0_ptr»] := by
          rw [List.map_append, List.map_fst_zip (by omega)]; rfl
        wp_apply +noauto (_root_.Perennial.sort.wp_Sort (interface.mk permSlice.ty #s2) (auth.permsOwn s2)
            keyLt StrictWeakOrder_keyLt (locs.zip rr.perms ++ [(«$r0_ptr», w)])) $$ [Hs2]
          as %xs' ⟨Hxs, %Hperm, %Hsorted⟩
        · iframe Hsrt
          isplitl [Hs2]
          · iunfold auth.permsOwn
            isplitl [Hs2]
            · iExactEq Hs2; rw [hfst]
            iintro !> %x %Hx
            rcases List.mem_append.mp Hx with h | h
            · iapply Hpw; ipureintro; exact h
            · simp only [List.mem_singleton] at h; subst h; iexact Hnpw
          ipureintro
          rw [List.length_append, List.length_zip, ← hzl', Nat.min_self]
          have := Hlocs.2; simp only [List.length_singleton]; omega
        iunfold auth.permsOwn at Hxs
        icases Hxs with ⟨Hxs, #Hxw⟩
        imod (ownSlice_persist _ _ _) $$ Hxs with #Hxs
        (try wp_auto)
        have hzz : (xs'.map Prod.fst).zip (xs'.map Prod.snd) = xs' := by
          rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
        have hgw := auth.grant_append_perm rr ps w locs «$r0_ptr» xs' Hrrp Hrrwf hzl' hnone Hperm Hsorted
        isplitr; · ipureintro; first | rfl | trivial
        iexists s2, xs'.map Prod.fst, xs'.map Prod.snd
        iframe role r KeyPermission Hxs
        isplitr
        · ipureintro; simp
        isplitr
        · rw [hzz]
          have hintro := BigSepL.bigSepL_intro (PROP := IProp GF) (l := xs')
            (P := iprop(□ (∀ x : Loc × PermW, ⌜x ∈ xs'⌝ → ownPermS (GF := GF) x.1 x.2)))
            (Φ := fun (_ : Nat) (x : Loc × PermW) => iprop(ownPermS (GF := GF) x.1 x.2))
            (fun k x hk => by
              iintro #H
              iapply H; ipureintro; exact List.mem_of_getElem? hk)
          iapply hintro
          iexact Hxw
        ipureintro; exact hgw
    subst Hv
    wp_take_receipt as Hrc
    -- the role's message, its permissions the step's
    ihave Hrm : ownRole rl ({ rr with perms := ws } : RoleRec)
      $$ [state Name KeyPermission unknownFields sizeCache]
    · iunfold ownRole
      iexists rst, rnm, kp', ls, rsc
      iframe Hrnm Hls
      isplitl [state Name KeyPermission unknownFields sizeCache]
      · iapply typedPointsto_combine rl _ _ Hrl
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact Hlsl
      iexact Hws
    ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
    have hstep : roleGrantPermissionR name (some w) st0
        (.next (bump (putRole st0 name (grantPerms ps w)))) := by
      simp [roleGrantPermissionR, hvalid, Hlook]
    have hkeys : M.isOn = true → M ≠ .any → ∀ p ∈ grantPerms ps w, p.key ≠ [] := fun h1 h2 =>
      auth.grant_keys ps w hvalid.1 (fun p hp => Hpk st0 Hl0 h1 h2 name ps Hlook p hp)
    obtain ⟨hgp, hgwf⟩ := Hgw
    have hrn : ({ rr with perms := ws } : RoleRec).name = name := Hrrn
    generalize ({ rr with perms := ws } : RoleRec) = rr' at hgp hgwf hrn ⊢
    wp_bind (App (Val #(methods ti.ty go!"UnsafePutRole" ti.v)) (Val #rl))
    iapply HPutR $$ %st0 %Post %rl %rr' %(grantPerms ps w) %AuthSess.init [HL Hrc Hsw Hrm]
    · iframe HL Hrc Hsw Hrm; ipureintro; rw [hrn]
      exact ⟨by decide, List.length_pos_iff.2 ((Hok st0 Hl0).2.2.2.2 name (by rw [Hlook]; rfl)),
        Hnamelen, hgp, hgwf⟩
    inext
    iintro ⟨HL, Hsw, Hrr⟩
    (try wp_auto)
    ihave HL : Lk (putRole st0 name (grantPerms ps w)) Post $$ [HL]
    · iExactEq HL; rw [hrn]
    obtain ⟨Hrevfit, Hfit, -⟩ := Hok st0 Hl0
    have Hfit' := (Hfit _ _ hstep rfl).1
    ihave #Hcn := capNextM_use M hs _ st0 _ Hl0 hstep $$ Hcap
    wp_apply (h_commitRevision st R M P f T Wb ti Lk Sw (putRole st0 name (grantPerms ps w)) Post hs st0)
      $$ [$Hinv $HLk $HL $Hown $Hcn] as ⟨%rev, %Hrev, HL, Hown⟩
    · ipureintro
      refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 =>
        permKeysOk_putRole _ _ _ (Hpk st0 Hl0 h1 h2) (hkeys h1 h2), ?_⟩
      intro hM; subst hM; exact Hl0
    have Hl1 := histLast_after M hs (putRole st0 name (grantPerms ps w)) rev
      (fun h => by subst h; exact Hl0) Hrev
    imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
    (try wp_auto)
    wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
      (Val #(GoInterface.ok ti)))
    icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
    iapply (h_refresh st R M ti (fun x => Lk x Post)
        ({ putRole st0 name (grantPerms ps w) with revision := rev } : AuthState) (hs ++ [bump (putRole st0 name (grantPerms ps w))]))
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
    ihave #Htn' := Htn
    iunfold auth.typeNamesOk at Htn'
    icases Htn' with ⟨%mp, %Mn, #Hgm, #Hmn⟩
    wp_apply h_String _ _ as %f1 -
    (try wp_auto)
    wp_apply (wp_map_lookup1 go.int32 go.string mp Mn w.ty DFrac.discard) $$ [$Hmn] as -
    (try wp_auto)
    wp_apply h_String _ _ as %f2 -
    (try wp_auto)
    wp_apply h_ByteString _ _ as %f3 -
    (try wp_auto)
    wp_apply h_ByteString _ _ as %f4 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4]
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
    wp_apply HUnlock $$ %_ %Post %(hs ++ [bump (putRole st0 name (grantPerms ps w))]) [HL $Hsw $Hown $Hw1 $Hw2]
      as ⟨HPost, HT, Hown⟩
    · isplitl [HL]
      · iExactEq HL
        all_goals rfl
      ipureintro; exact Hl1
    (try wp_auto)
    iapply HΦ
    iexists b0, ({ putRole st0 name (grantPerms ps w) with revision := rev } : AuthState)
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxB; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
    isplitl [Header]
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
      · iright; iexists _; iexact Header
    iunfold adminOutP
    iright
    iexists st0, (.next (bump (putRole st0 name (grantPerms ps w))))
    isplitr
    · ipureintro; exact tieStep_refresh M hs _ b0 sc0 _ st0 Hl0 Hl1 rfl
    isplitr
    · ipureintro; exact ⟨Hl0, hstep⟩
    simp only [outRes]
    isplitl [Hown]
    · iExactEq Hown
      all_goals rfl
    · ipureintro; trivial

theorem auth.authStore.RoleGrantPermission.wp_tie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_valid : auth.isValidPermissionRange.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_ByteString : zap.ByteString.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleGrantPermission.specT (GF := GF) (hG := hG) :=
  auth.authStore.RoleGrantPermission.specT_of_TB (auth.authStore.RoleGrantPermission.wp_tieB h_commitRevision h_refresh h_valid h_String h_ByteString h_Info)

theorem auth.authStore.RoleGrantPermission.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_valid : auth.isValidPermissionRange.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_ByteString : zap.ByteString.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleGrantPermission.spec (GF := GF) (hG := hG) :=
  auth.authStore.RoleGrantPermission.spec_of_T (auth.authStore.RoleGrantPermission.wp_tie h_commitRevision h_refresh h_valid h_String h_ByteString h_Info)

end proof

end EtcdGrove
end Perennial
