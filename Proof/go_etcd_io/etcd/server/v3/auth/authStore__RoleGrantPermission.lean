/-
Proof of the spec of the same name (the auth plan's S4d, 2026-10-24; nomode X-a1, 2026-11-27).
Lean-first (no Rocq counterpart). The role's message is the caller's (`roleOutX`, the write side's
read: the record's model role is the state's, sorted by (key, range end)): the fork's code keeps
the permissions off the new one's range, appends the new one and sorts by (key, range end)
(`sort.Sort(permSlice(...))`, `auth.permSlice_isSorter`); the ranges being distinct, the sorted
record's model role is the model's step, in order (`roleGrantPermissionR`, `grant_kept_eq`,
`GrantPermLemmas.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__RoleGrantPermission
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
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
      ⌜st.roles !! name = some ps ∧ rr.name = name ∧ rr.toRole = ps ∧ ps.Pairwise permLt⌝ ∗
        ownRoleX r rr := by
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
  icases Hp with ⟨%Hpn, %k, %re, %uf, %ub, -, -, #RangeEnd, -, -, -, -, #Hre, -⟩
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

/-- RoleGrantPermission uses the same locked operations with either kind of close. -/
theorem auth.authStore.RoleGrantPermission.wp_proofBatch
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_valid : auth.isValidPermissionRange.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_ByteString : zap.ByteString.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (r : Loc) (name : GoString) (w : Option PermW) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      roleGrantPermissionReqIs r name w ∗ ⌜roleKeysOk M hs⌝ ∗
      authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (roleGrantPermissionR name w) Close ∗
      ⌜stepOk M hs (roleGrantPermissionR name w)⌝ ∗ capNextM M hs (roleGrantPermissionR name w) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"RoleGrantPermission")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st M T b sc be ∗
      respOk etcdserverpb.AuthRoleGrantPermissionResponse resp err ∗
      adminOutP M hs (roleGrantPermissionR name w) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post r name w b0 sc0 be
  wp_start as ⟨#Hinv, #Hr, %Hnamelen, Hown, HWR, Hw1, Hw2, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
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
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hfl, #Hev, Hca, #Hcsn⟩
  iunfold adminBatchAt at Hbatch
  icases Hbatch with ⟨%bi, %Hbi, #HBatch⟩
  iunfold finishStep at Hfinish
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
    isplitl [Hpre]
    · iright; iframe Hpre; ipureintro; nofun
    isplitl [Hbe HT Hfl Hca]
    · iunfold authWRxU; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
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
    icases Hw' with ⟨%Hwp, %wk, %wre, %wuf, %wub, #PermType, #Key, #RangeEnd, -, -, -, #Hwk, #Hwre, -⟩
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
      isplitl [Hpre]
      · iright; iframe Hpre; ipureintro; nofun
      isplitl [Hbe HT Hfl Hca]
      · iunfold authWRxU; iframe HT Hfl Hev Hca Hcsn; iframe Hbe Hbeok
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
    icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, Hcommit, #HUnlock⟩
    subst Hti
    iunfold adminCommit at Hcommit
    iunfold authReal.batchOps at Hops
    icases Hops with ⟨#HRd, -, -, #HPutR, -, -, -, -, #HRGX⟩
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
    iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
    inext
    iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"UnsafeGetRole" ti.v)) (Val #name))
    iapply HRGX $$ %st0 %X %name HL
    inext
    iintro %rl ⟨HL, Hrl⟩
    (try wp_auto)
    wp_if_destruct
    · ihave %Hrnone := auth.roleOutX_null st0 name $$ Hrl
      (try wp_auto)
      have hout : (roleGrantPermissionR name (some w)) st0 (.err .roleNotFound) := by
        simp [roleGrantPermissionR, hvalid, Hrnone]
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
    ihave Hrl' := auth.roleOutX_some rl st0 name Hif $$ Hrl
    icases Hrl' with ⟨%ps, %rr, %Hrr, Hrm⟩
    obtain ⟨Hlook, Hrrn, Hrrp, Hsrt0⟩ := Hrr
    iunfold ownRoleX at Hrm
    icases Hrm with ⟨%rst, %rnm, %kp, %locs, %rsc, Hrp, #Hrnm, Hkp, Hkpc, %Hlocs, Hperms⟩
    ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hrp
    icases typedPointsto_split _ _ _ $$ Hrp with Hrp
    simp only [TypedPointsto.typedPointstoDef]
    iNamed Hrp
    ihave %Hkpl := ownSlice_len _ _ _ $$ Hkp
    have hzl' : locs.length = rr.perms.length := Hlocs.1
    -- the permission messages are only read from here on (the fork's code writes none)
    ihave Hperms' : |={⊤}=> [∗list] x ∈ locs.zip rr.perms, ownPermS x.1 x.2 $$ [Hperms]
    · iapply BigSepL2.bigSepL_fupd ⊤
      iapply (BigSepL.bigSepL_mono (fun {_ x} _ => ownPermX_persist ⊤ x.1 x.2)) $$ Hperms
    imod Hperms' with #Hperms'
    ihave #Hpw : □ (∀ x : Loc × PermW, ⌜x ∈ locs.zip rr.perms⌝ → ownPermS x.1 x.2) $$ []
    · iintro !> %x %Hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp Hx
      iapply (BigSepL.bigSepL_lookup (Φ := fun _ x => iprop(ownPermS (GF := GF) x.1 x.2)) hi)
      iexact Hperms'
    (try wp_auto)
    -- the loop: the pairs kept so far are those of the first `n` off `w`'s range
    let offW : Loc × PermW → Bool := fun x => !permWAt w.key w.rangeEnd x.2
    ihave IH : iprop(∃ (n : w64) (ks : GoSlice) (kl : List (Loc × PermW)) (pv : Loc),
        "i" ∷ i_ptr ↦ n ∗ "kept" ∷ kept_ptr ↦ ks ∗ "perm" ∷ perm_ptr ↦ pv ∗
        "Hkp" ∷ kp ↦* locs ∗
        "Hks" ∷ ks ↦* kl.map Prod.fst ∗ "Hksc" ∷ ownSliceCap Loc ks (DFrac.own 1) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ locs.length ∧
          kl = ((locs.zip rr.perms).take (sint.nat n)).filter offW⌝) $$ [i kept perm Hkp]
    · iexists W64 0, slice.nil, [], _
      iframe i kept perm Hkp
      simp only [List.map_nil]
      isplitr
      · iapply (ownSlice_nil (V := Loc) (DFrac.own 1))
      isplitr
      · iapply ownSliceCap_nil
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (W64 0) = 0 by rfl]; simp
    irename «as» => Has
    irename : (iprop("_" ∷ True) : IProp GF) => Hjunk
    iclear Hjunk
    wp_for IH
    wp_if_destruct
    · -- an iteration: the permission at `n`
      have Hlt : sint.nat n < locs.length := by have := Hkpl.1; word
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z kp.len := ⟨Hn.1, Hif⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      obtain ⟨lc, hlc⟩ : ∃ x, locs[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem Hlt⟩
      obtain ⟨q, hq⟩ : ∃ x, rr.perms[sint.nat n]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hzl']; exact Hlt)⟩
      have hz : (locs.zip rr.perms)[sint.nat n]? = some (lc, q) := by
        simp [List.getElem?_zip_eq_some, hlc, hq]
      wp_apply wp_load_slice_index kp (sint.Z n) locs (DFrac.own 1) lc Hn.1 $$ [Hkp] as Hkp
      · iframe; ipureintro; exact hlc
      ihave #Hq0 := Hpw $$ %(lc, q) %(List.mem_of_getElem? hz)
      ihave #Hq := ownPermS_W lc q $$ Hq0
      (try wp_auto)
      wp_apply auth.wp_permW_key lc q $$ [$Hq] as %qk #Hqk
      (try wp_auto)
      wp_apply (_root_.Perennial.bytes.wp_Equal qk wk DFrac.discard DFrac.discard q.key w.key)
        $$ [$Hqk $Hwk] as ⟨-, -⟩
      have htake : (locs.zip rr.perms).take (sint.nat (n + W64 1)) =
          (locs.zip rr.perms).take (sint.nat n) ++ [(lc, q)] := by
        rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, hz]; rfl
      by_cases hk : q.key = w.key
      · rw [decide_eq_true hk]
        (try wp_auto)
        wp_apply auth.wp_permW_rangeEnd lc q $$ [$Hq] as %qre #Hqre
        (try wp_auto)
        wp_apply (_root_.Perennial.bytes.wp_Equal qre wre DFrac.discard DFrac.discard q.rangeEnd
          w.rangeEnd) $$ [$Hqre $Hwre] as ⟨-, -⟩
        by_cases hre : q.rangeEnd = w.rangeEnd
        · -- on `w`'s range: dropped
          have hoff : permWAt w.key w.rangeEnd q = true := by simp [permWAt, hk, hre]
          rw [decide_eq_true hre]
          (try wp_auto)
          wp_for_post
          iframe
          iexists n + W64 1, ks, kl, lc
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [htake, List.filter_append, Hn.2.2]
          simp [offW, hoff]
        · -- the same key, another range end: kept
          have hoff : permWAt w.key w.rangeEnd q = false := by simp [permWAt, hre]
          rw [decide_eq_false hre]
          (try wp_auto)
          wp_apply wp_slice_literal (V := Loc) [lc]
          isplitr
          · ipureintro; rfl
          iintro %sl1 ⟨Hsl1, -⟩
          (try wp_auto)
          wp_apply (wp_slice_append ks (kl.map Prod.fst) _ [lc] (DFrac.own 1)) $$ [$Hks $Hksc $Hsl1]
            as %s2 ⟨Hs2, Hs2c, -⟩
          (try wp_auto)
          wp_for_post
          iframe
          iexists n + W64 1, s2, kl ++ [(lc, q)], lc
          iframe
          isplitl [Hs2]
          · iExactEq Hs2; simp
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [htake, List.filter_append, Hn.2.2]
          congr 1
          simp [offW, hoff]
      · -- another key: kept
        have hoff : permWAt w.key w.rangeEnd q = false := by simp [permWAt, hk]
        rw [decide_eq_false hk]
        (try wp_auto)
        wp_apply wp_slice_literal (V := Loc) [lc]
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        (try wp_auto)
        wp_apply (wp_slice_append ks (kl.map Prod.fst) _ [lc] (DFrac.own 1)) $$ [$Hks $Hksc $Hsl1]
          as %s2 ⟨Hs2, Hs2c, -⟩
        (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, s2, kl ++ [(lc, q)], lc
        iframe
        isplitl [Hs2]
        · iExactEq Hs2; simp
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [htake, List.filter_append, Hn.2.2]
        congr 1
        simp [offW, hoff]
    · -- the loop done: `kept` holds the permissions off `w`'s range
      have Hrl : rl ≠ null := by assumption
      have hnl : sint.nat n = locs.length := by have := Hkpl; word
      have hzlen : (locs.zip rr.perms).length = locs.length := by
        rw [List.length_zip, hzl', Nat.min_self]
      have hkept : kl.map Prod.snd = rr.perms.filter (fun q => !permWAt w.key w.rangeEnd q) := by
        rw [Hn.2.2, hnl, List.take_of_length_le (by omega)]
        have h2 : (List.filter offW (locs.zip rr.perms)).map Prod.snd =
            ((locs.zip rr.perms).map Prod.snd).filter (fun q => !permWAt w.key w.rangeEnd q) := by
          rw [List.filter_map]; rfl
        rw [h2, List.map_snd_zip (by omega)]
      have hklm : ∀ x, x ∈ kl → x ∈ locs.zip rr.perms := fun x h => by
        rw [Hn.2.2] at h; exact List.mem_of_mem_take (List.mem_filter.mp h).1
      have hkll : kl.length ≤ rr.perms.length := by
        rw [Hn.2.2]
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_take_le _ _) (by omega))
      (try wp_auto)
      ihave %Hnpn := typedPointsto_not_null $$ «$r0»
      imod ownPermS_freeze ⊤ «$r0_ptr» w _ wk wre _ $$ [«$r0»] with #Hnpw
      · iframe Hwk Hwre
        isplitr
        · ipureintro; exact ⟨Hnpn, Hwp.2⟩
        iexact «$r0»
      wp_apply wp_slice_literal (V := Loc) [«$r0_ptr»]
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      (try wp_auto)
      wp_apply (wp_slice_append ks (kl.map Prod.fst) _ [«$r0_ptr»] (DFrac.own 1)) $$ [$Hks $Hksc $Hsl1]
        as %s2 ⟨Hs2, Hs2c, -⟩
      (try wp_auto)
      ihave #Hsrt := auth.permSlice_isSorter s2 $$ Hpkg
      have hfst : (kl ++ [(«$r0_ptr», w)]).map Prod.fst = kl.map Prod.fst ++ [«$r0_ptr»] := by
        simp
      wp_apply +noauto (_root_.Perennial.sort.wp_Sort (interface.mk permSlice.ty #s2) (auth.permsOwn s2) permWLt
          StrictWeakOrder_permWLt (kl ++ [(«$r0_ptr», w)])) $$ [Hs2]
        as %xs' ⟨Hxs, %Hperm, %Hsorted⟩
      · iframe Hsrt
        isplitl [Hs2]
        · iunfold auth.permsOwn
          isplitl [Hs2]
          · iExactEq Hs2; rw [hfst]
          iintro !> %x %Hx
          rcases List.mem_append.mp Hx with h | h
          · iapply Hpw; ipureintro; exact hklm _ h
          · simp only [List.mem_singleton] at h; subst h; iexact Hnpw
        ipureintro
        rw [List.length_append]
        have := Hlocs.2; simp only [List.length_singleton]; omega
      wp_take_receipt as Hrc
      iunfold auth.permsOwn at Hxs
      icases Hxs with ⟨Hxs, #Hxw⟩
      imod (ownSlice_persist _ _ _) $$ Hxs with #Hxs
      have hzz : (xs'.map Prod.fst).zip (xs'.map Prod.snd) = xs' := by
        rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
      ihave Hrm : ownRole rl ({ rr with perms := xs'.map Prod.snd } : RoleRec)
        $$ [state Name KeyPermission unknownFields sizeCache]
      · iunfold ownRole
        iexists rst, rnm, s2, xs'.map Prod.fst, rsc
        iframe Hrnm Hxs
        isplitl [state Name KeyPermission unknownFields sizeCache]
        · iapply typedPointsto_combine rl _ _ Hrl
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitr
        · ipureintro; simp
        simp only
        rw [hzz]
        have hintro := BigSepL.bigSepL_intro (PROP := IProp GF) (l := xs')
          (P := iprop(□ (∀ x : Loc × PermW, ⌜x ∈ xs'⌝ → ownPermS (GF := GF) x.1 x.2)))
          (Φ := fun (_ : Nat) (x : Loc × PermW) => iprop(ownPermS (GF := GF) x.1 x.2))
          (fun k x hk => by
            iintro #H
            iapply H; ipureintro; exact List.mem_of_getElem? hk)
        iapply hintro
        iexact Hxw
      ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
      have hstep : roleGrantPermissionR name (some w) st0
          (.next (bump (putRole st0 name (grantPerms ps w)))) := by
        simp [roleGrantPermissionR, hvalid, Hlook]
      have hkeys : M.isOn = true → M ≠ .any → ∀ p ∈ grantPerms ps w, rangeValid p.key p.rangeEnd :=
        fun h1 h2 => auth.grant_keys ps w hvalid (fun p hp => Hpk st0 Hl0 h1 h2 name ps Hlook p hp)
      have hgp := auth.grant_kept_eq rr ps w kl xs' «$r0_ptr» Hrrp Hsrt0 hkept Hperm Hsorted
      have hrn : ({ rr with perms := xs'.map Prod.snd } : RoleRec).name = name := Hrrn
      generalize ({ rr with perms := xs'.map Prod.snd } : RoleRec) = rr' at hgp hrn ⊢
      wp_bind (App (Val #(methods ti.ty go!"UnsafePutRole" ti.v)) (Val #rl))
      iapply HPutR $$ %st0 %X %rl %rr' %(grantPerms ps w) %AuthSess.init [HL Hrc Hsw Hrm]
      · iframe HL Hrc Hsw Hrm; ipureintro; rw [hrn]
        exact ⟨trivial, by decide, List.length_pos_iff.2 ((stepOk_at Hok st0 Hl0).2.2.2.2 name (by rw [Hlook]; rfl)),
          Hnamelen st0 Hl0 name (by rw [Hlook]; rfl), hgp, auth.grantPerms_sorted ps w Hsrt0⟩
      inext
      iintro ⟨HL, Hsw, Hrr⟩
      (try wp_auto)
      ihave HL : Lk (putRole st0 name (grantPerms ps w)) X $$ [HL]
      · iExactEq HL; rw [hrn]
      obtain ⟨Hrevfit, Hfit, -⟩ := stepOk_at Hok st0 Hl0
      have Hfit' := (Hfit _ _ hstep rfl).1
      ihave #Hcn := capNextM_use M hs _ st0 _ Hl0 hstep $$ Hcap
      wp_apply Hcommit $$ %st %R %(putRole st0 name (grantPerms ps w)) %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
        as ⟨%rev, %Hrev, HL, Hown⟩
      · ipureintro
        refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 =>
          permKeysOk_putRole _ _ _ (Hpk st0 Hl0 h1 h2) (hkeys h1 h2), ?_⟩
        intro hM; exact absurd hM (by simp [HMon])
      have Hl1 := histLast_after M hs (putRole st0 name (grantPerms ps w)) rev
        (fun h => absurd h (by simp [HMon])) Hrev
      imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
      (try wp_auto)
      wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
        (Val #(GoInterface.ok ti)))
      icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
      iapply (h_refresh st R M ti (fun x => Lk x X)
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
      ihave Hclose := Hfinish $$ %st0 %(.next (bump (putRole st0 name (grantPerms ps w))))
        %({ (putRole st0 name (grantPerms ps w)) with revision := rev } : AuthState) %(⟨Hl0, hstep, Hl1⟩)
      wp_apply HUnlock $$ %_ %(hs ++ [bump (putRole st0 name (grantPerms ps w))]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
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
      · iunfold authWRxU; iframe HT Hfl Hev Hca Hsnap; iframe Hbe Hbeok
      isplitl [Header state sizeCache unknownFields]
      · iunfold respOk; isplitr
        · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
        · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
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

theorem auth.authStore.RoleGrantPermission.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_valid : auth.isValidPermissionRange.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_ByteString : zap.ByteString.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleGrantPermission.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r name w b0 sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, %Hnamelen, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (roleGrantPermissionR name w) b0 sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, -, Hback⟩
  iapply (auth.authStore.RoleGrantPermission.wp_proofBatch h_refresh h_valid h_String h_ByteString h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post r name w b0 sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact ⟨Hnamelen, Hok⟩
  iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe HPP Hresp
  iapply Hback $$ %b %sc HWR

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
