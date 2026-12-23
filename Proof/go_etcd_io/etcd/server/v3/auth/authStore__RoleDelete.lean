/-
Proof of the spec of the same name (the auth plan's S4b, 2026-10-24). Lean-first (no Rocq
counterpart). After the role's deletion, the loop over the state's users (`UnsafeGetAllUsers`:
each user once) puts back every user who had the role, without it (the inner loop is
`UserRevokeRole`'s); a user without it is left (`continue`). After the k-th user the state's users
are the first k names' roles filtered, the others' as they were: at the end, the model's `delRole`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.RecSize
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__RoleDelete
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_uber_org.zap.Logger__Error
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminLemmas
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

namespace auth

/-- The users after the first `k` of `names` were revoked `role`. -/
def usersAfter (us : GMap GoString User) (names : List GoString) (k : Nat) (role : GoString)
    (u' : GMap GoString User) : Prop :=
  ∀ n, u' !! n = if n ∈ names.take k then (us !! n).map (fun u => u.filter fun r => r ≠ role)
    else us !! n

theorem usersAfter_zero (us : GMap GoString User) (names : List GoString) (role : GoString) :
    usersAfter us names 0 role us := by
  intro n; simp

/-- The k-th user left unchanged (without the role). -/
theorem usersAfter_succ_same (us u' : GMap GoString User) (names : List GoString) (k : Nat)
    (role nm : GoString) (roles : User) (hnm : names[k]? = some nm) (hus : us !! nm = some roles)
    (hno : role ∉ roles) (h : usersAfter us names k role u') :
    usersAfter us names (k + 1) role u' := by
  intro n
  rw [h n, List.take_add_one, hnm, Option.toList_some]
  by_cases hn : n = nm
  · subst hn
    have hf : roles.filter (fun r => decide (r ≠ role)) = roles :=
      List.filter_eq_self.mpr (fun r hr => by
        have : r ≠ role := fun he => hno (he ▸ hr)
        simpa using this)
    have hf' : roles.filter (fun r => !decide (r = role)) = roles := by simpa using hf
    simp [hus, hf']
  · simp [List.mem_append, hn]

/-- The k-th user put back without the role. -/
theorem usersAfter_succ_put (us u' : GMap GoString User) (names : List GoString) (k : Nat)
    (role nm : GoString) (roles : User) (hnm : names[k]? = some nm) (hus : us !! nm = some roles)
    (h : usersAfter us names k role u') :
    usersAfter us names (k + 1) role
      (GMap.insert nm (roles.filter fun r => r ≠ role) u') := by
  intro n
  rw [List.take_add_one, hnm, Option.toList_some]
  by_cases hn : nm = n
  · subst hn
    simp [GMap.lookup_insert, hus]
  · rw [GMap.lookup_insert_ne _ _ hn, h n]
    have : n ≠ nm := fun he => hn he.symm
    simp [List.mem_append, this]

/-- All users seen: the model's users without the role. -/
theorem usersAfter_all (us u' : GMap GoString User) (names : List GoString) (role : GoString)
    (hmem : ∀ n, n ∈ names ↔ (us !! n).isSome) (h : usersAfter us names names.length role u') :
    u' = GMap.fmap (fun u => u.filter fun r => r ≠ role) us := by
  apply GMap.ext
  intro n
  have := h n
  rw [List.take_length] at this
  show u' !! n = _
  rw [this, GMap.lookup_fmap]
  by_cases hn : n ∈ names
  · simp [hn]
  · have : us !! n = none := by
      cases h' : us !! n with
      | none => rfl
      | some _ => exact absurd ((hmem n).mpr (by simp [h'])) hn
    simp [hn, this]

end auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- RoleDelete uses the same locked operations with either kind of close. -/
theorem auth.authStore.RoleDelete.wp_proofBatch
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (T Wb Start X : IProp GF) (Close : AuthState → IProp GF)
    (hs : List AuthState) (Pre Post : IProp GF) (r : Loc) (role : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      roleDeleteReqIs r role ∗ authOwn M hs ∗ authWRxU st M T b0 sc0 be ∗ Wb ∗ Wb ∗ adminBatchAt be M T Wb Pre Start X Post Close ∗
      Pre ∗ Start ∗ finishStep M hs (stepOf (roleDeleteF b0 role)) Close ∗
      ⌜∀ en : Bool, stepOk M hs (stepOf (roleDeleteF en role))⌝ ∗
      capNextM M hs (stepOf (roleDeleteF b0 role)) ∗
      ⌜∀ s : AuthState, histLast M hs s → ∀ n : GoString, (s.users !! n).isSome →
        n.length ≤ backend.maxKeySize⌝ }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"RoleDelete")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st M T b sc be ∗
      respOk etcdserverpb.AuthRoleDeleteResponse resp err ∗ ∃ en : Bool, ⌜en = b0⌝ ∗ enabledVerdict M en ∗
      adminOutP M hs (stepOf (roleDeleteF en role)) noExtra err (tieStep M hs b0 sc0 b sc) }} := by
  intro st R M T Wb Start X Close hs Pre Post r role en sc0 be
  wp_start as ⟨#Hinv, #Hr, Hown, HWR, Hw1, Hw2, Hbatch, Hpre, Hstart, Hfinish, %Hok, #Hcap, %Hnames⟩
  have HMon : M.isOn = true := by
    first | exact HisOn | exact stepOk_isOn (Hok false) | exact stepOk_isOn Hok
  icases authErrVar_of_init .roleNotFound $$ Hpkg with ⟨%eRNF, #HeRNF⟩
  icases authErrVar_of_init .invalidAuthMgmt $$ Hpkg with ⟨%eIAM, #HeIAM⟩
  simp only [AuthErr.var]
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, ⟨%tp, #Htp, #Htpok⟩, -, -⟩
  ihave Htpok := tokenProviderOk_F _ _ HMon $$ Htpok; iunfold tokenProviderOkF at Htpok
  icases Htpok with ⟨%Atp, %tpi, %Htpi, -, -, -, #HInval, -, -⟩
  subst Htpi
  iunfold roleDeleteReqIs at Hr
  icases Hr with ⟨%Hrnn, #HN⟩
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, HT, Hen, #Hev, Hca, #Hcsn⟩
  ihave Hen := flagAt_F _ _ _ HMon $$ Hen
  icases Hen with ⟨Hen, HenQ⟩
  iunfold adminBatchAt at Hbatch
  icases Hbatch with ⟨%bi, %Hbi, #HBatch⟩
  iunfold finishStep at Hfinish
  subst Hbi
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_join (Q := fun v => iprop(⌜v = #(decide (en = true ∧ role = go!"root"))⌝ ∗
      auth.aF go!"enabled" st ↦{DFrac.own (1 : Qp).half} en ∗ r_ptr ↦ r ∗ as_ptr ↦ st))
    at (if: _ then _ else #false) with [Hen r «as»] as ⟨%Hv, Hen, r, «as»⟩
  · cases en
    · (try wp_auto)
      iframe
      ipureintro; simp
    · (try wp_auto)
      iframe
      ipureintro; simp
  subst Hv
  wp_if_destruct
  · -- `root` with auth enabled: refused
    obtain ⟨Hen1, Hroot⟩ := Hif
    subst Hen1
    (try wp_auto)
    wp_apply h_String _ _ as %f1 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply h_Error
    · iexact Hlgnn
    (try wp_auto)
    iapply HΦ
    iexists true, sc0
    isplitl [Hpre]
    · iright; iframe Hpre; ipureintro; nofun
    isplitl [Hbe HT Hen HenQ Hca]
    · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iexists true
    isplitr
    · ipureintro; rfl
    iframe Hev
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
      simp [stepOf, roleDeleteF, rootRole, Hroot]
    simp only [outRes]
    iframe Hown
    simp only [authErrOf, AuthErr.var]; iexists eIAM; iframe HeIAM; ipureintro; rfl
  have hnr : ¬ (en = true ∧ role = rootRole) := Hif
  clear Hif
  wp_apply HBatch as %tx Htx
  icases Htx with ⟨%ti, %Hti, %Lk, %Sw, #HLock, Hops, Hcommit, #HUnlock⟩
  subst Hti
  iunfold adminCommit at Hcommit
  iunfold authReal.batchOps at Hops
  icases Hops with ⟨#HRd, #HPutU, -, -, #HDelR, -, -, -, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
  iapply HLock $$ %hs [$Hpre $Hstart $HT $Hown]
  inext
  iintro ⟨%st0, HL, Hsw, Hown, %Hl0⟩
  ihave #HRd' := HRd $$ %X
  iunfold authReaderOk at HRd'
  icases HRd' with ⟨-, #HGR, -, -, #HGA⟩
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
    have hout : (stepOf (roleDeleteF en role)) st0 (.err .roleNotFound) := by
      simp [stepOf, roleDeleteF, hnr, Hnone]
    ihave Hclose := Hfinish $$ %st0 %(.err .roleNotFound) %st0 %(⟨Hl0, hout, Hl0⟩)
    wp_apply HUnlock $$ %st0 %hs [$HL $Hclose $Hsw $Hown $Hw1 $Hw2] as ⟨HPost, HT, Hown⟩
    · ipureintro; exact Hl0
    (try wp_auto)
    iapply HΦ
    iexists en, sc0
    isplitl [HPost]
    · ileft; iexact HPost
    isplitl [Hbe HT Hen HenQ Hca]
    · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hcsn; iframe Hbe Hbeok
    isplitr
    · iunfold respOk; isplitr
      · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
      · ileft; ipureintro; rfl
    iexists en
    isplitr
    · ipureintro; rfl
    iframe Hev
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
  icases Hrole' with ⟨%ps, %rr, %Hrr, -⟩
  wp_bind (App (Val #(methods ti.ty go!"UnsafeDeleteRole" ti.v)) (Val #role))
  iapply HDelR $$ %st0 %X %role %AuthSess.init [$HL $Hrc $Hsw]
  · ipureintro; exact ⟨trivial, by decide⟩
  inext
  iintro ⟨HL, Hsw⟩
  (try wp_auto)
  obtain ⟨st1, hst1⟩ : ∃ s, s = ({ st0 with roles := GMap.delete role st0.roles } : AuthState) :=
    ⟨_, rfl⟩
  ihave HL : Lk st1 X $$ [HL]
  · rw [hst1]; iexact HL
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetAllUsers" ti.v)) (Val #()))
  iapply HGA $$ %st1 HL
  inext
  iintro %s %us %names ⟨HL, Hs, %Hus, Husers⟩
  (try wp_auto)
  obtain ⟨Huslen, Hnodup, Hmem⟩ := Hus
  irename «as» => Has
  obtain ⟨io, hio⟩ : ∃ io, io = i_ptr := ⟨_, rfl⟩
  subst hio
  -- the users loop: the first k users revoked the role
  ihave IHo : iprop(∃ (k : w64) (uv : Loc) (sk : AuthState) (ws : AuthSess),
      "i" ∷ io ↦ k ∗
      "user" ∷ user_ptr ↦ uv ∗
      "HL" ∷ Lk sk X ∗
      "Hsw" ∷ Sw ws ∗
      "%Hws" ∷ ⌜ws.users ≠ .dels⌝ ∗
      "Hs" ∷ s ↦* us ∗
      "Husers" ∷ ([∗list] x ∈ (us.zip names).drop (sint.nat k), userOut x.1 st1 x.2) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.nat k ≤ us.length ∧ sk.enabled = st1.enabled ∧
        sk.revision = st1.revision ∧ (sk.roles = st1.roles ∧ sk.noPwUsers = st1.noPwUsers ∧ sk.pws = st1.pws) ∧
        auth.usersAfter st1.users names (sint.nat k) role sk.users⌝)
    $$ [i user HL Hsw Hs Husers]
  · iexists W64 0, _, st1, _
    iframe
    isplitr
    · ipureintro; decide
    ipureintro
    exact ⟨by word, by word, rfl, rfl, ⟨rfl, rfl, rfl⟩, auth.usersAfter_zero _ _ _⟩
  wp_for IHo
  wp_if_destruct
  · -- another user
    have hlt : sint.Z k < sint.Z s.len := by
      first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
    ihave %Hsl := ownSlice_len _ _ _ $$ Hs
    have hk : sint.nat k < us.length := by rw [Hsl.1]; word
    have hkz : sint.nat k < (us.zip names).length := by
      rw [List.length_zip, ← Huslen, Nat.min_self]; exact hk
    obtain ⟨u, hu⟩ : ∃ x, us[sint.nat k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨nm, hnm⟩ : ∃ x, names[sint.nat k]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Huslen]; exact hk)⟩
    have hz : (us.zip names)[sint.nat k]'hkz = (u, nm) := by
      have : (us.zip names)[sint.nat k]? = some (u, nm) := by
        rw [List.getElem?_zip_eq_some]; exact ⟨hu, hnm⟩
      rw [List.getElem?_eq_getElem hkz, Option.some.injEq] at this; exact this
    rw [List.drop_eq_getElem_cons hkz, hz]
    irename i => Hio
    icases BigSepL.bigSepL_cons.1 $$ Husers with ⟨Hu, Husers⟩
    have Hbnd : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z s.len := ⟨Hk.1, hlt⟩
    (try wp_auto)
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index s (sint.Z k) us (DFrac.own 1) u Hk.1 $$ [$Hs] as Hs
    · iframe; ipureintro; exact hu
    (try wp_auto)
    have hnmmem : nm ∈ names := List.mem_of_getElem? hnm
    obtain ⟨roles, hlook⟩ : ∃ roles, st1.users !! nm = some roles := by
      cases h : st1.users !! nm with
      | none => have := (Hmem nm).mp hnmmem; simp [h] at this
      | some r => exact ⟨r, rfl⟩
    have hlook' : st1.users.lookup nm = some roles := hlook
    iunfold userOut at Hu
    simp only [hlook']
    icases Hu with ⟨%ur, %Hur, Hu⟩
    obtain ⟨Hurn, Hurr, Hsorted, Hunp, Hukn, Hule⟩ := Hur
    iunfold ownUser at Hu
    icases Hu with ⟨%ums, %unm, %upw, %url, %uo, %usc, Hup, #Hunm, #Hupw, #Hurl, #Huo⟩
    ihave %Hrespnn := typedPointsto_not_null _ _ _ $$ Hup
    icases typedPointsto_split _ _ _ $$ Hup with Hup
    simp only [TypedPointsto.typedPointstoDef]
    iNamed Hup
    (try wp_auto)
    obtain ⟨uu, huu⟩ : ∃ uu, uu = «$r0_ptr» := ⟨_, rfl⟩
    subst huu
    irename «$r0» => Huu
    (try (irename : (iprop("_" ∷ True) : IProp GF) => Hjunk; iclear Hjunk))
    ihave %Hrl := ownSlice_len _ _ _ $$ Hurl
    let urec : GoSlice → authpb.User := fun sl =>
      { state' := zeroValDef, Name' := unm, Password' := upw, Roles' := sl, Options' := uo,
        unknownFields' := slice.nil, sizeCache' := 0 }
    -- the roles loop (`UserRevokeRole`'s)
    ihave IH : iprop(∃ (n : w64) (rv : GoString) (sl : GoSlice),
        "i" ∷ i_ptr ↦ n ∗
        "role" ∷ role_ptr ↦ rv ∗
        "Huu" ∷ uu ↦ urec sl ∗
        "Hsl" ∷ sl ↦* ((ur.roles.take (sint.nat n)).filter (fun r => decide (r ≠ role))) ∗
        "Hslc" ∷ ownSliceCap GoString sl (DFrac.own 1) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ ur.roles.length⌝)
      $$ [i role Huu]
    · iexists W64 0, _, slice.nil
      iframe
      isplitl []
      · iapply (show ⊢ (slice.nil ↦* ((ur.roles.take (sint.nat (W64 0))).filter
            (fun r => decide (r ≠ role))) : IProp GF) from by
          rw [show List.take (sint.nat (W64 0)) ur.roles = [] from rfl, List.filter_nil]
          exact ownSlice_nil _)
      isplitl []
      · iapply ownSliceCap_nil
      ipureintro; word
    wp_for IH
    wp_if_destruct
    · -- another role
      have hlt2 : sint.Z n < sint.Z url.len := by
        first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
      have hn : sint.nat n < ur.roles.length := by rw [Hrl.1]; word
      obtain ⟨x, hx⟩ : ∃ x, ur.roles[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem hn⟩
      have Hbnd2 : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z url.len := ⟨Hn.1, hlt2⟩
      (try wp_auto)
      simp only [Hbnd2, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index url (sint.Z n) ur.roles .discard x Hn.1 $$ [$Hurl] as -
      · iframe; ipureintro; exact hx
      (try wp_auto)
      have hsucc : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      wp_if_destruct
      · -- the deleted role: skipped
        (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, x, sl
        iframe
        isplitl [Hsl]
        · have hx' : ¬ (x ≠ role) := by
            first | exact fun h => h Hif | (intro h; exact h (by simpa using Hif)) | simpa using Hif
          rw [hsucc, auth.filter_take_succ _ _ _ _ hx, if_neg hx', List.append_nil]; iexact Hsl
        ipureintro; constructor <;> word
      · -- kept
        (try wp_auto)
        wp_apply wp_slice_literal (V := GoString) [x]
        isplitr
        · ipureintro; rfl
        iintro %xs ⟨Hxs, -⟩
        (try wp_auto)
        wp_apply wp_slice_append sl _ _ [x] (DFrac.own 1) $$ [$Hsl $Hslc $Hxs] as %sl' ⟨Hsl, Hslc, -⟩
        (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, x, sl'
        iframe
        isplitl [Hsl]
        · rw [hsucc, auth.filter_take_succ _ _ _ _ hx, if_pos (show x ≠ role from Hif)]
          iExactEq Hsl
          all_goals simp
        ipureintro; constructor <;> word
    -- the roles loop is over
    have hall : sint.nat n = ur.roles.length := by
      have : ¬ sint.Z n < sint.Z url.len := by
        first | exact Hif | (intro h; apply Hif; simp [h])
      rw [Hrl.1]; word
    rw [hall, List.take_length] at *
    obtain ⟨roles', hroles'⟩ : ∃ l, l = ur.roles.filter (fun r => decide (r ≠ role)) := ⟨_, rfl⟩
    ihave Hsl : sl ↦* roles' $$ [Hsl]
    · rw [hroles']; iexact Hsl
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
    have hlen_iff := auth.filter_ne_length_eq_iff ur.roles role
    rw [← hroles'] at hlen_iff
    have hksucc : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    simp only [urec]
    (try wp_auto)
    by_cases Hif : sl.len = url.len
    · -- the user did not have the role: left
      simp only [Hif, _root_.decide_true]
      have hnot : role ∉ ur.roles := by
        apply hlen_iff.mp
        have h1 := Hsll.1; have h2 := Hrl.1
        rw [h1, h2, Hif]
      (try wp_auto)
      wp_for_post
      iframe
      iexists k + W64 1, u, sk, ws
      iframe
      isplitr
      · ipureintro; exact Hws
      isplitl [Husers]
      · rw [hksucc]; iexact Husers
      ipureintro
      refine ⟨by word, by word, Hk.2.2.1, Hk.2.2.2.1, Hk.2.2.2.2.1, ?_⟩
      rw [hksucc]
      exact auth.usersAfter_succ_same _ _ _ _ _ _ roles hnm hlook (Hurr ▸ hnot) Hk.2.2.2.2.2
    -- the user had the role: put back without it
    simp only [Hif, decide_false]
    wp_take_receipt as Hrc
    imod (ownSlice_persist _ _ _) $$ Hsl with #Hsl'
    have hsorted' : roles'.Pairwise go.GoStringLt := by
      rw [hroles']; exact (Hurr ▸ Hsorted).filter _
    have hlook0 : st0.users !! nm = some roles := by rw [hst1] at hlook; exact hlook
    have hnmlen : nm.length ≤ backend.maxKeySize := Hnames st0 Hl0 nm (by simp [hlook0])
    wp_bind (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #uu))
    iapply HPutU $$ %sk %X %uu
      %({ ur with roles := roles' } : UserRec) %ws %(sk.pws !! nm)
      [HL Hrc Hsw Huu]
    · iframe HL Hrc Hsw
      isplitl [Huu]
      · iunfold ownUser
        iexists zeroValDef, unm, upw, sl, uo, (0 : w32)
        iframe Huu Hunm Hupw Hsl' Huo
      ipureintro
      refine ⟨trivial, Hws, by rw [Hk.2.2.2.2.1.2.2]; exact Hukn, hsorted', by
          rw [Hurn]; exact List.length_pos_iff.2 ((stepOk_at (Hok true) st0 Hl0).2.2.2.1 nm (by simp [hlook0])),
        by rw [Hurn]; exact hnmlen,
        by rw [hroles']; exact userEncode_lt_filter ur _ Hule, fun x hx => ?_⟩
      rw [hroles'] at hx
      exact (stepOk_at (Hok true) st0 Hl0).2.2.1 nm roles hlook0 x (Hurr ▸ (List.mem_filter.1 hx).1)
    inext
    iintro ⟨HL, Hsw, -⟩
    (try wp_auto)
    wp_for_post
    iframe
    iexists k + W64 1, u, (putUser sk nm roles'), { ws with users := .puts }
    iframe
    isplitl [HL]
    · iExactEq HL
      rw [putUserRec_same sk ({ ur with roles := roles' } : UserRec) _
        (by show ur.noPassword = sk.noPw ur.name; unfold AuthState.noPw at Hunp ⊢; rw [Hurn, Hk.2.2.2.2.1.2.1]; exact Hunp)
        (by show _ = sk.pws !! ur.name; rw [Hurn])]
      rw [Hurn]
    isplitr
    · ipureintro; simp
    isplitl [Husers]
    · rw [hksucc]; iexact Husers
    ipureintro
    refine ⟨by word, by word, Hk.2.2.1, Hk.2.2.2.1, Hk.2.2.2.2.1, ?_⟩
    rw [hksucc, hroles']
    exact auth.usersAfter_succ_put _ _ _ _ _ _ roles hnm hlook Hk.2.2.2.2.2 |> fun h => by
      rw [Hurr] at *; exact h
  -- the users loop is over: every user revoked the role
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  have hkall : sint.nat k = names.length := by
    have : ¬ sint.Z k < sint.Z s.len := by
      first | exact Hif | (intro h; apply Hif; simp [h])
    rw [← Huslen, Hsl.1]; word
  obtain ⟨Hk0, -, Hken, Hkrev, ⟨Hkroles, Hknp, Hkpw⟩, Hkusers⟩ := Hk
  rw [hkall] at Hkusers
  have hsk : sk = delRole st0 role := by
    have hu := auth.usersAfter_all st1.users sk.users names role Hmem Hkusers
    cases sk
    simp only at Hken Hkrev Hkroles hu Hknp Hkpw
    rw [hst1] at Hken Hkrev Hkroles hu Hknp Hkpw
    simp only [delRole, Hken, Hkrev, Hkroles, hu, Hknp, Hkpw]
  subst hsk
  (try wp_auto)
  ihave %Hpk := authOwnF_last_permKeysOk M hs $$ Hown
  have hstep : roleDeleteF en role st0 = .next (bump (delRole st0 role)) := by
    simp [roleDeleteF, hnr, Hrr.1]
  obtain ⟨Hrevfit, Hfit, -⟩ := stepOk_at (Hok en) st0 Hl0
  have Hfit' := (Hfit _ _ rfl hstep).1
  ihave #Hcap1 := Hcap
  ihave #Hcn := capNextM_step M hs (roleDeleteF en role) st0 (bump (delRole st0 role)) Hl0
    (by rw [hstep]; try simp_all) $$ Hcap1
  wp_apply Hcommit $$ %st %R %(delRole st0 role) %hs %st0 [$Hpkg $Hinv $HL $Hown $Hcn]
    as ⟨%rev, %Hrev, HL, Hown⟩
  · ipureintro
    refine ⟨Hl0, rfl, Hrevfit, fun h1 h2 => permKeysOk_delRole _ _ (Hpk st0 Hl0 h1 h2), ?_⟩
    intro hM; exact absurd hM (by simp [HMon])
  have Hl1 := histLast_after M hs (delRole st0 role) rev (fun h => absurd h (by simp [HMon])) Hrev
  imod (authSnapF_of_last M _ _ Hl1) $$ Hown with ⟨Hown, #Hsnap⟩
  (try wp_auto)
  wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
    (Val #(GoInterface.ok ti)))
  icases (authOwnF_split _ _).1 $$ Hown with ⟨Hown, HshR⟩
  iapply (h_refresh st R M ti (fun x => Lk x X)
      ({ delRole st0 role with revision := rev } : AuthState) (hs ++ [bump (delRole st0 role)]))
    $$ [HL Hca Hown]
  · iframe Hpkg Hinv
    isplitl [Hca]
    · iapply (cacheHalf_of_at _ _ _) $$ Hca Hcsn
    isplitr
    · iapply HRd
    isplitl [HL]
    · iExactEq HL
      all_goals (first | rfl | simp [delRole])
    iframe Hsnap
    iframe Hown; ipureintro; exact ⟨permsFit_rev _ rev Hfit', fun _ h => by subst h; exact Hl1⟩
  inext
  iintro ⟨HL, Hca, Hown⟩
  icombine Hown HshR as Hown
  ihave Hown := (authOwnF_split _ _).2 $$ Hown
  (try wp_auto)
  wp_apply h_String _ _ as %f1 -
  (try wp_auto)
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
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
  ihave Hclose := Hfinish $$ %st0 %(.next (bump (delRole st0 role)))
    %({ (delRole st0 role) with revision := rev } : AuthState) %(⟨Hl0, hstep.symm, Hl1⟩)
  wp_apply HUnlock $$ %_ %(hs ++ [bump (delRole st0 role)]) [HL $Hclose $Hsw $Hown $Hw1 $Hw2]
    as ⟨HPost, HT, Hown⟩
  · isplitl [HL]
    · iExactEq HL
      all_goals (first | rfl | simp [delRole])
    ipureintro; exact Hl1
  (try wp_auto)
  iapply HΦ
  iexists en, ({ delRole st0 role with revision := rev } : AuthState)
  isplitl [HPost]
  · ileft; iexact HPost
  isplitl [Hbe HT Hen HenQ Hca]
  · iunfold authWRxU; rw [flagAt_ne_off _ _ _ HMon]; iframe HT Hen HenQ Hev Hca Hsnap; iframe Hbe Hbeok
  isplitl [Header state sizeCache unknownFields]
  · iunfold respOk; isplitr
    · ipureintro; exact ⟨fun h => absurd rfl h, fun _ => by assumption⟩
    · iright; iexists _, _, _; iframe Header state sizeCache unknownFields
  iexists en
  isplitr
  · ipureintro; rfl
  iframe Hev
  iunfold adminOutP
  iright
  iexists st0, (.next (bump (delRole st0 role)))
  isplitr
  · ipureintro; exact tieStep_refresh M hs _ _ sc0 _ st0 Hl0 Hl1 rfl
  isplitr
  · ipureintro; exact ⟨Hl0, hstep.symm⟩
  simp only [outRes]
  isplitl [Hown]
  · iExactEq Hown
    all_goals (first | rfl | simp [delRole])
  · ipureintro; trivial

theorem auth.authStore.RoleDelete.wp_tieB
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleDelete.specTB (GF := GF) (hG := hG) := by
  intro st R M P f T Wb hs Pre Q Post r role en sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, Hown, HWR, Hw1, Hw2, Hcs, %Hok, #Hcap, %Hnames⟩ HΦ
  icases ordinaryBatch true (fun _ => h_commitRevision) st be M P f T Wb Pre Q Post BL hs (stepOf (roleDeleteF en role)) en sc0
    $$ [$HWR $Hcs] with ⟨HWR, HB, Hpre, Hstart, Hfinish, -, Hback⟩
  iapply (auth.authStore.RoleDelete.wp_proofBatch h_refresh h_String h_Error h_Info
    st R M T Wb (ordinaryStart P f Pre Q Post BL) Post (fun _ => iprop(True))
    hs Pre Post r role en sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hstart $Hfinish $Hcap]
  · ipureintro; exact ⟨Hok, Hnames⟩
  iintro !> %resp %err ⟨%b, %sc, HPP, HWR, Hresp⟩
  iapply HΦ
  iexists b, sc
  iframe HPP Hresp
  iapply Hback $$ %b %sc HWR

theorem auth.authStore.RoleDelete.wp_tie
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleDelete.specT (GF := GF) (hG := hG) :=
  auth.authStore.RoleDelete.specT_of_TB (auth.authStore.RoleDelete.wp_tieB h_commitRevision h_refresh h_String h_Error h_Info)

theorem auth.authStore.RoleDelete.wp_proof
    (h_commitRevision : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.RoleDelete.spec (GF := GF) (hG := hG) :=
  auth.authStore.RoleDelete.spec_of_T (auth.authStore.RoleDelete.wp_tie h_commitRevision h_refresh h_String h_Error h_Info)

end proof

end EtcdGrove
end Perennial
