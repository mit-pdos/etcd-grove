/-
**The checks at the latest state** (the auth plan's E2r, 2026-10-26; `notes/decisions.md`, "E2r of
the auth plan"). The checks' specs (`isOpPermitted`, `IsAdminPermitted`, ...) give their verdict
at *some* recorded state per read (S3: `permVerdict`, `adminVerdict`), all a concurrent reader can
be promised. The apply thread is the store's only writer and holds the admin side's authority
(`authOwn`, S4f) between its batch transactions, so its own checks can be promised the latest state
of that authority (`histLast`): this file states and proves those variants beside the generic
specs, over the backend's read contract at the latest state (`authReadTxOk`'s second clause).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__lockedReadTx
public import Proof.go_etcd_io.etcd.server.v3.auth.VerdictLemmas
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__IsAuthEnabled
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Revision
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__isOpPermitted
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__isRangeOpPermitted
public import Spec.go_etcd_io.etcd.server.v3.auth.checkKeyInterval
public import Spec.go_etcd_io.etcd.server.v3.auth.checkKeyPoint
public import Spec.go_etcd_io.etcd.server.v3.auth.hasRootRole
public import Spec.go_uber_org.zap.ByteString
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Uint64

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `as.lockedReadTx()` for a caller holding the admin side's authority `hs` and its write token on
the current backend (`authWHeldM`; the apply thread, outside a batch): the locked read transaction
is at the latest state (`authReadTxLockedL`); the authority and the token back. The error is `nil`: the store
is not closed while there is a write token (`authShut_wHeld`; #102 item 6), so replicas do not differ. -/
abbrev auth.authStore.lockedReadTx.specL : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (hs : List auth.AuthState) (γw : auth.AuthBkNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      beRd st R M ∗ R ∗ authOwn M hs ∗ authWHeldM M γw ∗ ⌜M.isOn = true⌝ }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"lockedReadTx")) (Val #()))
  {{ (tx : GoInterface), RET (PairV #tx #GoInterface.nil); beRd st R M ∗ authReadTxLockedL tx R M hs ∗ authOwn M hs ∗
      authWHeldM M γw }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.authStore.lockedReadTx.wp_proofLatest :
    auth.authStore.lockedReadTx.specL (GF := GF) (hG := hG) := by
  intro st R M hs γw
  wp_start as ⟨#Hinv, Hrd, HR, Hown, Hw, %HMon⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold authInv at Hinv
  icases Hinv with ⟨%Hst, -, -, -, -, -, -⟩
  iunfold beRd at Hrd
  icases Hrd with ⟨Hrd, Htk⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, HP⟩
  iunfold beP at HP
  icases HP with ⟨%be, %c, Hbe, Hcl, HP⟩
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave ⟨%eS, #HeS⟩ := errStopped_get $$ Herrs
  wp_auto
  rcases c with _ | _
  rotate_left
  · -- closed: no transaction
    simp only [↓reduceIte]
    icases HP with ⟨#Hsh, #Hsci⟩
    imod (authShut_wHeldM M γw HMon) $$ Hsci Hw Hsh with Hf
    iexfalso; iexact Hf
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases HP with ⟨%γc, #Hbeok, Hcu⟩
  ihave #Hbeok' := beOkM_ok _ _ _ _ HMon $$ Hbeok
  iunfold authBackendOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HRT⟩
  subst Hbi
  wp_auto
  wp_apply HRT as %tx Htx
  ihave Htx := authReadTxOk_latest _ R M γc $$ Htx
  icases Htx with ⟨%ti, %Hti, %Hs, #HRL, #Hreads⟩
  subst Hti
  wp_auto
  wp_bind (App (Val #(methods ti.ty go!"RLock" ti.v)) (Val #()))
  iapply HRL $$ %hs %sync.rfrac %γw [HR Hown Hw Hcu]
  · iframe HR Hown Hw Hcu
  inext
  iintro ⟨%sta, Htok, #Hsnap, Hown, Hw, Hcu, %Hlast⟩
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hbe Hcl Hcu] as Hrd
  · inext; iunfold beP; iexists _, false; simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hbe Hcl; iexists γc; iframe Hbeok Hcu
  iapply HΦ
  iunfold beRd
  iframe Hrd Htk Hown Hw
  iunfold authReadTxLockedL
  iexists ti
  isplitr
  · ipureintro; rfl
  iexists sta, Hs
  iframe Htok
  iframe #
  ipureintro; exact Hlast

end proof

namespace auth

/-! ## The verdicts at the latest state (pure) -/

section pure
variable [GooseExts]

/-- **The tie of the admin side's halves to the latest state** of `hs` (the auth plan's E2r): in
`on γa`, the flag's half holds the latest state's flag, while auth is enabled the cache's half
is the latest state's cache, and always the cache's state has the latest state's permissions
(`permView`, the auth plan's E3j: every admin operation but `RoleAdd`, which adds a role without
permissions, and `AuthDisable`, which changes no user or role, refreshes the cache from the state it
commits, whatever the flag). (What the apply thread's resource is to keep across its steps: they
set the flag at `AuthEnable`/`AuthDisable` and refresh the cache from the state they commit.) -/
def latestTie (M : AuthMode) (hs : List AuthState) (b : Bool) (sc : AuthState) : Prop :=
  match M with
  | .on _ => ∀ stl, hs.getLast? = some stl →
      b = stl.enabled ∧ (b = true → sc = stl) ∧ permView sc = permView stl
  | _ => True

/-- **A permission check's verdict at the latest state** of the admin side's authority `hs` (pure;
the auth plan's E2r): in `on γa`, at the latest state `stl` a passing check is the principal
permitted there with a revision not below `stl`'s (or auth disabled), a refusing one the refusal
at `stl` in each of the four reads (`refusedV`), and `stl`'s permission keys are non-empty
(`permKeysOk`, for the bridge to the coverage, `permVerdictL_granted`); in `off` the check passes;
in `any` nothing. -/
def permVerdictL (M : AuthMode) (hs : List AuthState) (ai : AuthInfoM) (key rangeEnd : GoString)
    (op : PermType) (err : GoInterface) : Prop :=
  match M with
  | .on _ => ∀ stl, hs.getLast? = some stl →
      (err = GoInterface.nil → permitted stl ai key rangeEnd op ∧
        (stl.enabled = false ∨ stl.revision ≤ ai.rev)) ∧
      (err ≠ GoInterface.nil → refusedV ⟨stl, stl, stl, stl⟩ ai key rangeEnd op) ∧
      permKeysOk stl
  | .offN _ => err = GoInterface.nil
  | .any => True

/-- The latest verdict is exact (every request): the check passes iff the principal is permitted
at the latest state and its revision is not stale. -/
theorem permVerdictL_iff (γa : AuthNames) (hs : List AuthState) (ai : AuthInfoM)
    (key rangeEnd : GoString) (op : PermType) (err : GoInterface) (stl : AuthState)
    (hl : hs.getLast? = some stl)
    (h : permVerdictL (.on γa) hs ai key rangeEnd op err) :
    err = GoInterface.nil ↔
      permitted stl ai key rangeEnd op ∧ (stl.enabled = false ∨ stl.revision ≤ ai.rev) := by
  obtain ⟨hp, hr, -⟩ := h stl hl
  constructor
  · exact hp
  · intro ⟨hpm, hrev⟩
    refine Classical.byContradiction fun hne => ?_
    have hrf := (refusedV_diag stl ai key rangeEnd op).1 (hr hne)
    rcases hrf with hn | ⟨he, hlt⟩
    · exact hn hpm
    · rcases hrev with h1 | h1
      · rw [he] at h1; cases h1
      · omega

/-- `!as.IsAuthEnabled()` at the latest flag (`on`): the check passes, auth disabled at the latest
state. -/
theorem permVerdictL_on_disabled (γa : AuthNames) (hs : List AuthState) (sc : AuthState)
    (ai : AuthInfoM) (key rangeEnd : GoString) (op : PermType)
    (ht : latestTie (.on γa) hs false sc) (hk : ∀ stl, hs.getLast? = some stl → permKeysOk stl) :
    permVerdictL (.on γa) hs ai key rangeEnd op GoInterface.nil := by
  intro stl hl
  have he := (ht stl hl).1
  exact ⟨fun _ => ⟨Or.inl he.symm, Or.inl he.symm⟩, fun h => absurd rfl h, hk stl hl⟩

/-- A refusal at the latest state (`on`), auth enabled there, for one of `refusedV`'s reasons. -/
theorem permVerdictL_on_refused (γa : AuthNames) (hs : List AuthState) (sc : AuthState)
    (ai : AuthInfoM) (key rangeEnd : GoString) (op : PermType) (err : GoInterface)
    (herr : err ≠ GoInterface.nil) (ht : latestTie (.on γa) hs true sc)
    (hk : ∀ stl, hs.getLast? = some stl → permKeysOk stl)
    (hwhy : ∀ stl, hs.getLast? = some stl → sc = stl →
      ai.rev = 0 ∨ ai.rev < stl.revision ∨
        ∀ u, stl.users !! ai.user = some u → ¬ isRoot u ∧
          ∀ u', stl.users !! ai.user = some u' → coversX stl u' op key rangeEnd = false) :
    permVerdictL (.on γa) hs ai key rangeEnd op err := by
  intro stl hl
  obtain ⟨he, hc, -⟩ := ht stl hl
  refine ⟨fun h => absurd h herr, fun _ => ?_, hk stl hl⟩
  exact ⟨he.symm, hwhy stl hl (hc rfl)⟩

/-- A pass at the latest state (`on`): auth enabled, the token's revision not below the latest's,
the user present there, root or granted by Go's verdict there. -/
theorem permVerdictL_on_pass (γa : AuthNames) (hs : List AuthState) (sc : AuthState)
    (ai : AuthInfoM) (key rangeEnd : GoString) (op : PermType)
    (ht : latestTie (.on γa) hs true sc) (hk : ∀ stl, hs.getLast? = some stl → permKeysOk stl)
    (hok : ∀ stl, hs.getLast? = some stl → sc = stl →
      ai.rev ≠ 0 ∧ stl.revision ≤ ai.rev ∧ ∃ u, stl.users !! ai.user = some u ∧
        (isRoot u ∨ coversX stl u op key rangeEnd = true)) :
    permVerdictL (.on γa) hs ai key rangeEnd op GoInterface.nil := by
  intro stl hl
  obtain ⟨-, hc, -⟩ := ht stl hl
  obtain ⟨h0, hrev, u, hu, hcov⟩ := hok stl hl (hc rfl)
  exact ⟨fun _ => ⟨Or.inr ⟨h0, u, hu, hcov⟩, Or.inr hrev⟩, fun h => absurd rfl h, hk stl hl⟩

/-- The cache's refusal at `stl`: Go's verdict refuses every user of the name. -/
theorem cacheVerdictP_false (stl : AuthState) (user k e : GoString)
    (pt : go_etcd_io.etcd.api.v3.authpb.Permission_Type)
    (hc : cacheVerdictP stl user k e pt false) (u' : User) (hu : stl.users !! user = some u') :
    coversX stl u' (permOp pt) k e = false := by
  cases hcov : coversX stl u' (permOp pt) k e
  · rfl
  · cases hc.2 ⟨u', hu, hcov⟩

/-- The cache's pass at `stl`: Go's verdict grants the user. -/
theorem cacheVerdictP_true (stl : AuthState) (user k e : GoString)
    (pt : go_etcd_io.etcd.api.v3.authpb.Permission_Type)
    (hc : cacheVerdictP stl user k e pt true) (u : User) (hu : stl.users !! user = some u) :
    coversX stl u (permOp pt) k e = true := by
  obtain ⟨u', hu', hcov⟩ := hc.1 rfl
  rw [hu] at hu'; cases hu'
  exact hcov

end pure

/-! ## Why a check refused, at the latest state (error reasons, 2026-12-22) -/

section refusal
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Why `isOpPermitted` refused the principal `ai` the permission `op` on `[key, rangeEnd)` at the state `st`**
(persistent; `auth/store.go:868-906` at the pin, in its order): auth is on, and the error is `ErrUserEmpty` at the
revision `0`; `ErrAuthOldRevision` at a revision below the store's; or `ErrPermissionDenied` at a current revision, the
user absent, or without the root role and refused by Go's verdict (`coversX`). -/
def permRefusedAt (st : AuthState) (ai : AuthInfoM) (key rangeEnd : GoString) (op : PermType)
    (err : GoInterface) : IProp GF :=
  iprop(⌜st.enabled = true⌝ ∗
    ((authErrOf .userEmpty err ∗ ⌜ai.rev = 0⌝) ∨
     (authErrOf .authOldRevision err ∗ ⌜ai.rev ≠ 0 ∧ ai.rev < st.revision⌝) ∨
     (authErrOf .permissionDenied err ∗ ⌜ai.rev ≠ 0 ∧ st.revision ≤ ai.rev ∧
        ∀ u, st.users !! ai.user = some u → ¬ isRoot u ∧ coversX st u op key rangeEnd = false⌝)))

instance permRefusedAt_persistent (st : AuthState) (ai : AuthInfoM) (key rangeEnd : GoString) (op : PermType)
    (err : GoInterface) : Persistent (permRefusedAt (GF := GF) st ai key rangeEnd op err) := by
  unfold permRefusedAt; infer_instance

/-- **The refusal half of a check's verdict at the latest state** of `hs` (`permVerdictL`'s, the error named;
persistent): in `on γa`, an error is the store's refusal at the latest state (`permRefusedAt`). -/
def permRefusalL (M : AuthMode) (hs : List AuthState) (ai : AuthInfoM) (key rangeEnd : GoString)
    (op : PermType) (err : GoInterface) : IProp GF :=
  match M with
  | .on _ => iprop(□ ∀ stl : AuthState, ⌜hs.getLast? = some stl ∧ err ≠ GoInterface.nil⌝ →
      permRefusedAt stl ai key rangeEnd op err)
  | _ => iprop(True)

instance permRefusalL_persistent (M : AuthMode) (hs : List AuthState) (ai : AuthInfoM) (key rangeEnd : GoString)
    (op : PermType) (err : GoInterface) : Persistent (permRefusalL (GF := GF) M hs ai key rangeEnd op err) := by
  unfold permRefusalL; cases M <;> infer_instance

/-- A check that passed has no error to explain. -/
theorem permRefusalL_nil (M : AuthMode) (hs : List AuthState) (ai : AuthInfoM) (key rangeEnd : GoString)
    (op : PermType) : ⊢ permRefusalL (GF := GF) M hs ai key rangeEnd op GoInterface.nil := by
  cases M with
  | on γa => unfold permRefusalL; iintro !> %stl %h; exact absurd rfl h.2
  | _ => unfold permRefusalL; itrivial

theorem permRefusalL_userEmpty (M : AuthMode) (hs : List AuthState) (sc : AuthState) (ai : AuthInfoM)
    (key rangeEnd : GoString) (op : PermType) (err : GoInterface) (ht : latestTie M hs true sc)
    (h0 : ai.rev = 0) : authErrOf .userEmpty err ⊢ permRefusalL (GF := GF) M hs ai key rangeEnd op err := by
  cases M with
  | on γa =>
    unfold permRefusalL permRefusedAt
    iintro #He !> %stl %h
    isplitr
    · ipureintro; exact (ht stl h.1).1.symm
    · ileft; iframe He; ipureintro; exact h0
  | _ => unfold permRefusalL; iintro -; itrivial

theorem permRefusalL_oldRev (M : AuthMode) (hs : List AuthState) (sc : AuthState) (ai : AuthInfoM)
    (key rangeEnd : GoString) (op : PermType) (err : GoInterface) (ht : latestTie M hs true sc)
    (hr : ∀ γa, M = .on γa → ∀ stl, hs.getLast? = some stl → ai.rev ≠ 0 ∧ ai.rev < stl.revision) :
    authErrOf .authOldRevision err ⊢ permRefusalL (GF := GF) M hs ai key rangeEnd op err := by
  cases M with
  | on γa =>
    unfold permRefusalL permRefusedAt
    iintro #He !> %stl %h
    isplitr
    · ipureintro; exact (ht stl h.1).1.symm
    · iright; ileft; iframe He; ipureintro; exact hr γa rfl stl h.1
  | _ => unfold permRefusalL; iintro -; itrivial

theorem permRefusalL_denied (M : AuthMode) (hs : List AuthState) (sc : AuthState) (ai : AuthInfoM)
    (key rangeEnd : GoString) (op : PermType) (err : GoInterface) (ht : latestTie M hs true sc)
    (hd : ∀ γa, M = .on γa → ∀ stl, hs.getLast? = some stl → sc = stl → ai.rev ≠ 0 ∧ stl.revision ≤ ai.rev ∧
      ∀ u, stl.users !! ai.user = some u → ¬ isRoot u ∧ coversX stl u op key rangeEnd = false) :
    authErrOf .permissionDenied err ⊢ permRefusalL (GF := GF) M hs ai key rangeEnd op err := by
  cases M with
  | on γa =>
    unfold permRefusalL permRefusedAt
    iintro #He !> %stl %h
    isplitr
    · ipureintro; exact (ht stl h.1).1.symm
    · iright; iright; iframe He; ipureintro
      exact hd γa rfl stl h.1 ((ht stl h.1).2.1 rfl)
  | _ => unfold permRefusalL; iintro -; itrivial

end refusal

end auth

/-! ## The checks' specs at the latest state -/

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `as.IsAuthEnabled()` for a caller holding the admin side's half of the flag at `b` (`flagAt`):
it returns `b` (the guard's half agrees), with the mode's verdict. -/
abbrev auth.authStore.IsAuthEnabled.specL : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      enabledRd st M ∗ flagAt st M b }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"IsAuthEnabled")) (Val #()))
  {{ (en : Bool), RET #en; enabledRd st M ∗ flagAt st M b ∗ enabledVerdict M en ∗ ⌜en = b⌝ }}

/-- `as.isRangeOpPermitted(user, key, rangeEnd, pt)` for a caller holding the admin side's half of
the cache at the state `sc` (`cacheAt`): the verdict at `sc` (`cacheVerdictP`; the guard's map is
the admin side's). Not in the off modes (#89 1d.2: off, `cacheAt` is `True`; its one caller,
`isOpPermitted`, calls it only once `IsAuthEnabled` returned `true`). -/
abbrev auth.authStore.isRangeOpPermitted.specL : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (sc : auth.AuthState) (user : GoString)
    (key re : GoSlice) (k e : GoString) (dk de : DFrac)
    (pt : go_etcd_io.etcd.api.v3.authpb.Permission_Type),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      cacheRd st M ∗ cacheAt st M sc ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ ⌜permTypOk pt⌝ ∗
      ⌜sint.Z key.len < 2 ^ 63 - 1⌝ ∗ ⌜M.isOn = true⌝ }}
    (App (App (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"isRangeOpPermitted"))
      (Val #user)) (Val #key)) (Val #re)) (Val #pt))
  {{ (b : Bool), RET #b; cacheRd st M ∗ cacheAt st M sc ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗
      ⌜cacheVerdictP sc user k e pt b⌝ }}

/-- `as.isOpPermitted(...)` on the apply thread: with the admin side's authority `hs`, its halves of
the flag (at `b`) and of the cache (at `sc`) tied to the latest state (`latestTie`), the verdict is
the latest state's (`permVerdictL`); the resources back. -/
abbrev auth.authStore.isOpPermitted.specL : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (hs : List auth.AuthState) (γw : auth.AuthBkNames) (b : Bool)
    (sc : auth.AuthState) (info : AuthInfo) (key re : GoSlice) (k e : List w8) (dk de : DFrac)
    (pt : go_etcd_io.etcd.api.v3.authpb.Permission_Type),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      authRd st R M ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ ⌜permTypOk pt⌝ ∗
      ⌜sint.Z key.len < 2 ^ 63 - 1⌝ ∗ authOwn M hs ∗ authWHeldM M γw ∗ flagAt st M b ∗ cacheAt st M sc ∗
      ⌜latestTie M hs b sc⌝ }}
    (App (App (App (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"isOpPermitted"))
      (Val #info.Username')) (Val #info.Revision')) (Val #key)) (Val #re)) (Val #pt))
  {{ (err : GoInterface), RET #err; authRd st R M ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ authErrIs err ∗
      authOwn M hs ∗ authWHeldM M γw ∗ flagAt st M b ∗ cacheAt st M sc ∗
      ⌜permVerdictL M hs (authInfoM info) k e (permOp pt) err⌝ ∗
      permRefusalL M hs (authInfoM info) k e (permOp pt) err }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `IsAuthEnabled` answered `true`: not an off mode. -/
theorem enabledVerdict_true_ne_off (M : AuthMode) :
    enabledVerdict (GF := GF) M true ⊢ ⌜M.isOn = true⌝ := by
  cases M with
  | offN _ => unfold enabledVerdict; iintro %H; cases H
  | any => iintro -; ipureintro; rfl
  | on γa => iintro -; ipureintro; rfl

theorem auth.authStore.IsAuthEnabled.wp_proofLatest :
    auth.authStore.IsAuthEnabled.specL (GF := GF) (hG := hG) := by
  intro st R M b
  wp_start as ⟨#Hinv, Hrd, Hfl⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold authInv at Hinv
  icases Hinv with ⟨%Hst, -, -, -, -, -, -⟩
  iunfold enabledRd at Hrd
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, HP⟩
  iunfold enabledP at HP
  icases HP with ⟨%b', Hb, #Hv, Hg⟩
  ihave ⟨%Heq, Hb, Hfl⟩ := flagAt_agree st M _ b b' $$ Hv Hb Hfl
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg] as Hrd
  · inext; iunfold enabledP; iexists b'; iframe Hb Hg; iexact Hv
  iapply HΦ
  iunfold enabledRd
  subst Heq
  iframe Hrd Hfl Hv
  ipureintro; rfl

theorem auth.authStore.isRangeOpPermitted.wp_proofLatest
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_checkKeyInterval : auth.checkKeyInterval.spec (GF := GF) (hG := hG))
    (h_checkKeyPoint : auth.checkKeyPoint.spec (GF := GF) (hG := hG)) :
    auth.authStore.isRangeOpPermitted.specL (GF := GF) (hG := hG) := by
  intro st R M sc user key re k e dk de pt
  wp_start as ⟨#Hinv, Hrd, Hca, Hk, He, %Hpt, %Hlen, %HMon⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  iunfold authInv at Hinv
  icases Hinv with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, -, -, -⟩
  ihave %Hle := ownSlice_len _ _ _ $$ He
  have he0 := adt.slice_len_eq_zero Hle
  iunfold cacheRd at Hrd
  ihave Hca := cacheAt_F _ _ _ HMon $$ Hca
  icases Hca with ⟨%mp', %Mp', Hmp', #HM', #Hof, Hq⟩
  iunfold cacheOf at Hof
  icases Hof with ⟨%Hdom, #Hall⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, HP⟩
  iunfold cacheP at HP
  icases HP with ⟨%mp, %Mp, Hmp, #HM, #Hok, HgM⟩
  icombine Hmp Hmp' gives %Heq
  subst Heq
  ihave %HMeq := ownMap_agree mp _ _ Mp Mp' $$ [$HM $HM']
  subst HMeq
  (try wp_auto)
  wp_apply wp_map_lookup2 go.string _ mp Mp user $$ HM as -
  cases HMu : Mp !! user with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, decide_false, Bool.not_false]
    wp_auto
    wp_apply h_String _ _ as %f -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply h_Error
    · iexact Hlgnn
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hmp HgM] as Hrd
    · inext; iunfold cacheP; iexists mp, Mp; iframe Hmp HM Hok HgM
    iapply HΦ
    iunfold cacheRd
    iframe Hrd Hk He
    isplitl [Hmp' Hq]
    · iapply cacheAt_of_F _ _ _ HMon; iexists mp, Mp; iframe Hmp' HM Hq; iunfold cacheOf; iframe Hall
      ipureintro; exact Hdom
    ipureintro; exact cacheVerdictP_absent sc Mp user k e pt Hdom HMu
  | some p =>
    ihave #Hent := BigSepM.bigSepM_lookup (Φ := fun (u : GoString) (p : Loc) =>
        iprop(∃ Lr Lw, permsAt p Lr Lw ∗ ⌜cacheEntryIs sc u Lr Lw⌝)) HMu $$ Hall
    icases Hent with ⟨%Lr, %Lw, #Hp, %Hent⟩
    simp only [Option.isSome_some, _root_.decide_true, Bool.not_true, Option.getD_some]
    wp_auto
    wp_if_destruct
    · -- a point: `rangeEnd` empty
      rw [he0] at Hif
      wp_apply (h_checkKeyPoint lg p Lr Lw key k dk pt) $$ [$Hp $Hk] as %b ⟨Hk, %Hb⟩
      · ipureintro; exact ⟨Hpt, Hlen⟩
      (try wp_auto)
      wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hmp HgM] as Hrd
      · inext; iunfold cacheP; iexists mp, Mp; iframe Hmp HM Hok HgM
      iapply HΦ
      iunfold cacheRd
      iframe Hrd Hk He
      isplitl [Hmp' Hq]
      · iapply cacheAt_of_F _ _ _ HMon; iexists mp, Mp; iframe Hmp' HM Hq; iunfold cacheOf; iframe Hall
        ipureintro; exact Hdom
      ipureintro
      exact cacheVerdictP_entry sc user k e pt b Lr Lw Hpt Hent ⟨fun _ => Hb, fun h => absurd Hif h⟩
    · rw [he0] at Hif
      wp_apply (h_checkKeyInterval lg p Lr Lw key re k e dk de pt) $$ [$Hp $Hk $He]
        as %b ⟨Hk, He, %Hb⟩
      · ipureintro; exact Hpt
      (try wp_auto)
      wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hmp HgM] as Hrd
      · inext; iunfold cacheP; iexists mp, Mp; iframe Hmp HM Hok HgM
      iapply HΦ
      iunfold cacheRd
      iframe Hrd Hk He
      isplitl [Hmp' Hq]
      · iapply cacheAt_of_F _ _ _ HMon; iexists mp, Mp; iframe Hmp' HM Hq; iunfold cacheOf; iframe Hall
        ipureintro; exact Hdom
      ipureintro
      exact cacheVerdictP_entry sc user k e pt b Lr Lw Hpt Hent ⟨fun h => absurd h Hif, fun _ => Hb⟩

end proof

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- The latest state of `hs` in the mode `on`, unique. -/
theorem histLast_on_unique (γa : AuthNames) (hs : List AuthState) (a b : AuthState)
    (ha : histLast (.on γa) hs a) (hb : hs.getLast? = some b) : a = b := by
  have h : hs.getLast? = some a := ha
  rw [h] at hb; cases hb; rfl

theorem auth.authStore.isOpPermitted.wp_proofLatest
    (h_IsAuthEnabled : auth.authStore.IsAuthEnabled.specL (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_Uint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (h_ByteString : zap.ByteString.spec (GF := GF) (hG := hG))
    (h_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (h_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_hasRootRole : auth.hasRootRole.spec (GF := GF) (hG := hG))
    (h_lockedReadTx : auth.authStore.lockedReadTx.specL (GF := GF) (hG := hG))
    (h_isRangeOpPermitted : auth.authStore.isRangeOpPermitted.specL (GF := GF) (hG := hG)) :
    auth.authStore.isOpPermitted.specL (GF := GF) (hG := hG) := by
  intro st R M hs γw b sc info key re k e dk de pt
  wp_start as ⟨#Hinv, Hrd, Hk, He, %Hpt, %Hlen, Hown, Hw, Hfl, Hca, %Htie⟩
  iunfold authRd at Hrd
  icases Hrd with ⟨Hen, Hcr, Hbr, HR⟩
  ihave %Hkeys := authOwn_last_permKeysOk M hs $$ Hown
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave Hai : (authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨#HeUE, #HeUNF, #HePD, #HeOR, #HeIT, -, -⟩
  ihave #HeUE' := HeUE
  iunfold authErrVar at HeUE'
  icases HeUE' with ⟨%eUE, #HeUEa, -⟩
  ihave #HePD' := HePD
  iunfold authErrVar at HePD'
  icases HePD' with ⟨%ePD, #HePDa, -⟩
  ihave #HeOR' := HeOR
  iunfold authErrVar at HeOR'
  icases HeOR' with ⟨%eOR, #HeORa, -⟩
  ihave #HoUE : authErrOf (GF := GF) .userEmpty (GoInterface.ok eUE) $$ []
  · iunfold authErrOf; iexists eUE; simp only [AuthErr.var]; iframe HeUEa
  ihave #HoPD : authErrOf (GF := GF) .permissionDenied (GoInterface.ok ePD) $$ []
  · iunfold authErrOf; iexists ePD; simp only [AuthErr.var]; iframe HePDa
  ihave #HoOR : authErrOf (GF := GF) .authOldRevision (GoInterface.ok eOR) $$ []
  · iunfold authErrOf; iexists eOR; simp only [AuthErr.var]; iframe HeORa
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, -, -, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (h_IsAuthEnabled st R M b) $$ [$Hinv $Hen $Hfl] as %en ⟨Hen, Hfl, #Hev, %Hen_b⟩
  subst Hen_b
  cases en
  · wp_auto
    iapply HΦ
    iunfold authRd
    iframe
    isplitl []
    · iunfold authErrIs; ileft; ipureintro; rfl
    isplitl []
    · ipureintro
      cases M with
      | on γa =>
        exact permVerdictL_on_disabled γa hs sc _ _ _ _ Htie
          (fun stl hl => Hkeys stl hl rfl (by nofun))
      | offN _ => rfl
      | any => trivial
    · iapply (permRefusalL_nil M hs (authInfoM info) k e (permOp pt))
  ihave %Hnoff := enabledVerdict_true_ne_off M $$ Hev
  wp_auto
  wp_if_destruct
  · iapply HΦ
    iunfold authRd
    iframe
    isplitl []
    · iunfold authErrIs
      iright
      iexists ErrUserEmpty, eUE
      iframe HeUEa
      ipureintro; simp
    isplitl []
    · ipureintro
      cases M with
      | on γa =>
        refine permVerdictL_on_refused γa hs sc _ _ _ _ _ (fun h => by cases h) Htie
          (fun stl hl => Hkeys stl hl rfl (by nofun)) ?_
        intro stl _ _
        left; unfold authInfoM; simp only; rw [Hif]; rfl
      | offN _ => cases Hnoff
      | any => trivial
    · iapply (permRefusalL_userEmpty M hs sc (authInfoM info) k e (permOp pt) (GoInterface.ok eUE) Htie
        (by unfold authInfoM; simp only; rw [Hif]; rfl)) $$ HoUE
  have h0 : uint.nat info.Revision' ≠ 0 := fun h => Hif (by word)
  wp_apply (h_Revision st R M (some hs)) $$ [$Hinv Hown] as %cur ⟨Hown, -, %Hcur⟩
  · iunfold authOwnOpt; iexact Hown
  iunfold authOwnOpt at Hown
  (try wp_auto)
  wp_if_destruct
  · wp_apply h_Uint64 _ _ as %f1 -
    wp_apply h_Uint64 _ _ as %f2 -
    wp_apply h_ByteString _ _ as %f3 -
    (try wp_auto)
    wp_apply h_ZError _ as %f4 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply h_Warn
    · iexact Hlgnn
    iapply HΦ
    iunfold authRd
    iframe
    isplitl []
    · iunfold authErrIs
      iright
      iexists ErrAuthOldRevision, eOR
      iframe HeORa
      ipureintro; simp
    isplitl []
    · ipureintro
      cases M with
      | on γa =>
        refine permVerdictL_on_refused γa hs sc _ _ _ _ _ (fun h => by cases h) Htie
          (fun stl hl => Hkeys stl hl rfl (by nofun)) ?_
        intro stl hl _
        right; left
        have hc := Hcur hs stl rfl hl (by nofun)
        unfold authInfoM; simp only
        rw [← hc]; word
      | offN _ => cases Hnoff
      | any => trivial
    · iapply (permRefusalL_oldRev M hs sc (authInfoM info) k e (permOp pt) (GoInterface.ok eOR) Htie ?_) $$ HoOR
      intro γa hM stl hl
      subst hM
      have hc := Hcur hs stl rfl hl (by nofun)
      refine ⟨h0, ?_⟩
      unfold authInfoM; simp only
      rw [← hc]; word
  have hcur : uint.nat cur ≤ uint.nat info.Revision' := by word
  wp_apply (h_lockedReadTx st R M hs γw) $$ [$Hinv $Hbr $HR $Hown $Hw] as %tx ⟨Hbr, Htx, Hown, Hw⟩
  · ipureintro; exact Hnoff
  iunfold authReadTxLockedL at Htx
  icases Htx with ⟨%ti, %Hti, Htx⟩
  subst Hti
  icases Htx with ⟨%sta, %Hs, Htok, -, %Hsta, #Hreads⟩
  iunfold authTxReads at Hreads
  icases Hreads with ⟨#Hrds, #HRU⟩
  iunfold authReaderOk at Hrds
  icases Hrds with ⟨#HUG, -, -, -, -⟩
  wp_auto
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetUser" ti.v)) (Val #info.Username'))
  iapply HUG $$ Htok
  inext
  iintro %u ⟨Htok, Hu⟩
  wp_auto
  wp_if_destruct
  · ihave %Hnone := userOut_null sta info.Username' $$ Hu
    wp_apply h_String _ _ as %f -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply h_Error
    · iexact Hlgnn
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
    iapply HRU $$ Htok
    inext
    iintro HR
    (try wp_auto)
    iapply HΦ
    iunfold authRd
    iframe
    isplitl []
    · iunfold authErrIs
      iright
      iexists ErrPermissionDenied, ePD
      iframe HePDa
      ipureintro; simp
    isplitl []
    · ipureintro
      cases M with
      | on γa =>
        refine permVerdictL_on_refused γa hs sc _ _ _ _ _ (fun h => by cases h) Htie
          (fun stl hl => Hkeys stl hl rfl (by nofun)) ?_
        intro stl hl _
        right; right
        have hsl := histLast_on_unique γa hs sta stl Hsta hl
        subst hsl
        intro u hu
        have hu' : sta.users !! info.Username' = some u := hu
        rw [Hnone] at hu'; cases hu'
      | offN _ => cases Hnoff
      | any => trivial
    · iapply (permRefusalL_denied M hs sc (authInfoM info) k e (permOp pt) (GoInterface.ok ePD) Htie ?_) $$ HoPD
      intro γa hM stl hl _
      subst hM
      have hc := Hcur hs stl rfl hl (by nofun)
      have hsl := histLast_on_unique γa hs sta stl Hsta hl
      subst hsl
      refine ⟨h0, by show sta.revision ≤ uint.nat info.Revision'; rw [← hc]; exact hcur, fun u hu => ?_⟩
      have hu' : sta.users !! info.Username' = some u := hu
      rw [Hnone] at hu'; cases hu'
  ihave Hu' := userOut_some u sta info.Username' Hif $$ Hu
  icases Hu' with ⟨%roles, %ur, %Hur, Hu⟩
  wp_apply h_hasRootRole $$ [$Hu] as %root ⟨Hu, %Hroot⟩
  · ipureintro; rw [Hur.2.1]; exact Hur.2.2
  cases root
  · have hn : ¬ isRoot roles := by rw [← Hur.2.1]; exact of_decide_eq_false Hroot.symm
    (try wp_auto)
    wp_apply (h_isRangeOpPermitted st R M sc info.Username' key re k e dk de pt)
      $$ [$Hinv $Hcr $Hca $Hk $He] as %okr ⟨Hcr, Hca, Hk, He, %Hcv⟩
    · ipureintro; exact ⟨Hpt, Hlen, Hnoff⟩
    cases okr
    · (try wp_auto)
      wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
      iapply HRU $$ Htok
      inext
      iintro HR
      (try wp_auto)
      iapply HΦ
      iunfold authRd
      iframe
      isplitl []
      · iunfold authErrIs
        iright
        iexists ErrPermissionDenied, ePD
        iframe HePDa
        ipureintro; simp
      isplitl []
      · ipureintro
        cases M with
        | on γa =>
          refine permVerdictL_on_refused γa hs sc _ _ _ _ _ (fun h => by cases h) Htie
            (fun stl hl => Hkeys stl hl rfl (by nofun)) ?_
          intro stl hl hsc
          subst hsc
          have hsl := histLast_on_unique γa hs sta sc Hsta hl
          subst hsl
          right; right
          intro u' hu'
          have hu'' : sta.users !! info.Username' = some u' := hu'
          rw [Hur.1] at hu''; cases hu''
          refine ⟨hn, fun u2 hu2 => ?_⟩
          exact cacheVerdictP_false sta info.Username' k e pt Hcv u2 hu2
        | offN _ => cases Hnoff
        | any => trivial
      · iapply (permRefusalL_denied M hs sc (authInfoM info) k e (permOp pt) (GoInterface.ok ePD) Htie ?_) $$ HoPD
        intro γa hM stl hl hsc
        subst hM
        have hc := Hcur hs stl rfl hl (by nofun)
        subst hsc
        have hsl := histLast_on_unique γa hs sta sc Hsta hl
        subst hsl
        refine ⟨h0, by show sta.revision ≤ uint.nat info.Revision'; rw [← hc]; exact hcur, fun u' hu' => ?_⟩
        have hu'' : sta.users !! info.Username' = some u' := hu'
        rw [Hur.1] at hu''; cases hu''
        exact ⟨hn, cacheVerdictP_false sta info.Username' k e pt Hcv _ Hur.1⟩
    · (try wp_auto)
      wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
      iapply HRU $$ Htok
      inext
      iintro HR
      (try wp_auto)
      iapply HΦ
      iunfold authRd
      iframe
      isplitl []
      · iunfold authErrIs; ileft; ipureintro; rfl
      isplitl []
      · ipureintro
        cases M with
        | on γa =>
          refine permVerdictL_on_pass γa hs sc _ _ _ _ Htie
            (fun stl hl => Hkeys stl hl rfl (by nofun)) ?_
          intro stl hl hsc
          subst hsc
          have hsl := histLast_on_unique γa hs sta sc Hsta hl
          subst hsl
          have hc := Hcur hs sta rfl Hsta (by nofun)
          refine ⟨h0, ?_, roles, Hur.1, Or.inr ?_⟩
          · show sta.revision ≤ uint.nat info.Revision'; rw [← hc]; exact hcur
          · exact cacheVerdictP_true sta info.Username' k e pt Hcv roles Hur.1
        | offN _ => cases Hnoff
        | any => trivial
      · iapply (permRefusalL_nil M hs (authInfoM info) k e (permOp pt))
  · have hroot : isRoot roles := by rw [← Hur.2.1]; exact of_decide_eq_true Hroot.symm
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
    iapply HRU $$ Htok
    inext
    iintro HR
    (try wp_auto)
    iapply HΦ
    iunfold authRd
    iframe
    isplitl []
    · iunfold authErrIs; ileft; ipureintro; rfl
    isplitl []
    · ipureintro
      cases M with
      | on γa =>
        refine permVerdictL_on_pass γa hs sc _ _ _ _ Htie
          (fun stl hl => Hkeys stl hl rfl (by nofun)) ?_
        intro stl hl hsc
        have hsl := histLast_on_unique γa hs sta stl Hsta hl
        subst hsl
        have hc := Hcur hs sta rfl Hsta (by nofun)
        refine ⟨h0, ?_, roles, Hur.1, Or.inl hroot⟩
        show sta.revision ≤ uint.nat info.Revision'; rw [← hc]; exact hcur
      | offN _ => cases Hnoff
      | any => trivial
    · iapply (permRefusalL_nil M hs (authInfoM info) k e (permOp pt))

end proof


namespace auth

section pure
variable [GooseExts]

/-- **The latest verdict of one permission, in `kvGranted`'s shape** (the auth plan's E2r, for
E2q's model step, `etcdserver/KVAuthModel.lean`; N1b-1: every request, Go's verdict `coversX`): a check
of `op` on `[key, rangeEnd)` passes exactly when, at the latest state, auth is disabled, or the token's
revision is not `0` nor stale and its user exists with the root role or Go's verdict on its roles'
permissions passes. -/
theorem permVerdictL_granted (γa : AuthNames) (hs : List AuthState) (ai : AuthInfoM)
    (key rangeEnd : GoString) (op : PermType) (err : GoInterface) (stl : AuthState)
    (hl : hs.getLast? = some stl)
    (h : permVerdictL (.on γa) hs ai key rangeEnd op err) :
    err = GoInterface.nil ↔
      (stl.enabled = false ∨ (ai.rev ≠ 0 ∧ stl.revision ≤ ai.rev ∧
        ∃ u, stl.users !! ai.user = some u ∧ (isRoot u ∨ coversX stl u op key rangeEnd = true))) := by
  rw [permVerdictL_iff γa hs ai key rangeEnd op err stl hl h]
  unfold permitted granted
  constructor
  · rintro ⟨hp | ⟨h0, u, hu, hc⟩, hr⟩
    · exact Or.inl hp
    · rcases hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr ⟨h0, hr, u, hu, hc⟩
  · rintro (hd | ⟨h0, hr, u, hu, hc⟩)
    · exact ⟨Or.inl hd, Or.inl hd⟩
    · exact ⟨Or.inr ⟨h0, u, hu, hc⟩, Or.inr hr⟩

theorem permVerdictL_permOp (M : AuthMode) (hs : List AuthState) (ai : AuthInfoM)
    (key rangeEnd : GoString) (pt : go_etcd_io.etcd.api.v3.authpb.Permission_Type) (op : PermType)
    (err : GoInterface) (hop : permOp pt = op)
    (h : permVerdictL M hs ai key rangeEnd (permOp pt) err) :
    permVerdictL M hs ai key rangeEnd op err := by
  rw [hop] at h; exact h

end pure

end auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `as.IsPutPermitted(authInfo, key)` on the apply thread: the latest state's verdict on the
write (`isOpPermitted.specL`), an error named (`permRefusalL`). -/
abbrev auth.authStore.IsPutPermitted.specL : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (hs : List auth.AuthState) (γw : auth.AuthBkNames) (b : Bool)
    (sc : auth.AuthState) (a : Loc) (info : AuthInfo) (dq : DFrac) (key : GoSlice) (k : List w8)
    (dk : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      authRd st R M ∗ a ↦{dq} info ∗ key ↦*{dk} k ∗ ⌜sint.Z key.len < 2 ^ 63 - 1⌝ ∗
      authOwn M hs ∗ authWHeldM M γw ∗ flagAt st M b ∗ cacheAt st M sc ∗ ⌜latestTie M hs b sc⌝ }}
    (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"IsPutPermitted")) (Val #a)) (Val #key))
  {{ (err : GoInterface), RET #err; authRd st R M ∗ a ↦{dq} info ∗ key ↦*{dk} k ∗ authErrIs err ∗
      authOwn M hs ∗ authWHeldM M γw ∗ flagAt st M b ∗ cacheAt st M sc ∗
      ⌜permVerdictL M hs (authInfoM info) k [] .write err⌝ ∗
      permRefusalL M hs (authInfoM info) k [] .write err }}

/-- `as.IsRangePermitted(authInfo, key, rangeEnd)` on the apply thread: the latest state's verdict
on the read. -/
abbrev auth.authStore.IsRangePermitted.specL : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (hs : List auth.AuthState) (γw : auth.AuthBkNames) (b : Bool)
    (sc : auth.AuthState) (a : Loc) (info : AuthInfo) (dq : DFrac) (key re : GoSlice)
    (k e : List w8) (dk de : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      authRd st R M ∗ a ↦{dq} info ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ ⌜sint.Z key.len < 2 ^ 63 - 1⌝ ∗
      authOwn M hs ∗ authWHeldM M γw ∗ flagAt st M b ∗ cacheAt st M sc ∗ ⌜latestTie M hs b sc⌝ }}
    (App (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"IsRangePermitted")) (Val #a)) (Val #key)) (Val #re))
  {{ (err : GoInterface), RET #err; authRd st R M ∗ a ↦{dq} info ∗ key ↦*{dk} k ∗
      re ↦*{de} e ∗ authErrIs err ∗ authOwn M hs ∗ authWHeldM M γw ∗ flagAt st M b ∗ cacheAt st M sc ∗
      ⌜permVerdictL M hs (authInfoM info) k e .read err⌝ ∗
      permRefusalL M hs (authInfoM info) k e .read err }}

/-- `as.IsDeleteRangePermitted(authInfo, key, rangeEnd)` on the apply thread: the latest state's
verdict on the write. -/
abbrev auth.authStore.IsDeleteRangePermitted.specL : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (hs : List auth.AuthState) (γw : auth.AuthBkNames) (b : Bool)
    (sc : auth.AuthState) (a : Loc) (info : AuthInfo) (dq : DFrac) (key re : GoSlice)
    (k e : List w8) (dk de : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      authRd st R M ∗ a ↦{dq} info ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ ⌜sint.Z key.len < 2 ^ 63 - 1⌝ ∗
      authOwn M hs ∗ authWHeldM M γw ∗ flagAt st M b ∗ cacheAt st M sc ∗ ⌜latestTie M hs b sc⌝ }}
    (App (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"IsDeleteRangePermitted")) (Val #a)) (Val #key)) (Val #re))
  {{ (err : GoInterface), RET #err; authRd st R M ∗ a ↦{dq} info ∗ key ↦*{dk} k ∗
      re ↦*{de} e ∗ authErrIs err ∗ authOwn M hs ∗ authWHeldM M γw ∗ flagAt st M b ∗ cacheAt st M sc ∗
      ⌜permVerdictL M hs (authInfoM info) k e .write err⌝ ∗
      permRefusalL M hs (authInfoM info) k e .write err }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.authStore.IsPutPermitted.wp_proofLatest
    (h_isOpPermitted : auth.authStore.isOpPermitted.specL (GF := GF) (hG := hG)) :
    auth.authStore.IsPutPermitted.specL (GF := GF) (hG := hG) := by
  intro st R M hs γw b sc a info dq key k dk
  wp_start as ⟨#Hinv, Hrd, Ha, Hk, %Hlen, Hown, Hw, Hfl, Hca, %Htie⟩
  ihave %Hann := typedPointsto_not_null $$ Ha
  iStructNamed Ha
  wp_auto
  wp_apply (h_isOpPermitted st R M hs γw b sc info key slice.nil k [] dk (DFrac.own 1)
      (W32 1)) $$ [$Hinv $Hrd $Hk $Hown $Hw $Hfl $Hca] as %err ⟨Hrd, Hk, -, Herr, Hown, Hw, Hfl, Hca, %Hv, #Hwhy⟩
  · isplitl
    · iapply ownSlice_nil (V := w8) (DFrac.own 1)
    ipureintro; exact ⟨by simp [permTypOk], Hlen, Htie⟩
  ihave Ha : a ↦{dq} info $$ [Username Revision]
  · iapply typedPointsto_combine a info dq Hann
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply HΦ
  iframe
  isplitl []
  · ipureintro; exact auth.permVerdictL_permOp M hs _ k [] (W32 1) .write err (by simp [permOp]) Hv
  · iExactEq Hwhy
    all_goals simp [permOp]

theorem auth.authStore.IsRangePermitted.wp_proofLatest
    (h_isOpPermitted : auth.authStore.isOpPermitted.specL (GF := GF) (hG := hG)) :
    auth.authStore.IsRangePermitted.specL (GF := GF) (hG := hG) := by
  intro st R M hs γw b sc a info dq key re k e dk de
  wp_start as ⟨#Hinv, Hrd, Ha, Hk, He, %Hlen, Hown, Hw, Hfl, Hca, %Htie⟩
  ihave %Hann := typedPointsto_not_null $$ Ha
  iStructNamed Ha
  wp_auto
  wp_apply (h_isOpPermitted st R M hs γw b sc info key re k e dk de
      (W32 0)) $$ [$Hinv $Hrd $Hk $He $Hown $Hw $Hfl $Hca] as %err ⟨Hrd, Hk, He, Herr, Hown, Hw, Hfl, Hca, %Hv, #Hwhy⟩
  · ipureintro; exact ⟨by simp [permTypOk], Hlen, Htie⟩
  ihave Ha : a ↦{dq} info $$ [Username Revision]
  · iapply typedPointsto_combine a info dq Hann
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply HΦ
  iframe
  isplitl []
  · ipureintro; exact auth.permVerdictL_permOp M hs _ k e (W32 0) .read err (by simp [permOp]) Hv
  · iExactEq Hwhy
    all_goals simp [permOp]

theorem auth.authStore.IsDeleteRangePermitted.wp_proofLatest
    (h_isOpPermitted : auth.authStore.isOpPermitted.specL (GF := GF) (hG := hG)) :
    auth.authStore.IsDeleteRangePermitted.specL (GF := GF) (hG := hG) := by
  intro st R M hs γw b sc a info dq key re k e dk de
  wp_start as ⟨#Hinv, Hrd, Ha, Hk, He, %Hlen, Hown, Hw, Hfl, Hca, %Htie⟩
  ihave %Hann := typedPointsto_not_null $$ Ha
  iStructNamed Ha
  wp_auto
  wp_apply (h_isOpPermitted st R M hs γw b sc info key re k e dk de
      (W32 1)) $$ [$Hinv $Hrd $Hk $He $Hown $Hw $Hfl $Hca] as %err ⟨Hrd, Hk, He, Herr, Hown, Hw, Hfl, Hca, %Hv, #Hwhy⟩
  · ipureintro; exact ⟨by simp [permTypOk], Hlen, Htie⟩
  ihave Ha : a ↦{dq} info $$ [Username Revision]
  · iapply typedPointsto_combine a info dq Hann
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply HΦ
  iframe
  isplitl []
  · ipureintro; exact auth.permVerdictL_permOp M hs _ k e (W32 1) .write err (by simp [permOp]) Hv
  · iExactEq Hwhy
    all_goals simp [permOp]

end proof

end EtcdGrove
end Perennial
