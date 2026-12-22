/-
**The auth store's reads for the auth queries, in the apply layer** (#102 item 5, 2026-12-22): the store methods the
queries call (`StoreRd`: `UserGet`, `UserList`, `RoleGet`, `RoleList`, `HasRole`, `IsAuthEnabled`, `Revision`), each
answering of the latest state of the admin side's authority, which it keeps with the resource `X` of the history and the
write resource `W`, as the admin steps' (`isAuthStepsX`, of which this is one conjunct). `RoleList` and `HasRole` take
the backend's batch lock, which runs the apply thread's hook.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthFuel
public import Proof.go_etcd_io.etcd.server.v3.auth.TieRes
public import Proof.go_etcd_io.etcd.server.v3.auth.Latest
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestAdmin
public import Proof.go_etcd_io.etcd.server.v3.auth.AuthQuery
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__UserGet
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__UserList
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__RoleGet
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__RoleList
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__HasRole
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Revision

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver.apply
  go_etcd_io.etcd.api.v3

/-- **A store read of the auth queries**, with its arguments (`r`: the request). -/
inductive StoreRd where
  | userGet (r : Loc) (name : GoString)
  | userList (r : Loc)
  | roleGet (r : Loc) (role : GoString)
  | roleList (r : Loc)
  | hasRole (user role : GoString)
  | isAuthEnabled
  | revision

/-- The read takes the backend's batch lock (`GetAllRoles`, `HasRole`: `BatchTx().Lock()`). -/
@[reducible] def StoreRd.locks : StoreRd → Bool
  | .roleList _ => true
  | .hasRole _ _ => true
  | _ => false

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The method called. -/
@[reducible] def StoreRd.method : StoreRd → GoString
  | .userGet _ _ => go!"UserGet"
  | .userList _ => go!"UserList"
  | .roleGet _ _ => go!"RoleGet"
  | .roleList _ => go!"RoleList"
  | .hasRole _ _ => go!"HasRole"
  | .isAuthEnabled => go!"IsAuthEnabled"
  | .revision => go!"Revision"

/-- The call of the method value `m`. -/
@[reducible] def StoreRd.call (m : val) : StoreRd → Expr
  | .userGet r _ => App (Val m) (Val #r)
  | .userList r => App (Val m) (Val #r)
  | .roleGet r _ => App (Val m) (Val #r)
  | .roleList r => App (Val m) (Val #r)
  | .hasRole u ro => App (App (Val m) (Val #u)) (Val #ro)
  | .isAuthEnabled => App (Val m) (Val #())
  | .revision => App (Val m) (Val #())

/-- The request it reads. -/
@[reducible] def StoreRd.req : StoreRd → IProp GF
  | .userGet r name => auth.userGetReqIs r name
  | .roleGet r role => auth.roleGetReqIs r role
  | _ => iprop(True)

/-- **What it returns** (`v`) of the latest state `sta`. -/
@[reducible] def StoreRd.out (sta : auth.AuthState) (v : val) : StoreRd → IProp GF
  | .userGet _ name => iprop(∃ (resp : Loc) (err : GoInterface), ⌜v = PairV #resp #err⌝ ∗
      auth.userGetOut sta name resp err)
  | .userList _ => iprop(∃ (resp : Loc) (err : GoInterface), ⌜v = PairV #resp #err⌝ ∗
      auth.userListOut sta resp err)
  | .roleGet _ role => iprop(∃ (resp : Loc) (err : GoInterface), ⌜v = PairV #resp #err⌝ ∗
      auth.roleGetOut sta role resp err)
  | .roleList _ => iprop(∃ (resp : Loc) (err : GoInterface), ⌜v = PairV #resp #err⌝ ∗
      auth.roleListOut sta resp err)
  | .hasRole user role => iprop(∃ b : Bool, ⌜v = #b ∧
      (b = true ↔ ∃ u : auth.User, sta.users !! user = some u ∧ role ∈ u)⌝)
  | .isAuthEnabled => iprop(∃ b : Bool, ⌜v = #b ∧ b = sta.enabled⌝)
  | .revision => iprop(∃ x : w64, ⌜v = #x ∧ uint.nat x = sta.revision⌝)

/-- **The auth store `ai`'s reads at the latest state** (persistent; see the file header), in the mode `on`. A read that takes
the batch lock is under the gate `G` (as the admin steps: the backend's write contract is), is given the critical
section's contract (its hook lent `BL`) and two write-back tokens `Wb`, and gives back `Post`; the others need neither. -/
def isAuthQueriesX (ai : GoInterfaceOk) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Wb RD : IProp GF) (G : Prop)
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (rd : StoreRd) (hs : List auth.AuthState) (Pre Q Post : IProp GF),
    ⌜(rd.locks = true → G) ∧ ∃ γa, M = .on γa⌝ -∗
    {{ rd.req ∗ RD ∗ auth.authOwn M hs ∗ X hs ∗ W ∗
        (if rd.locks then iprop(Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL) else iprop(True)) }}
      (rd.call #(methods ai.ty rd.method ai.v))
    {{ (v : val), RET v; (if rd.locks then Post else iprop(True)) ∗ RD ∗ auth.authOwn M hs ∗ X hs ∗ W ∗
        ∃ sta : auth.AuthState, ⌜hs.getLast? = some sta⌝ ∗ rd.out sta v }})

instance isAuthQueriesX_persistent (ai : GoInterfaceOk) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Wb RD : IProp GF) (G : Prop)
    (BL : Loc → backend.RView → IProp GF) : Persistent (isAuthQueriesX ai P f M X W Wb RD G BL) := by
  unfold isAuthQueriesX; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A read that takes no batch lock**, of the store's reads. -/
theorem isAuthQueriesX_read {ai : GoInterfaceOk} {P : IProp GF} {f : GoFunc} {M : auth.AuthMode} {γa : auth.AuthNames}
    {X : List auth.AuthState → IProp GF} {W Wb RD : IProp GF} {G : Prop} {BL : Loc → backend.RView → IProp GF}
    (hM : M = .on γa) (rd : StoreRd) (hl : rd.locks = false) (hs : List auth.AuthState) :
    isAuthQueriesX ai P f M X W Wb RD G BL ⊢
      □ {{ rd.req ∗ RD ∗ auth.authOwn M hs ∗ X hs ∗ W }}
        (rd.call #(methods ai.ty rd.method ai.v))
      {{ (v : val), RET v; RD ∗ auth.authOwn M hs ∗ X hs ∗ W ∗
          ∃ sta : auth.AuthState, ⌜hs.getLast? = some sta⌝ ∗ rd.out sta v }} := by
  iunfold isAuthQueriesX
  iintro #H
  iintro !> %Φ !> ⟨Hr, HRD, Ho, HX, HW⟩ HΦ
  iapply H $$ %rd %hs %(iprop(True)) %(iprop(True)) %(iprop(True))
    %(And.intro (fun h => by rw [hl] at h; cases h) ⟨γa, hM⟩) [Hr HRD Ho HX HW]
  · iframe Hr HRD Ho HX HW
    simp only [hl, Bool.false_eq_true, ↓reduceIte]; itrivial
  iintro !> %v ⟨-, HRD, Ho, HX, HW, Hout⟩
  iapply HΦ
  iframe

/-- **A read under the batch lock**, of the store's reads: under the gate, with the critical section's contract and two
write-back tokens. -/
theorem isAuthQueriesX_locked {ai : GoInterfaceOk} {P : IProp GF} {f : GoFunc} {M : auth.AuthMode} {γa : auth.AuthNames}
    {X : List auth.AuthState → IProp GF} {W Wb RD : IProp GF} {G : Prop} {BL : Loc → backend.RView → IProp GF}
    (hM : M = .on γa) (hg : G) (rd : StoreRd) (hl : rd.locks = true) (hs : List auth.AuthState)
    (Pre Q Post : IProp GF) :
    isAuthQueriesX ai P f M X W Wb RD G BL ⊢
      □ {{ rd.req ∗ RD ∗ auth.authOwn M hs ∗ X hs ∗ W ∗ Wb ∗ Wb ∗ srvApi.csContractA P f Pre Q Post BL }}
        (rd.call #(methods ai.ty rd.method ai.v))
      {{ (v : val), RET v; Post ∗ RD ∗ auth.authOwn M hs ∗ X hs ∗ W ∗
          ∃ sta : auth.AuthState, ⌜hs.getLast? = some sta⌝ ∗ rd.out sta v }} := by
  iunfold isAuthQueriesX
  iintro #H
  iintro !> %Φ !> ⟨Hr, HRD, Ho, HX, HW, Hc⟩ HΦ
  iapply H $$ %rd %hs %Pre %Q %Post %(And.intro (fun _ => hg) ⟨γa, hM⟩) [Hr HRD Ho HX HW Hc]
  · iframe Hr HRD Ho HX HW
    simp only [hl, ↓reduceIte]; iexact Hc
  simp only [hl, ↓reduceIte]
  iexact HΦ

/-- **The reads at another write resource** `W'` that lends `W`, and a gate `G'` that implies `G`
(`isAuthStepsX_frameW`, `_wIso`, `_gate`). -/
theorem isAuthQueriesX_wIso (ai : GoInterfaceOk) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W W' Wb RD : IProp GF) {G G' : Prop} (hg : G' → G)
    {BL : Loc → backend.RView → IProp GF} :
    □ (W' -∗ W ∗ (W -∗ W')) ∗ isAuthQueriesX ai P f M X W Wb RD G BL ⊢
      isAuthQueriesX ai P f M X W' Wb RD G' BL := by
  iunfold isAuthQueriesX
  iintro ⟨#Hl, #H⟩
  iintro !> %rd %hs %Pre %Q %Post %h %Φ !> ⟨Hr, HRD, Ho, HX, HW, Hc⟩ HΦ
  ihave ⟨HW, Hb⟩ := Hl $$ HW
  iapply H $$ %rd %hs %Pre %Q %Post %(And.intro (fun hl => hg (h.1 hl)) h.2) [Hr HRD Ho HX HW Hc]
  · iframe
  iintro !> %v ⟨Hp, HRD, Ho, HX, HW, Hout⟩
  ihave HW := Hb $$ HW
  iapply HΦ
  iframe

/-- **The reads at other write-back tokens** (`isAuthStepsX_wbMono`). -/
theorem isAuthQueriesX_wbMono (ai : GoInterfaceOk) (P : IProp GF) (f : GoFunc) (M : auth.AuthMode)
    (X : List auth.AuthState → IProp GF) (W Wb Wb' RD : IProp GF) {G : Prop}
    {BL : Loc → backend.RView → IProp GF} :
    □ (Wb' -∗ Wb) ∗ isAuthQueriesX (GF := GF) ai P f M X W Wb RD G BL ⊢
      isAuthQueriesX ai P f M X W Wb' RD G BL := by
  iunfold isAuthQueriesX
  iintro ⟨#Hl, #H⟩
  iintro !> %rd %hs %Pre %Q %Post %h %Φ !> ⟨Hr, HRD, Ho, HX, HW, Hc⟩ HΦ
  iapply H $$ %rd %hs %Pre %Q %Post %h [Hr HRD Ho HX HW Hc] HΦ
  iframe Hr HRD Ho HX HW
  cases rd.locks
  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  · simp only [↓reduceIte]
    icases Hc with ⟨H1, H2, Hc⟩
    ihave H1 := Hl $$ H1
    ihave H2 := Hl $$ H2
    iframe

variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **The auth store's contracts the queries' reads rest on.** -/
def authQueryLaws : Prop :=
  auth.authStore.UserGet.spec (GF := GF) (hG := hG) ∧ auth.authStore.UserList.spec (GF := GF) (hG := hG) ∧
  auth.authStore.RoleGet.spec (GF := GF) (hG := hG) ∧
  auth.authStore.RoleList.spec (GF := GF) (hG := hG) ∧ auth.authStore.HasRole.spec (GF := GF) (hG := hG) ∧
  auth.authStore.IsAuthEnabled.specL (GF := GF) (hG := hG) ∧ auth.authStore.Revision.spec (GF := GF) (hG := hG)

/-- **The real store's reads** at `st`, with `X = auth.tieRes st M` (the admin side's halves of the flag and of the cache
tied to the latest state) and a write resource `W` that lends the store's half of `be`, its write token `T` and the
backend's read transactions, and the write contract under the gate `G`, at the caller's tie `RbA` of a write
and read `BL` lent to the hook. -/
theorem isAuthQueriesX_of_authInv (hQ : authQueryLaws (GF := GF) (hG := hG))
    (st : Loc) (R : IProp GF) (M : auth.AuthMode) (P : IProp GF) (f : GoFunc) (T W Wb : IProp GF) {G : Prop}
    (RbA : auth.AuthState → auth.AuthWr → IProp GF := fun _ _ => iprop(True))
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ∗
      □ (W -∗ ∃ be : go_etcd_io.etcd.server.v3.auth.AuthBackend,
        auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be ∗ T ∗ □ auth.authGetUserOk be M T ∗
        □ (⌜G⌝ -∗ auth.authWBackendOk be M P f T Wb (RbA := RbA) (BL := BL)) ∗
        (auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be -∗ T -∗ W)) ⊢
      isAuthQueriesX (interface.mk (go.GoType.PointerType auth.authStore.ty) #st) P f M (auth.tieRes st M) W Wb
        (auth.authRd st R M) G BL := by
  obtain ⟨hUG, hUL, hRG, hRL, hHR, hIA, hRev⟩ := hQ
  iintro ⟨#Hpkg, #Hinv, #Hlend⟩
  iunfold isAuthQueriesX
  iintro !> %rd %hs %Pre %Q %Post %h %Φ !> ⟨Hr, HRD, Ho, HX, HW, Hc⟩ HΦ
  obtain ⟨hgate, γa, rfl⟩ := h
  ihave ⟨%be, Hbe, HT, #Hgu, #Hwr, HA⟩ := Hlend $$ HW
  iunfold auth.tieRes at HX
  icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
  -- what a read with the write resource gives back, as `X hs` and `W`
  have hback : auth.authWRxU (GF := GF) st (.on γa) T b0 sc0 be ∗
      (auth.aF go!"be" st ↦{DFrac.own (1 : Qp).half} be -∗ T -∗ W) ⊢
      auth.tieRes st (.on γa) hs ∗ W := by
    iintro ⟨HWR, HA⟩
    iunfold auth.authWRxU at HWR
    icases HWR with ⟨⟨Hbe, -⟩, HT, Hfl, #Hev', Hca, #Hs'⟩
    isplitl [Hfl Hca]
    · iunfold auth.tieRes; iexists b0, sc0; iframe; iframe #; ipureintro; exact Ht
    iapply HA $$ Hbe HT
  have hbackB : auth.authWRxB (GF := GF) st (.on γa) P f T Wb b0 sc0 be BL RbA ⊢
      auth.authGetUserOk be (.on γa) T -∗ auth.authWRxU st (.on γa) T b0 sc0 be := by
    iintro HWR #Hgu
    iunfold auth.authWRxB at HWR
    icases HWR with ⟨⟨Hbe, -⟩, HT, Hrest⟩
    iunfold auth.authWRxU
    iframe Hbe HT Hrest Hgu
  cases rd with
  | userGet r name =>
    simp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte]
    ihave HWR : auth.authWRxU st (.on γa) T b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxU; iframe; iframe #
    iapply (hUG st R (.on γa) T hs r name b0 sc0 be) $$ [Hr Ho HWR]
    · iframe; iframe #
    iintro !> %resp %err ⟨Ho, HWR, %sta, %Hl, Hout⟩
    ihave ⟨HX, HW⟩ := hback $$ [HWR HA]
    · iframe
    iapply HΦ
    iframe HRD Ho HX HW
    iexists sta
    isplitr
    · ipureintro; exact Hl
    iexists resp, err; iframe Hout; ipureintro; rfl
  | userList r =>
    simp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte]
    ihave HWR : auth.authWRxU st (.on γa) T b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxU; iframe; iframe #
    iapply (hUL st R (.on γa) T hs r b0 sc0 be) $$ [Ho HWR]
    · iframe; iframe #
    iintro !> %resp %err ⟨Ho, HWR, %sta, %Hl, Hout⟩
    ihave ⟨HX, HW⟩ := hback $$ [HWR HA]
    · iframe
    iapply HΦ
    iframe HRD Ho HX HW
    iexists sta
    isplitr
    · ipureintro; exact Hl
    iexists resp, err; iframe Hout; ipureintro; rfl
  | roleGet r role =>
    simp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte]
    ihave HWR : auth.authWRxU st (.on γa) T b0 sc0 be $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxU; iframe; iframe #
    iapply (hRG st R (.on γa) T hs r role b0 sc0 be) $$ [Hr Ho HWR]
    · iframe; iframe #
    iintro !> %resp %err ⟨Ho, HWR, %sta, %Hl, Hout⟩
    ihave ⟨HX, HW⟩ := hback $$ [HWR HA]
    · iframe
    iapply HΦ
    iframe HRD Ho HX HW
    iexists sta
    isplitr
    · ipureintro; exact Hl
    iexists resp, err; iframe Hout; ipureintro; rfl
  | roleList r =>
    simp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, ↓reduceIte]
    icases Hc with ⟨Hw1, Hw2, Hcs⟩
    ihave #Hok := Hwr $$ %(hgate rfl)
    ihave HWR : auth.authWRxB st (.on γa) P f T Wb b0 sc0 be BL RbA $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hRL st R (.on γa) P f T Wb hs Pre Q Post r BL b0 sc0 be RbA) $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #
    iintro !> %resp %err ⟨HPost, Ho, HWR, %sta, %Hl, Hout⟩
    ihave HWR := hbackB $$ HWR Hgu
    ihave ⟨HX, HW⟩ := hback $$ [HWR HA]
    · iframe
    iapply HΦ
    iframe HPost HRD Ho HX HW
    iexists sta
    isplitr
    · ipureintro; exact Hl
    iexists resp, err; iframe Hout; ipureintro; rfl
  | hasRole user role =>
    simp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, ↓reduceIte]
    icases Hc with ⟨Hw1, Hw2, Hcs⟩
    ihave #Hok := Hwr $$ %(hgate rfl)
    ihave HWR : auth.authWRxB st (.on γa) P f T Wb b0 sc0 be BL RbA $$ [Hbe HT Hfl Hca]
    · iunfold auth.authWRxB; iframe; iframe #
    iapply (hHR st R (.on γa) P f T Wb hs Pre Q Post user role BL b0 sc0 be RbA)
      $$ [Ho HWR Hw1 Hw2 Hcs]
    · iframe; iframe #
    iintro !> %b ⟨HPost, Ho, HWR, %Hb⟩
    obtain ⟨sta, Hl, Hb⟩ := Hb
    ihave HWR := hbackB $$ HWR Hgu
    ihave ⟨HX, HW⟩ := hback $$ [HWR HA]
    · iframe
    iapply HΦ
    iframe HPost HRD Ho HX HW
    iexists sta
    isplitr
    · ipureintro; exact Hl
    iexists b; ipureintro; exact ⟨rfl, Hb⟩
  | isAuthEnabled =>
    simp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte]
    ihave ⟨Ho, #Hsn⟩ := auth.authOwn_latestSnap (.on γa) hs $$ Ho
    iunfold auth.latestSnap at Hsn
    icases Hsn with ⟨%i, %stl, %Hl, -⟩
    iunfold auth.authRd at HRD
    icases HRD with ⟨Hen, HRD⟩
    iapply (hIA st R (.on γa) b0) $$ [Hen Hfl]
    · iframe; iframe #
    iintro !> %en ⟨Hen, Hfl, -, %Hb⟩
    ihave ⟨HX, HW⟩ := hback $$ [Hbe HT Hfl Hca HA]
    · iunfold auth.authWRxU; iframe; iframe #
    iapply HΦ
    iframe Ho HX HW
    isplitl [Hen HRD]
    · iunfold auth.authRd; iframe
    iexists stl
    isplitr
    · ipureintro; exact Hl
    iexists en; ipureintro; exact ⟨rfl, Hb.trans (Ht stl Hl).1⟩
  | revision =>
    simp only [StoreRd.req, StoreRd.locks, StoreRd.call, StoreRd.method, StoreRd.out, Bool.false_eq_true, ↓reduceIte]
    ihave ⟨Ho, #Hsn⟩ := auth.authOwn_latestSnap (.on γa) hs $$ Ho
    iunfold auth.latestSnap at Hsn
    icases Hsn with ⟨%i, %stl, %Hl, -⟩
    iapply (hRev st R (.on γa) (some hs)) $$ [Ho]
    · rw [auth.authOwnOpt_some]; iframe; iframe #
    rw [auth.authOwnOpt_some]
    iintro !> %x ⟨Ho, -, %Hx⟩
    ihave ⟨HX, HW⟩ := hback $$ [Hbe HT Hfl Hca HA]
    · iunfold auth.authWRxU; iframe; iframe #
    iapply HΦ
    iframe HRD Ho HX HW
    iexists stl
    isplitr
    · ipureintro; exact Hl
    iexists x; ipureintro; exact ⟨rfl, Hx hs stl rfl Hl (by simp)⟩

end proof

end apply
end EtcdGrove
end Perennial
