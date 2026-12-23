/-
**Lemmas of the appliers' auth queries** (`QuerySpecs.lean`; #102 item 5, 2026-12-22): the thread's resources taken apart
for a read of the auth store and `newHeader`, and the replies' pieces.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QuerySpecs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- The reads among the auth store's steps, at every backend. -/
theorem storeQueriesX_of_steps (E : AEnv GF) (ai : GoInterfaceOk) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (G : Prop) :
    □ (∀ B : mvcc.KBReal, isAuthStepsX (GoInterface.ok ai) (E.Pk B) E.f E.authMode X W (bkWTFor E) E.RD G) ⊢
      storeQueriesX E (GoInterface.ok ai) X W (fun _ => G) := by
  iintro #H
  iunfold storeQueriesX
  iexists ai
  isplitr
  · ipureintro; rfl
  iintro !> %B
  ihave HB := H $$ %B
  iunfold isAuthStepsX at HB
  icases HB with ⟨%ai', %h, -, -, -, -, -, -, -, -, -, -, -, -, #HB⟩
  cases h
  iexact HB

/-- The KV resources taken apart for a read and `newHeader`: the auth reader's resource and the writer's half. -/
theorem kvOwn_split (E : AEnv GF) (log : mvcc.Log) :
    kvOwn E log ⊢ ∃ (cr : Int) (_ : mvcc.KBReal), E.RD ∗ srvApi.wStQ E.γs E.stq log cr ∗
      (E.RD -∗ srvApi.wStQ E.γs E.stq log cr -∗ kvOwn E log) := by
  iintro H
  iunfold kvOwn at H
  icases H with ⟨⟨%cr, Hsw⟩, Hbk, Hll, Hrd⟩
  iunfold kvBk at Hbk
  icases Hbk with ⟨%B, Hbk⟩
  iexists cr, B
  iframe Hrd Hsw
  iintro Hrd Hsw
  iunfold kvOwn
  iframe Hll Hrd
  isplitl [Hsw]
  · iexists cr; iexact Hsw
  iunfold kvBk; iexists B; iexact Hbk

/-- The critical section's resources taken apart for a read under the batch lock, and `newHeader`. -/
theorem mPreRest_split {G : mvcc.KBReal → Prop} (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF)
    {BLq : mvcc.KBReal → Loc → backend.RView → IProp GF} (hG : ∀ B, E.BkTie B ⊢ ⌜G B⌝) :
    mPreRest E log Pre Q Post BLq ⊢ ∃ (cr : Int) (B : mvcc.KBReal), E.RD ∗ srvApi.wStQ E.γs E.stq log cr ∗
      ⌜G B⌝ ∗ srvApi.csContractA (E.Pk B) E.f Pre Q Post (BLq B) ∗
      (E.RD -∗ srvApi.wStQ E.γs E.stq log cr -∗ kvOwn E log) := by
  iintro H
  iunfold mPreRest at H
  icases H with ⟨⟨%cr, Hsw⟩, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, Hcs⟩
  ihave %hg := hG B $$ Htie
  iexists cr, B
  iframe Hrd Hsw Hcs
  isplitr
  · ipureintro; exact hg
  iintro Hrd Hsw
  iunfold kvOwn
  iframe Hll Hrd
  isplitl [Hsw]
  · iexists cr; iexact Hsw
  iunfold kvBk; iexists B; iframe Hbk Htk Hhk Htie

/-- The authority with its fuel, in the environment's mode. -/
theorem authOwnFu_mode {γa : auth.AuthNames} (M : auth.AuthMode) (hs : List auth.AuthState) (hM : M = .on γa) :
    auth.authOwnFu (GF := GF) γa hs ⊣⊢ auth.authOwn M hs ∗ auth.authFuel hs := by
  subst hM; unfold auth.authOwnFu; exact .rfl

/-- A variable of the auth package's errors is an error the apply layer knows, one of the package's, and no `nil`. -/
theorem authErrOf_ret (e : auth.AuthErr) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ auth.authErrOf e err ⊢
      applyErrIs err ∗ authErrVarAnyIs err ∗ ⌜err ≠ GoInterface.nil⌝ := by
  iintro ⟨#Hpkg, #He⟩
  ihave #Hapk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  isplitr
  · iapply authErrOf_applyErrIs e err $$ [Hapk He]
    iframe #
  isplitr
  · iapply authErrOf_authErrVarAnyIs e err $$ Hapk He
  iunfold auth.authErrOf at He
  icases He with ⟨%ei, -, %h⟩
  ipureintro; rw [h]; intro h'; cases h'

/-- **A refused principal's reply**, `&pb.AuthUserGetResponse{}` frozen. -/
theorem userGetResp_empty (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserGetResponse) ⊢ |={⊤}=> ⌜l ≠ null⌝ ∗
      ∃ c, (EtcdPb.pbAuthUserGetRespC (GF := GF)).data.roC l c ∗ ⌜topUfNil EtcdPb.pbAuthUserGetRespC c⌝ := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  iStructNamedPrefix Hl "R"
  imod adminResp_pbMsg etcdserverpb.AuthUserGetResponse l _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hpb
  · iframe
  ipersist RHeader
  ipersist RRoles
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists ⟨none, [], []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [EtcdPb.pbAuthUserGetRespC_roC]
  iunfold EtcdPb.authUserGetRespRoC
  iunfold EtcdPb.authUserGetRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists null, slice.nil
    iframe RHeader RRoles
    isplitr
    · iapply ownSlice_nil
    simp only [EtcdPb.optHdr]; ipureintro; first | rfl | trivial
  iframe Hpb; ipureintro; exact ufWire_nil _

/-- **A refused principal's reply**, `&pb.AuthRoleGetResponse{}` frozen. -/
theorem roleGetResp_empty (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleGetResponse) ⊢ |={⊤}=> ⌜l ≠ null⌝ ∗
      ∃ c, (EtcdPb.pbAuthRoleGetRespC (GF := GF)).data.roC l c ∗ ⌜topUfNil EtcdPb.pbAuthRoleGetRespC c⌝ := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  iStructNamedPrefix Hl "R"
  imod adminResp_pbMsg etcdserverpb.AuthRoleGetResponse l _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hpb
  · iframe
  ipersist RHeader
  ipersist RPerm
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists ⟨none, [], []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [EtcdPb.pbAuthRoleGetRespC_roC]
  iunfold EtcdPb.authRoleGetRespRoC
  iunfold EtcdPb.authRoleGetRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists null, slice.nil, []
    iframe RHeader RPerm
    isplitr
    · iapply ownSlice_nil
    isplitr
    · simp only [EtcdPb.optHdr]; ipureintro; first | rfl | trivial
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  iframe Hpb; ipureintro; exact ufWire_nil _

/-- The critical section unused: the KV resources, and `Pre`. -/
theorem mPreRest_kvOwn (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF)
    {BLq : mvcc.KBReal → Loc → backend.RView → IProp GF} :
    mPreRest E log Pre Q Post BLq ⊢ kvOwn E log ∗ Pre := by
  iintro H
  icases mPreRest_split (G := fun _ => True) E log Pre Q Post (fun _ => pure_intro trivial) $$ H with ⟨%cr, %B, Hrd, Hsw, -, Hcs, Hkv⟩
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨HPre, -, -⟩
  iframe HPre
  iapply Hkv $$ Hrd Hsw

/-- An answer to `user` who may ask it. -/
theorem queryRet_out (hs : List auth.AuthState) (user : GoString) (q : auth.AuthQuery) (resp : Loc) (err : GoInterface)
    (h : ∀ sta, hs.getLast? = some sta → ¬ q.isList → auth.authQueryMay sta user q) :
    queryRet q resp err (queryAns hs q resp err) ⊢ queryRet (GF := GF) q resp err (queryOut hs user q resp err) := by
  iintro H
  iunfold queryRet at H
  icases H with ⟨#H1, %H2, #H3, #H4⟩
  iunfold queryRet
  iframe H1 H3
  isplitr
  · ipureintro; exact H2
  iunfold queryAns at H4
  iunfold queryOut
  icases H4 with (#He | ⟨%sta, %a, %Ha, #Hro⟩)
  · ileft; iexact He
  iright
  iexists sta, a
  iframe Hro
  ipureintro; exact ⟨Ha.1, Ha.2.1, h sta Ha.2.1, Ha.2.2⟩

end apply
end EtcdGrove
end Perennial
