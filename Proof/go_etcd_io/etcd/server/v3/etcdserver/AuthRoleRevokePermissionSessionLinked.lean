module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthAdminBatchLinked
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__RoleRevokePermission

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
    [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

namespace authReal

/-- The real store uses one hook and the close for this entry. -/
theorem roleRevokePermission_session
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (γa : AuthNames) (Pr : backend.Data → IProp GF) (final : AuthState) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (role key rangeEnd : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R (.on γa) ∗
      roleRevokePermissionReqIs r role key rangeEnd ∗ ⌜roleKeysOk (.on γa) hs⌝ ∗
      authOwn (.on γa) hs ∗ authWRxU st (.on γa) T b0 sc0 be ∗ Wb ∗ Wb ∗ batchSessionAt be (.on γa) P f T Wb Pr BL ∗
      Pre ∗ mvcc.api.hookRun P f Pre Q BL ∗ sessionClose P Q Post Pr final ∗
      ⌜∀ x o, hs.getLast? = some x → (roleRevokePermissionR role key rangeEnd) x o → outState x o = final⌝ ∗
      ⌜stepOk (.on γa) hs (roleRevokePermissionR role key rangeEnd)⌝ ∗ capNextM (.on γa) hs (roleRevokePermissionR role key rangeEnd) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"RoleRevokePermission")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st (.on γa) T b sc be ∗
      respOk etcdserverpb.AuthRoleRevokePermissionResponse resp err ∗
      adminOutP (.on γa) hs (roleRevokePermissionR role key rangeEnd) noExtra err (tieStep (.on γa) hs b0 sc0 b sc) }} := by
  intro st R γa Pr final P f T Wb hs Pre Q Post r role key rangeEnd b0 sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, %Hrolelen, Hown, HWR, Hw1, Hw2, Hbatch,
      Hpre, Hrun, Hclose, %Hfinal, %Hok, #Hcap⟩ HΦ
  ihave HB := adminBatchAt_session be (.on γa) P f T Wb Pre Q Post Pr BL $$ Hbatch
  ihave Hfinish := session_finish γa hs (roleRevokePermissionR role key rangeEnd) P Q Post Pr final
    Hfinal $$ Hclose
  iapply (auth.authStore.RoleRevokePermission.wp_proofBatch h_refresh h_String h_Info
    st R (.on γa) T Wb (mvcc.api.hookRun P f Pre Q BL) iprop(True) (sessionClose P Q Post Pr)
    hs Pre Post r role key rangeEnd b0 sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hrun $Hfinish $Hcap] HΦ
  ipureintro; exact ⟨Hrolelen, Hok⟩

end authReal
end Perennial.EtcdGrove
