module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthAdminBatchLinked
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__UserRevokeRole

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
theorem userRevokeRole_session
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (h_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (γa : AuthNames) (Pr : backend.Data → IProp GF) (final : AuthState) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (name role : GoString) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R (.on γa) ∗
      userRevokeRoleReqIs r name role ∗ ⌜userKeysOk (.on γa) hs⌝ ∗ authOwn (.on γa) hs ∗
      authWRxU st (.on γa) T b0 sc0 be ∗ Wb ∗ Wb ∗ batchSessionAt be (.on γa) P f T Wb Pr BL ∗
      Pre ∗ mvcc.api.hookRun P f Pre Q BL ∗ sessionClose P Q Post Pr final ∗
      ⌜∀ x, hs.getLast? = some x → outState x (userRevokeRoleF b0 name role x) = final⌝ ∗
      ⌜∀ en : Bool, stepOk (.on γa) hs (stepOf (userRevokeRoleF en name role))⌝ ∗
      capNextM (.on γa) hs (stepOf (userRevokeRoleF b0 name role)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserRevokeRole")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st (.on γa) T b sc be ∗
      respOk etcdserverpb.AuthUserRevokeRoleResponse resp err ∗ ∃ en : Bool, ⌜en = b0⌝ ∗ enabledVerdict (.on γa) en ∗
      adminOutP (.on γa) hs (stepOf (userRevokeRoleF en name role)) noExtra err (tieStep (.on γa) hs b0 sc0 b sc) }} := by
  intro st R γa Pr final P f T Wb hs Pre Q Post r name role en sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, %Hnamelen, Hown, HWR, Hw1, Hw2, Hbatch,
      Hpre, Hrun, Hclose, %Hfinal, %Hok, #Hcap⟩ HΦ
  ihave HB := adminBatchAt_session be (.on γa) P f T Wb Pre Q Post Pr BL $$ Hbatch
  ihave Hfinish := session_finish γa hs (stepOf (userRevokeRoleF en name role)) P Q Post Pr final
    (fun x o hx ho => by rw [show o = _ from ho]; exact Hfinal x hx) $$ Hclose
  iapply (auth.authStore.UserRevokeRole.wp_proofBatch h_refresh h_String h_Strings h_Error h_Info
    st R (.on γa) T Wb (mvcc.api.hookRun P f Pre Q BL) iprop(True) (sessionClose P Q Post Pr)
    hs Pre Post r name role en sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hrun $Hfinish $Hcap] HΦ
  ipureintro; exact ⟨Hnamelen, Hok⟩

end authReal
end Perennial.EtcdGrove
