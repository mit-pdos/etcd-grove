module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthAdminBatchLinked
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__UserAdd_tieSure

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
theorem userAdd_session
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_selectPassword : auth.authStore.selectPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
  ∀ (st : Loc) (R : IProp GF) (γa : AuthNames) (Pr : backend.Data → IProp GF) (final : AuthState) (P : IProp GF) (f : GoFunc) (T Wb : IProp GF)
    (hs : List AuthState) (Pre Q Post : IProp GF) (r : Loc) (name : GoString) (nob : Bool) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R (.on γa) ∗ userAddReqIs r name nob ∗ userAddSure r ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ authOwn (.on γa) hs ∗ authWRxU st (.on γa) T b0 sc0 be ∗ Wb ∗ Wb ∗ batchSessionAt be (.on γa) P f T Wb Pr BL ∗
      Pre ∗ mvcc.api.hookRun P f Pre Q BL ∗ sessionClose P Q Post Pr final ∗
      ⌜∀ x, hs.getLast? = some x → outState x (userAddF name nob x) = final⌝ ∗
      ⌜stepOk (.on γa) hs (stepOf (userAddF name nob))⌝ ∗ capNextM (.on γa) hs (stepOf (userAddF name nob)) }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"UserAdd")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (b : Bool) (sc : AuthState), (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU st (.on γa) T b sc be ∗
      respOk etcdserverpb.AuthUserAddResponse resp err ∗ adminOutP (.on γa) hs (stepOf (userAddF name nob)) noExtra err (tieStep (.on γa) hs b0 sc0 b sc) }} := by
  intro st R γa Pr final P f T Wb hs Pre Q Post r name nob b0 sc0 be BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hr, #Hsure, %Hlen, Hown, HWR, Hw1, Hw2, Hbatch,
      Hpre, Hrun, Hclose, %Hfinal, %Hok, #Hcap⟩ HΦ
  ihave HB := adminBatchAt_session be (.on γa) P f T Wb Pre Q Post Pr BL $$ Hbatch
  ihave Hfinish := session_finish γa hs (stepOf (userAddF name nob)) P Q Post Pr final
    (fun x o hx ho => by rw [show o = _ from ho]; exact Hfinal x hx) $$ Hclose
  iapply (auth.authStore.UserAdd.wp_proofBatch h_refresh h_selectPassword h_String h_Info
    st R (.on γa) T Wb (mvcc.api.hookRun P f Pre Q BL) iprop(True) (sessionClose P Q Post Pr)
    hs Pre Post r name nob b0 sc0 be)
    $$ %Φ [$Hpkg $Hinv $Hr $Hsure $Hown $HWR $Hw1 $Hw2 $HB $Hpre $Hrun $Hfinish $Hcap] HΦ
  ipureintro; exact ⟨Hlen, Hok⟩

end authReal
end Perennial.EtcdGrove
