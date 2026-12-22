/-
**The auth queries at an installed backend** (#102 item 5, 2026-12-22): `RoleList` and `HasRole` take the backend's
batch lock, so they run the apply thread's hook. With the crash writer's backend predicate installed (`isBackend` at a
`Pr` other than `True`), the store's write contract is gated off, but these two write nothing, and the hook contract of the
backend has a clause for a batch transaction that only reads, at any `Pr` (`authWAtHook`'s last). Here: the
store's reads from the install row (`authInstallPre`), and with them the server's applier for the queries
(`apply.uberQueryC`), lent the backend's real read (`apply.bkRd`), at the gate "the backend is the installed one".
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.QueryEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminInstalled
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FreezeLink

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The store's reads at the installed backend `d`**, whatever its predicate `Pr` and the row's gate `G`. -/
theorem authQueriesX_of_installPre (hQ : apply.authQueryLaws (GF := GF) (hG := hG))
    (stl : Loc) (γa : auth.AuthNames) (T : auth.AuthBkNames) (d : mvcc.KBReal) (RD : IProp GF) {G : Prop}
    (W : IProp GF) (Pk : mvcc.KBReal → IProp GF) (Pr : backend.Data → IProp GF) (f : GoFunc) (B : mvcc.KBReal) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInstallPre stl γa T d RD G ∗
      backend.isBackend d.γB d.P W (Pk d) d.be Pr ∗ backend.plHookRO d.γB f ⊢
      apply.isAuthQueriesX (interface.mk (go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.authStore.ty) #stl) (Pk B) f (.on γa)
        (auth.tieRes stl (.on γa)) (adminW stl d.be (.on γa) (Pk d) f (auth.authWTok T) (apply.bkWT d))
        (apply.bkWT d) RD (B = d) (BL := apply.bkRd B) := by
  iintro ⟨#Hpkg, #Hins, #Hb, #Hpl⟩
  iunfold authInstallPre at Hins
  icases Hins with ⟨-, #Hw, #Hany, -⟩
  iunfold authStepsAny at Hany
  icases Hany with ⟨⟨%R, %HRD, #Hinv⟩, -⟩
  subst HRD
  ihave #Hget := authWAtHook_getUser γa d T $$ Hw
  ihave #Hrd := authWAtHook_readBatch γa d T $$ Hw
  ihave #Hgu : authGetUserAt d.be (.on γa) (auth.authWTok T) $$ []
  · iapply Hget $$ %W %(Pk d) %Pr Hb
  iapply (apply.isAuthQueriesX_of_authInv hQ stl R (.on γa) (Pk B) f (auth.authWTok T) _ (apply.bkWT d) (G := B = d)
    (RbA := fun _ _ => iprop(False)) (BL := apply.bkRd B))
  iframe Hpkg Hinv
  iintro !> HW
  iunfold adminW at HW
  icases HW with ⟨⟨%be, ⟨Hbe, HT⟩, #Hon⟩, Htp⟩
  iexists be
  iframe Hbe HT
  isplitr
  · iintro !>; iapply (getUser_of_beOn d.be (.on γa) (auth.authWTok T) be) $$ [Hgu Hon]
    iframe Hgu Hon
  isplitr
  · iintro !> %hB
    subst hB
    iunfold beOn at Hon
    icases Hon with ⟨%abl, %lg, ⟨%Hab, -⟩, #Habbe, #Hablg⟩
    subst Hab
    iapply (auth.authWBackendOk_of_R _ _ _ _ _ _ (RbA := fun _ _ => iprop(False)) (BL := apply.bkRd B))
    iunfold apply.bkWT
    iapply Hrd $$ %abl %lg %W %(Pk B) %Pr %f [] Hb Hpl
    iunfold ablOn; iframe Habbe Hablg
  iintro Hbe HT
  iunfold adminW
  iframe Htp
  iexists be
  iframe Hbe HT Hon

/-- **The server's applier for the queries at the installed backend `d`**, lent `d`'s real read (`apply.bkRd`):
what the guarded entry proof gives `queryEntryOn`. -/
theorem srvUberBase_queryInstalled (hQ : apply.authQueryLaws (GF := GF) (hG := hG)) (s : Loc) (ua : GoInterface)
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (γa : auth.AuthNames) (stl : Loc)
    (T : auth.AuthBkNames) (d : mvcc.KBReal) (W : IProp GF) (Pr : backend.Data → IProp GF) {G : Prop}
    (hM : E.authMode = .on γa) (hd : E.BkTie = srvBkTie d) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      srvUberBase s ua E Ch ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗ authInstallPre stl γa T d E.RD G ∗
      backend.isBackend d.γB d.P W (E.Pk d) d.be Pr ∗ backend.plHookRO d.γB E.f ⊢
      apply.uberQueryC ua E Ch (auth.tieRes stl (.on γa))
        (adminWC stl d.be γa iprop(True) E.f T iprop(True)) (auth.latestResC stl (.on γa) T)
        (fun B => B = d) apply.bkRd := by
  rw [← adminWC_params stl d.be γa (E.Pk d) E.f T (apply.bkWT d)]
  iintro ⟨#Hpkg, #Hb, #Hf, #Hins, #Hbk, #Hpl⟩
  iunfold srvUberBase at Hb
  icases Hb with ⟨%au, %le, #Hauf, #Hlef, #Hub, -, %stl', %Hau, -, #HL, -⟩
  subst Hau
  icombine Hf Hauf gives %Hst
  have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
  subst Hst'
  have hL : authStoreLatestM (GF := GF) E.authMode (auth.authIface stl) E.RD stl =
      iprop(□ ∀ γc : auth.AuthBkNames, apply.isAuthStoreL (auth.authIface stl) E.RD E.authMode
        (auth.latestResC stl (.on γa) γc)) := by
    rw [hM]; rfl
  isimp only [hL] at HL
  iunfold apply.uberQueryC
  iexists (auth.authIface stl), le
  isplitr
  · iexact Hub
  isplitr
  · iapply HL $$ %T
  iunfold apply.storeQueriesX
  iexists (interface.mk (go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.authStore.ty) #stl)
  isplitr
  · ipureintro; rfl
  iintro !> %B
  isimp only [hM]
  iapply (apply.isAuthQueriesX_wbMono _ _ _ _ _ _ (apply.bkWT d))
  isplitr
  · iintro !> Hw; iapply (apply.bkWTFor_tie E d hd) $$ Hw
  iapply (apply.isAuthQueriesX_wIso _ _ _ _ _
    (adminW stl d.be (.on γa) (E.Pk d) E.f (auth.authWTok T) (apply.bkWT d)) _ _ _ (fun h => h))
  isplitr
  · unfold adminWC
    iintro !> ⟨HW, Hc⟩
    iframe HW
    iintro HW
    iframe HW Hc
  iapply (authQueriesX_of_installPre hQ stl γa T d E.RD (G := G) W E.Pk Pr E.f B)
  iframe Hpkg Hins Hbk Hpl

/-- `srvUberBase_queryInstalled` at the apply thread's lessor window `wn` (as `srvUberBase_query_win`). -/
theorem srvUberBase_queryInstalled_win (hQ : apply.authQueryLaws (GF := GF) (hG := hG)) (s : Loc) (ua : GoInterface)
    (E : apply.AEnv GF) (wn : Option lease.LWin) (Ch : apply.KChan GF) (γa : auth.AuthNames) (stl : Loc)
    (T : auth.AuthBkNames) (d : mvcc.KBReal) (W : IProp GF) (Pr : backend.Data → IProp GF) {G : Prop}
    (hM : E.authMode = .on γa) (hd : E.BkTie = srvBkTie d) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      srvUberBase s ua E Ch ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗ authInstallPre stl γa T d E.RD G ∗
      backend.isBackend d.γB d.P W (E.Pk d) d.be Pr ∗ backend.plHookRO d.γB E.f ⊢
      apply.uberQueryC ua { E with win := wn } Ch (auth.tieRes stl (.on γa))
        (adminWC stl d.be γa iprop(True) E.f T iprop(True)) (auth.latestResC stl (.on γa) T)
        (fun B => B = d) apply.bkRd :=
  srvUberBase_queryInstalled hQ s ua { E with win := wn } Ch γa stl T d W Pr hM hd

/-- **The server's backend at its installed predicate**, from its hooks (`srvBeHooked`). -/
theorem srvBeHooked_backend {s : Loc} {γ : ApplyNames} {ci : Loc} {cl : Cluster} {E : apply.AEnv GF}
    {Pf : backend.Data → IProp GF} {PrW : GMap GoString backend.BktData → IProp GF} {TMs : TMFam GF}
    {TMh : ApplyNames → TMFam GF} (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d) :
    srvBeHooked (GF := GF) s γ ci cl E Pf PrW TMs TMh ⊢
      ∃ W : IProp GF, backend.isBackend d.γB d.P W (E.Pk d) d.be PrW := by
  iunfold srvBeHooked
  iintro ⟨%B, %bh, %lgh, %gx, %hp, -, -, -, #Hlock, -⟩
  obtain ⟨hTie, -, -, hPk, -⟩ := hp
  have hBd := srvBkTie_inj B d (hTie.symm.trans hd)
  subst hBd
  iexists (mvcc.api.mvccW gx)
  rw [hPk]
  iapply srvHookLock_backend γ _ _ _ _ _ _ _ $$ Hlock

end

end EtcdGrove
end Perennial
