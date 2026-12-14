/-
**The server's uber-applier contracts with auth on, from the construction's kit** (step 6 of the
auth-mode merge, 2026-10-30; `notes/decisions.md`, "Step 6: one `apply.Apply.spec`"). Lean-first (no
Rocq counterpart).

Whoever constructs the uber-applier establishes its contract: with auth on, `NewServer` builds the
row `srvUberOn` (the uber-applier's latest-state KV and admin contracts, `apply.uberKVC`/
`apply.uberAdmC`, for every uber-applier the server holds) once, from `uberKitM`: the
uber-applier's own latest-state triples and the base applier's interface-method specs they are
built over (`srv_uberKVL_on`, `srv_uberAuthStepsL_at`). `uberKitM` is `True`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section kit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **What `NewServer` takes to build the uber-applier's contracts, in the auth mode `on`**: `True`
off; on, the uber-applier's latest-state triples and the base applier's interface-method specs
the server's row is built over. -/
def uberKitM : Prop :=
    apply.uberApplier.Apply.kvSpecL (GF := GF) (hG := hG) ∧
    apply.uberApplier.Apply.adminSpecL (GF := GF) (hG := hG) ∧
    apply.authApplierV3.Range.specL (GF := GF) (hG := hG) ∧
    apply.authApplierV3.DeleteRange.specL (GF := GF) (hG := hG) ∧
    apply.authApplierV3.Put.specL (GF := GF) (hG := hG) ∧
    apply.authApplierV3.Txn.specL (GF := GF) (hG := hG) ∧
    apply.authApplierV3.LeaseRevoke.specL (GF := GF) (hG := hG) ∧
    apply.applierV3backend.UserAdd.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.RoleAdd.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.UserGrantRole.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.RoleGrantPermission.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.AuthEnable.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.AuthDisable.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.UserDelete.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.UserChangePassword.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.UserRevokeRole.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.RoleDelete.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.RoleRevokePermission.fuelSpecX (GF := GF) (hG := hG) ∧
    apply.applierV3backend.Authenticate.specX (GF := GF) (hG := hG) ∧
    apply.authApplierV3.Apply.specL (GF := GF) (hG := hG) ∧
    apply.applierV3backend.Apply.spec (GF := GF) (hG := hG)

/-- **The row from the kit**: `srvUberOn s` (with the apply package initialized). -/
theorem srvUberOn_of_kit (hk : uberKitM (GF := GF) (hG := hG)) (s : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ⊢
      srvUberOn (GF := GF) s := by
  obtain ⟨hK, hAd, hRange, hDel, hPut, hTxn, hRev, hUA, hRA, hUGR, hRGP, hAE, hAD, hUD, hUC, hURR, hRD, hRRP, hAu, hApplyL, hApply⟩ := hk
  iintro #Hpkg
  iunfold srvUberOn
  iintro !> %E %γa %ua %γA %lw %hM #Hb
  isplitl
  · iintro %γc
    ihave ⟨%stl, #Hf, #HL⟩ := srv_uberKVL_on hRange hDel hPut hTxn hRev s ua E γa hM γc $$ [$Hpkg $Hb]
    iexists stl
    iframe Hf
    iapply apply.uberKVC_of hK
    iframe Hpkg HL
  · iintro %G %stl %bel %T %Pk %Wb %hPk #Hc #Hf #Hsteps
    iapply apply.uberAdmC_of hAd
    iframe Hpkg
    iapply srv_uberAuthStepsL_at hUA hRA hUGR hRGP hAE hAD hUD hUC hURR hRD hRRP hAu hApplyL hApply s ua E γa stl bel T Pk Wb hM hPk
    iframe Hpkg Hb Hc Hf Hsteps

variable {Ch : apply.KChan GF}

/-- Build the KV contract at the caller's channel and window from the same kit as NewServer. -/
theorem srvUberOn_kv_winKit (hk : uberKitM (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (wn : Option lease.LWin) (γa : auth.AuthNames)
    (ua : GoInterface) (hM : E.authMode = .on γa) (γc : auth.AuthBkNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ srvUberBase s ua E Ch ⊢
      ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        apply.uberKVC ua { E with win := wn } Ch (.quota .backend) (auth.latestResC stl (.on γa) γc) := by
  obtain ⟨hK, -, hRange, hDel, hPut, hTxn, hRev, -⟩ := hk
  iintro ⟨#Hpkg, #Hb⟩
  have he : srvUberBase s ua E Ch = srvUberBase s ua { E with win := wn } Ch := rfl
  isimp only [he] at Hb
  ihave ⟨%stl, #Hf, #HL⟩ := srv_uberKVL_on (Ch := Ch) hRange hDel hPut hTxn hRev
    s ua { E with win := wn } γa hM γc $$ [$Hpkg $Hb]
  iexists stl
  iframe Hf
  iapply apply.uberKVC_of hK
  iframe Hpkg HL

/-- Build the admin contract at the caller's channel and window from the same kit as NewServer. -/
theorem srvUberOn_adm_winKit (hk : uberKitM (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (wn : Option lease.LWin) (γa : auth.AuthNames)
    (ua : GoInterface) (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (hM : E.authMode = .on γa)
    (hPk : E.Pk = fun _ => Pk) {G : Prop} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      srvUberBase s ua E Ch ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗
      □ (apply.bkWTFor E -∗ Wb) ∗
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
        (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD G ⊢
      apply.uberAdmC ua { E with win := wn } Ch (adminWC stl bel γa Pk E.f T Wb)
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
        (auth.latestResC stl (.on γa) T) G := by
  obtain ⟨-, hAd, -, -, -, -, -, hUA, hRA, hUGR, hRGP, hAE, hAD, hUD, hUC, hURR, hRD, hRRP, hAu, hApplyL, hApply⟩ := hk
  iintro ⟨#Hpkg, #Hb, #Hf, #Hc, #Hsteps⟩
  have he : srvUberBase s ua E Ch = srvUberBase s ua { E with win := wn } Ch := rfl
  isimp only [he] at Hb
  have hw : apply.bkWTFor E = apply.bkWTFor { E with win := wn } := rfl
  isimp only [hw] at Hc
  iapply apply.uberAdmC_of hAd
  iframe Hpkg
  iapply srv_uberAuthStepsL_at (Ch := Ch) hUA hRA hUGR hRGP hAE hAD hUD hUC hURR hRD hRRP hAu hApplyL hApply
    s ua { E with win := wn } γa stl bel T Pk Wb hM hPk
  iframe Hpkg Hb Hc Hf Hsteps

end kit

end EtcdGrove
end Perennial
